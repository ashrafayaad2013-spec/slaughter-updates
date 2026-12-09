import webbrowser
import ssl
from PySide6.QtGui import QPixmap
import os
import sys
import json
import glob
import time
import shutil
import random
import ctypes
import json
import subprocess
import urllib.request
import subprocess
import threading

from PySide6.QtCore import Qt, QSettings, Signal, QObject, QTimer, QUrl
from PySide6.QtGui import QImage, QPainter, QColor, QPen, QIcon
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QFrame,
    QVBoxLayout, QHBoxLayout, QLabel, QPushButton,
    QStackedWidget, QSlider, QSpinBox, QCheckBox,
    QScrollArea, QComboBox, QGridLayout, QFileDialog, QColorDialog, QLineEdit, QTextEdit, QListWidget, QFontDialog
)
from PySide6.QtGui import QFont

try:
    from PySide6.QtWebEngineWidgets import QWebEngineView
    HAS_WEBENGINE = True
except Exception:
    HAS_WEBENGINE = False

try:
    from PySide6.QtMultimedia import QMediaPlayer, QAudioOutput
    HAS_MULTIMEDIA = True
except Exception:
    HAS_MULTIMEDIA = False

user32 = ctypes.windll.user32
try:
    ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("Slaughter.ControlPanel.V1")
except Exception:
    pass

MOUSE_DOWN_UP = {
    0x01: (0x0002, 0x0004),
    0x02: (0x0008, 0x0010),
    0x04: (0x0020, 0x0040),
}

XBUTTON_DOWN_UP = {
    0x05: (0x0080, 0x0100, 1),
    0x06: (0x0080, 0x0100, 2),
}

VK_NAMES = {
    0x01: "Left Mouse",
    0x02: "Right Mouse",
    0x04: "Middle Mouse (M3)",
    0x05: "Mouse 4 (X1)",
    0x06: "Mouse 5 (X2)",
    0x08: "Backspace",
    0x09: "Tab",
    0x0D: "Enter",
    0x14: "Caps Lock",
    0x1B: "Esc",
    0x20: "Space",
    0x2D: "Insert",
    0x2E: "Delete",
    0xA0: "Left Shift",
    0xA1: "Right Shift",
    0xA2: "Left Ctrl",
    0xA3: "Right Ctrl",
    0xA4: "Left Alt",
    0xA5: "Right Alt",
}
for _i in range(1, 25):
    VK_NAMES[0x6F + _i] = f"F{_i}"


def get_vk_name(vk):
    if vk in VK_NAMES:
        return VK_NAMES[vk]
    if 0x30 <= vk <= 0x39 or 0x41 <= vk <= 0x5A:
        return chr(vk)
    if 0x60 <= vk <= 0x69:
        return f"Numpad {vk - 0x60}"
    return f"Key 0x{vk:02X}"


winmm = ctypes.WinDLL("winmm")
ntdll = ctypes.WinDLL("ntdll")
try:
    winmm.timeBeginPeriod(1)
    _cur_res = ctypes.c_ulong()
    ntdll.NtSetTimerResolution(5000, True, ctypes.byref(_cur_res))
except Exception:
    pass


_SwitchToThread = ctypes.windll.kernel32.SwitchToThread
def precise_sleep(seconds):
    if seconds <= 0:
        return
    deadline = time.perf_counter() + seconds
    if seconds > 0.0025:
        time.sleep(seconds - 0.002)
    while time.perf_counter() < deadline:
        pass


class _RAW_MI(ctypes.Structure):
    _fields_ = [("dx", ctypes.c_long), ("dy", ctypes.c_long), ("mouseData", ctypes.c_ulong),
                ("dwFlags", ctypes.c_ulong), ("time", ctypes.c_ulong), ("dwExtraInfo", ctypes.POINTER(ctypes.c_ulong))]

class _RAW_KI(ctypes.Structure):
    _fields_ = [("wVk", ctypes.c_ushort), ("wScan", ctypes.c_ushort), ("dwFlags", ctypes.c_ulong),
                ("time", ctypes.c_ulong), ("dwExtraInfo", ctypes.POINTER(ctypes.c_ulong))]

class _RAW_U(ctypes.Union):
    _fields_ = [("mi", _RAW_MI), ("ki", _RAW_KI)]

class _RAW_INP(ctypes.Structure):
    _fields_ = [("type", ctypes.c_ulong), ("union", _RAW_U)]

_RAW_INP_SZ = ctypes.sizeof(_RAW_INP)

def _emit_hw_mouse(flags, data=0):
    inp = _RAW_INP(type=0)
    inp.union.mi = _RAW_MI(0, 0, data, flags, 0, None)
    user32.SendInput(1, ctypes.byref(inp), _RAW_INP_SZ)

def _emit_hw_key(vk, key_up=False):
    scan = user32.MapVirtualKeyW(vk, 0)
    flags = (0x0008 | 0x0002) if (scan and key_up) else (0x0008 if scan else (0x0002 if key_up else 0))
    inp = _RAW_INP(type=1)
    inp.union.ki = _RAW_KI(vk, scan, flags, 0, None)
    user32.SendInput(1, ctypes.byref(inp), _RAW_INP_SZ)

def send_input_vk(vk, hold_sec=0.0):
    if vk in MOUSE_DOWN_UP:
        down, up = MOUSE_DOWN_UP[vk]
        _emit_hw_mouse(down, 0)
        if hold_sec > 0:
            precise_sleep(hold_sec)
        _emit_hw_mouse(up, 0)
    elif vk in XBUTTON_DOWN_UP:
        down, up, xdata = XBUTTON_DOWN_UP[vk]
        _emit_hw_mouse(down, xdata)
        if hold_sec > 0:
            precise_sleep(hold_sec)
        _emit_hw_mouse(up, xdata)
    else:
        _emit_hw_key(vk, False)
        if hold_sec > 0:
            precise_sleep(hold_sec)
        _emit_hw_key(vk, True)

class InputSignals(QObject):
    binding_captured = Signal(str, int)
    status_changed = Signal(bool)
    click_count_updated = Signal(int)
    rec_status_updated = Signal(str)


class KeystrokesOverlay(QWidget):
    def __init__(self, parent_app):
        super().__init__()
        self.parent_app = parent_app
        self.drag_pos = None

        self.setWindowFlags(
            Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.WindowStaysOnTopHint
            | Qt.WindowType.Tool
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)

        layout = QVBoxLayout(self)
        layout.setContentsMargins(6, 6, 6, 6)
        layout.setSpacing(5)

        grid = QGridLayout()
        grid.setSpacing(5)

        self.keys = {}
        key_defs = [
            ("W", 0x57, 0, 1, 1, 1),
            ("A", 0x41, 1, 0, 1, 1),
            ("S", 0x53, 1, 1, 1, 1),
            ("D", 0x44, 1, 2, 1, 1),
            ("LMB", 0x01, 2, 0, 1, 1),
            ("RMB", 0x02, 2, 1, 1, 2),
            ("SPACE", 0x20, 3, 0, 1, 3),
        ]

        for label_text, vk, r, c, rs, cs in key_defs:
            lbl = QLabel(label_text)
            lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
            lbl.setMinimumSize(46 if label_text != "SPACE" else 148, 38 if label_text != "SPACE" else 30)
            grid.addWidget(lbl, r, c, rs, cs)
            self.keys[vk] = (lbl, False)

        layout.addLayout(grid)

        x = int(self.parent_app.settings.value("ks_x", 30))
        y = int(self.parent_app.settings.value("ks_y", 120))
        self.move(x, y)

        self.poll_timer = QTimer(self)
        self.poll_timer.timeout.connect(self.update_key_states)
        self.poll_timer.start(16)
        self.apply_overlay_style(force=True)

    def set_extra_rows_visible(self, visible):
        for vk in (0x01, 0x02, 0x20):
            self.keys[vk][0].setVisible(visible)
        self.adjustSize()

    def apply_overlay_style(self, force=False):
        theme = self.parent_app.themes.get(self.parent_app.theme, self.parent_app.themes["Purple"])
        accent = theme["accent"]
        opacity = self.parent_app.ks_opacity / 100.0
        self.setWindowOpacity(opacity)

        for vk, (lbl, is_down) in self.keys.items():
            if is_down:
                lbl.setStyleSheet(
                    f"background-color: {accent}; color: #ffffff; "
                    f"border: 1px solid #ffffff; border-radius: 7px; "
                    f"font-weight: 900; font-size: 12px;"
                )
            else:
                lbl.setStyleSheet(
                    f"background-color: rgba(18, 16, 26, 205); color: #f3f0ff; "
                    f"border: 1px solid rgba(255, 255, 255, 45); border-radius: 7px; "
                    f"font-weight: 800; font-size: 12px;"
                )

    def update_key_states(self):
        if not self.isVisible():
            return
        changed = False
        for vk, (lbl, prev_down) in list(self.keys.items()):
            now_down = bool(ctypes.windll.user32.GetAsyncKeyState(vk) & 0x8000)
            if now_down != prev_down:
                self.keys[vk] = (lbl, now_down)
                changed = True
        if changed:
            self.apply_overlay_style()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.drag_pos = event.globalPosition().toPoint() - self.frameGeometry().topLeft()
            event.accept()

    def mouseMoveEvent(self, event):
        if self.drag_pos is not None and event.buttons() & Qt.MouseButton.LeftButton:
            self.move(event.globalPosition().toPoint() - self.drag_pos)
            event.accept()

    def mouseReleaseEvent(self, event):
        if self.drag_pos is not None:
            self.parent_app.settings.setValue("ks_x", self.x())
            self.parent_app.settings.setValue("ks_y", self.y())
            self.drag_pos = None


class CrosshairOverlay(QWidget):
    def __init__(self, parent_app):
        super().__init__()
        self.parent_app = parent_app
        self.setWindowFlags(
            Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.WindowStaysOnTopHint
            | Qt.WindowType.Tool
            | Qt.WindowType.WindowTransparentForInput
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)
        self.resize(90, 90)
        self.recenter()

        self.refresh_timer = QTimer(self)
        self.refresh_timer.timeout.connect(self._tick)
        self.refresh_timer.start(30)

    def recenter(self):
        screen = QApplication.primaryScreen()
        if screen:
            geo = screen.geometry()
            self.move(
                geo.x() + (geo.width() - self.width()) // 2,
                geo.y() + (geo.height() - self.height()) // 2
            )

    def _tick(self):
        if self.isVisible():
            self.recenter()
            self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        cx, cy = self.width() // 2, self.height() // 2
        radius = getattr(self.parent_app, "crosshair_size", 18)

        active = getattr(self.parent_app, "simulator_running", False)
        idle_hex = getattr(self.parent_app, "crosshair_idle_color", "#ffffff")
        active_hex = getattr(self.parent_app, "crosshair_active_color", "#00f0ff")
        thickness = getattr(self.parent_app, "crosshair_thickness", 2)

        ring_color = QColor(active_hex) if active else QColor(idle_hex)
        dot_color = QColor("#ff3b5c") if active else QColor(active_hex)

        shape = getattr(self.parent_app, "crosshair_shape", "Ring + Dot")
        pen = QPen(ring_color, thickness)
        painter.setPen(pen)
        painter.setBrush(Qt.BrushStyle.NoBrush)

        if shape == "Ring + Dot":
            painter.drawEllipse(cx - radius, cy - radius, radius * 2, radius * 2)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(dot_color)
            painter.drawEllipse(cx - 2, cy - 2, 5, 5)
        elif shape == "Plus (+)":
            gap = 4
            painter.drawLine(cx - radius, cy, cx - gap, cy)
            painter.drawLine(cx + gap, cy, cx + radius, cy)
            painter.drawLine(cx, cy - radius, cx, cy - gap)
            painter.drawLine(cx, cy + gap, cx, cy + radius)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(dot_color)
            painter.drawEllipse(cx - 2, cy - 2, 4, 4)
        elif shape == "Cross (X)":
            offset = int(radius * 0.72)
            gap = 3
            painter.drawLine(cx - offset, cy - offset, cx - gap, cy - gap)
            painter.drawLine(cx + gap, cy + gap, cx + offset, cy + offset)
            painter.drawLine(cx - offset, cy + offset, cx - gap, cy + gap)
            painter.drawLine(cx + gap, cy - gap, cx + offset, cy - offset)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(dot_color)
            painter.drawEllipse(cx - 2, cy - 2, 4, 4)
        elif shape == "Dot Only":
            dot_r = max(3, radius // 4)
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(dot_color)
            painter.drawEllipse(cx - dot_r, cy - dot_r, dot_r * 2, dot_r * 2)


class PerformanceHUD(QWidget):
    def __init__(self, parent_app):
        super().__init__()
        self.parent_app = parent_app
        self.drag_pos = None
        self.live_ping_ms = 0
        self.live_fps = 0
        self.live_cps = 0
        self._last_clicks = 0
        self._last_cps_t = time.perf_counter()

        self.setWindowFlags(
            Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.WindowStaysOnTopHint
            | Qt.WindowType.Tool
        )
        self.setAttribute(Qt.WidgetAttribute.WA_TranslucentBackground)

        self.box = QFrame(self)
        self.box.setObjectName("hudBox")
        self.box_layout = QHBoxLayout(self.box)
        self.box_layout.setContentsMargins(12, 7, 12, 7)
        self.box_layout.setSpacing(12)

        self.lbl_fps = QLabel("FPS: --")
        self.lbl_ping = QLabel("PING: -- ms")
        self.lbl_cps = QLabel("CPS: 0")
        self.lbl_state = QLabel("IDLE")
        self.lbl_clock = QLabel("00:00")

        for lb in (self.lbl_fps, self.lbl_ping, self.lbl_cps, self.lbl_state, self.lbl_clock):
            self.box_layout.addWidget(lb)

        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.addWidget(self.box)

        x = int(self.parent_app.settings.value("hud_x", 24))
        y = int(self.parent_app.settings.value("hud_y", 24))
        self.move(x, y)

        threading.Thread(target=self._ping_loop, daemon=True).start()
        self.ui_timer = QTimer(self)
        self.ui_timer.timeout.connect(self._refresh_stats)
        self.ui_timer.start(250)
        self.apply_hud_style()

    def _ping_loop(self):
        import socket
        while getattr(self.parent_app, "app_running", True):
            if self.isVisible() and getattr(self.parent_app, "hud_show_ping", True):
                t0 = time.perf_counter()
                try:
                    s = socket.create_connection(("1.1.1.1", 443), timeout=1.2)
                    s.close()
                    self.live_ping_ms = max(1, int(round((time.perf_counter() - t0) * 1000)))
                except Exception:
                    pass
            time.sleep(1.5)

    def _get_dwm_fps(self):
        try:
            class _TIMING(ctypes.Structure):
                _fields_ = [("cbSize", ctypes.c_uint32), ("rateRefreshNum", ctypes.c_uint32),
                            ("rateRefreshDen", ctypes.c_uint32), ("qpcRefreshPeriod", ctypes.c_uint64),
                            ("rateComposeNum", ctypes.c_uint32), ("rateComposeDen", ctypes.c_uint32)]
            ti = _TIMING(cbSize=ctypes.sizeof(_TIMING))
            if ctypes.windll.dwmapi.DwmGetCompositionTimingInfo(None, ctypes.byref(ti)) == 0 and ti.rateComposeDen:
                return int(round(ti.rateComposeNum / ti.rateComposeDen))
        except Exception:
            pass
        return 60

    def set_vertical(self, vertical):
        old_l = self.box.layout()
        items = [self.lbl_fps, self.lbl_ping, self.lbl_cps, self.lbl_state, self.lbl_clock]
        for w in items:
            old_l.removeWidget(w)
        QWidget().setLayout(old_l)
        new_l = QVBoxLayout(self.box) if vertical else QHBoxLayout(self.box)
        new_l.setContentsMargins(12, 8, 12, 8)
        new_l.setSpacing(6 if vertical else 12)
        for w in items:
            new_l.addWidget(w)
        self.adjustSize()

    def apply_hud_style(self):
        theme = self.parent_app.themes.get(self.parent_app.theme, self.parent_app.themes["Purple"])
        acc = theme["accent"]
        op = getattr(self.parent_app, "hud_opacity", 88) / 100.0
        self.setWindowOpacity(op)
        self.box.setStyleSheet(
            f"QFrame#hudBox {{ background-color: rgba(13, 17, 24, 225); border: 1px solid {acc}; border-radius: 8px; }}"
        )
        base_css = "color: #e6edf3; font-weight: 800; font-size: 12px; background: transparent; border: none;"
        for lb in (self.lbl_fps, self.lbl_ping, self.lbl_cps, self.lbl_clock):
            lb.setStyleSheet(base_css)
        self.lbl_state.setStyleSheet(f"color: {acc}; font-weight: 900; font-size: 12px; background: transparent; border: none;")

    def _refresh_stats(self):
        if not self.isVisible():
            return
        now = time.perf_counter()
        dt = max(0.05, now - self._last_cps_t)
        cur_clicks = getattr(self.parent_app, "simulated_clicks", 0)
        self.live_cps = int(round((cur_clicks - self._last_clicks) / dt))
        self._last_clicks = cur_clicks
        self._last_cps_t = now

        self.lbl_fps.setVisible(getattr(self.parent_app, "hud_show_fps", True))
        self.lbl_ping.setVisible(getattr(self.parent_app, "hud_show_ping", True))
        self.lbl_cps.setVisible(getattr(self.parent_app, "hud_show_cps", True))
        show_sc = getattr(self.parent_app, "hud_show_clock", True)
        self.lbl_state.setVisible(show_sc)
        self.lbl_clock.setVisible(show_sc)

        self.lbl_fps.setText(f"FPS: {self._get_dwm_fps()}")
        self.lbl_ping.setText(f"PING: {self.live_ping_ms} ms" if self.live_ping_ms else "PING: --")
        self.lbl_cps.setText(f"CPS: {self.live_cps}")
        self.lbl_state.setText("ACTIVE" if getattr(self.parent_app, "simulator_running", False) else "READY")
        self.lbl_clock.setText(time.strftime("%H:%M"))
        self.adjustSize()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.drag_pos = event.globalPosition().toPoint() - self.frameGeometry().topLeft()
            event.accept()

    def mouseMoveEvent(self, event):
        if self.drag_pos is not None and event.buttons() & Qt.MouseButton.LeftButton:
            self.move(event.globalPosition().toPoint() - self.drag_pos)
            event.accept()

    def mouseReleaseEvent(self, event):
        if self.drag_pos is not None:
            self.drag_pos = None
            self.parent_app.settings.setValue("hud_x", self.x())
            self.parent_app.settings.setValue("hud_y", self.y())


from PySide6.QtCore import QEvent

class WheelGuardFilter(QObject):
    def eventFilter(self, obj, event):
        if event.type() == QEvent.Type.Wheel and isinstance(obj, (QSlider, QSpinBox, QComboBox)):
            event.ignore()
            parent = obj.parentWidget()
            while parent is not None:
                if isinstance(parent, QScrollArea):
                    QApplication.sendEvent(parent.viewport(), event)
                    break
                parent = parent.parentWidget()
            return True
        return super().eventFilter(obj, event)

class Slaughter(QMainWindow):
    def __init__(self):
        super().__init__()

        self.settings = QSettings("Slaughter", "SlaughterApp")
        self.theme = self.settings.value("theme", "Purple")
        self.text_size = int(self.settings.value("text_size", 13))
        self.font_family = self.settings.value("font_family", "Segoe UI")
        self.spotify_zoom = float(self.settings.value("spotify_zoom", 0.80))

        self.activation_vk = int(self.settings.value("activation_vk", 0x04))
        self.activation_mode = self.settings.value("activation_mode", "Toggle")
        self.anti_ghost_hit = self.settings.value("anti_ghost_hit", "true") == "true"
        self.hitreg_optimizer = self.settings.value("hitreg_optimizer", "true") == "true"
        self.target_ping_ms = int(self.settings.value("target_ping_ms", 120))
        self.cb_in_progress = False
        self.tracking_optimizer = self.settings.value("tracking_optimizer", "true") == "true"
        self.mouse_smoothness = self.settings.value("mouse_smoothness", "false") == "true"
        self.smoothness_strength = int(self.settings.value("smoothness_strength", 35))
        self.crosshair_enabled = self.settings.value("crosshair_enabled", "false") == "true"
        self.crosshair_size = int(self.settings.value("crosshair_size", 18))
        self.crosshair_shape = self.settings.value("crosshair_shape", "Ring + Dot")
        self.crosshair_thickness = int(self.settings.value("crosshair_thickness", 2))
        self.crosshair_idle_color = self.settings.value("crosshair_idle_color", "#ffffff")
        self.crosshair_active_color = self.settings.value("crosshair_active_color", "#00f0ff")
        self.crosshair_overlay = CrosshairOverlay(self)
        if self.crosshair_enabled:
            self.crosshair_overlay.show()
        self.rec_events = []
        self.rec_recording = False
        self.rec_playing = False
        self.rec_record_mouse_move = False
        self.rec_loop = False
        self.rec_speed = 1.0
        self.rec_record_vk = int(self.settings.value("rec_record_vk", 0x77))
        self.rec_play_vk = int(self.settings.value("rec_play_vk", 0x78))
        self.cb_enabled = self.settings.value("cb_enabled", "true") == "true"
        self.cb_hotkey_vk = int(self.settings.value("cb_hotkey_vk", 0x05))
        self.qs_enabled = self.settings.value("qs_enabled", "false") == "true"
        self.qs_sword_slot = int(self.settings.value("qs_sword_slot", 1))
        self.qs_item_slot = int(self.settings.value("qs_item_slot", 3))
        self.qs_delay_ms = int(self.settings.value("qs_delay_ms", 35))
        self.qs_use_rmb = self.settings.value("qs_use_rmb", "true") == "true"
        self.qs_hotkey_vk = int(self.settings.value("qs_hotkey_vk", 0x43))
        self.app_version = "1.0.0"
        self.auto_update_enabled = self.settings.value("auto_update_enabled", "true") == "true"
        self.update_manifest_url = "https://cdn.jsdelivr.net/gh/ashrafayaad2013-spec/slaughter-updates@main/version.json"
        self.high_priority_enabled = self.settings.value("high_priority_enabled", "true") == "true"
        self.cb_sword_slot = int(self.settings.value("cb_sword_slot", 1))
        self.cb_bow_slot = int(self.settings.value("cb_bow_slot", 2))
        self.cb_delay_ms = int(self.settings.value("cb_delay_ms", 45))
        self.click_vk = int(self.settings.value("click_vk", 0x01))

        self.capturing = None
        self.simulator_running = False
        self.simulated_clicks = 0
        self.app_running = True
        self.ks_enabled = self.settings.value("ks_enabled", "false") == "true"
        self.ks_extra_rows = self.settings.value("ks_extra_rows", "true") == "true"
        self.ks_opacity = int(self.settings.value("ks_opacity", 88))

        self.custom_accent = self.settings.value("custom_accent", "#8b5cf6")
        self.custom_sky_top = QColor(self.settings.value("custom_sky_top", "#582694"))
        self.custom_sky_bot = QColor(self.settings.value("custom_sky_bot", "#180a2e"))

        self.themes = {
            "Purple": {
                "bg": "#0f0d15", "panel": "#161321", "card": "#1d182c",
                "border": "#2e2645", "accent": "#8b5cf6", "text": "#f3f0ff", "muted": "#a79ec4"
            },
            "Dark": {
                "bg": "#0b0c0e", "panel": "#111317", "card": "#181b20",
                "border": "#272b33", "accent": "#3b82f6", "text": "#f4f4f5", "muted": "#9ca3af"
            },
            "Light": {
                "bg": "#f4f5f7", "panel": "#ffffff", "card": "#ffffff",
                "border": "#e2e4e9", "accent": "#7c3aed", "text": "#18181b", "muted": "#6b7280"
            },
            "Crimson": {
                "bg": "#140b0d", "panel": "#1d1013", "card": "#271419",
                "border": "#421f28", "accent": "#ef4444", "text": "#fff1f2", "muted": "#fda4af"
            },
            "Emerald": {
                "bg": "#0a1310", "panel": "#101e19", "card": "#152922",
                "border": "#224237", "accent": "#10b981", "text": "#ecfdf5", "muted": "#6ee7b7"
            },
            "Ocean Blue": {
                "bg": "#09111a", "panel": "#0f1b29", "card": "#142436",
                "border": "#213a57", "accent": "#06b6d4", "text": "#ecfeff", "muted": "#67e8f9"
            },
            "Sunset Gold": {
                "bg": "#14100a", "panel": "#1f180f", "card": "#292014",
                "border": "#45351f", "accent": "#f59e0b", "text": "#fffbeb", "muted": "#fcd34d"
            },
            "Cyber Pink": {
                "bg": "#150b14", "panel": "#21111f", "card": "#2b1629",
                "border": "#472243", "accent": "#ec4899", "text": "#fdf2f8", "muted": "#f9a8d4"
            },
            "Custom": {
                "bg": "#0d0d12", "panel": "#14141c", "card": "#1c1c26",
                "border": "#2d2d3d", "accent": self.custom_accent, "text": "#f4f4f8", "muted": "#a1a1b5"
            }
        }

        self.signals = InputSignals()
        self.signals.binding_captured.connect(self.on_binding_captured)
        self.signals.status_changed.connect(self.on_status_changed)
        self.signals.click_count_updated.connect(self.on_click_count_updated)
        self.signals.rec_status_updated.connect(self.on_rec_status_updated)

        self.setWindowTitle("Slaughter")
        if os.path.exists("slaughter.ico"):
            self.setWindowIcon(QIcon("slaughter.ico"))
        self.setMinimumSize(920, 620)
        self.resize(1020, 700)

        self.ss_enabled = self.settings.value("ss_enabled", "false") == "true"
        self.ss_target_slot = int(self.settings.value("ss_target_slot", 3))
        self.ss_hotkey_vk = int(self.settings.value("ss_hotkey_vk", 0x52))
        self.pages = QStackedWidget()
        self.nav_buttons = []

        self.hud_enabled = self.settings.value("hud_enabled", "false") == "true"
        self.hud_show_fps = self.settings.value("hud_show_fps", "true") == "true"
        self.hud_show_ping = self.settings.value("hud_show_ping", "true") == "true"
        self.hud_show_cps = self.settings.value("hud_show_cps", "true") == "true"
        self.hud_show_clock = self.settings.value("hud_show_clock", "true") == "true"
        self.hud_vertical = self.settings.value("hud_vertical", "false") == "true"
        self.hud_opacity = int(self.settings.value("hud_opacity", 88))
        self.perf_hud = PerformanceHUD(self)
        self.perf_hud.set_vertical(self.hud_vertical)
        if self.hud_enabled:
            self.perf_hud.show()
        self._wheel_guard = WheelGuardFilter(self)
        QApplication.instance().installEventFilter(self._wheel_guard)
        self.build_interface()
        self.refresh_binding_labels()
        self.update_hitreg_label()
        self.keystrokes_overlay = KeystrokesOverlay(self)
        self.keystrokes_overlay.set_extra_rows_visible(self.ks_extra_rows)
        if self.ks_enabled:
            self.keystrokes_overlay.show()
        if self.high_priority_enabled:
            self.apply_high_priority(silent=True)
        self.apply_theme()
        if self.auto_update_enabled and self.update_manifest_url:
            QTimer.singleShot(2000, lambda: self.check_for_updates(silent=True))

        threading.Thread(target=self.hotkey_poll_loop, daemon=True).start()
        threading.Thread(target=self.click_worker_loop, daemon=True).start()
        threading.Thread(target=self.mouse_stabilizer_loop, daemon=True).start()

    def build_interface(self):
        from PySide6.QtGui import QShortcut, QKeySequence
        central = QWidget()
        self.setCentralWidget(central)

        root = QVBoxLayout(central)
        root.setContentsMargins(0, 0, 0, 0)
        root.setSpacing(0)

        topbar = QFrame()
        topbar.setObjectName("topbar")
        topbar.setFixedHeight(44)
        tb = QHBoxLayout(topbar)
        tb.setContentsMargins(14, 0, 14, 0)
        tb.setSpacing(10)

        avatar_lbl = QLabel()
        avatar_lbl.setFixedSize(22, 22)
        for img_name in ("logo.png", "slaughter.png"):
            img_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), img_name)
            if os.path.exists(img_path):
                pix = QPixmap(img_path).scaled(22, 22, Qt.AspectRatioMode.KeepAspectRatioByExpanding, Qt.TransformationMode.SmoothTransformation)
                avatar_lbl.setPixmap(pix)
                break
        avatar_lbl.setStyleSheet("border-radius: 5px;")
        tb.addWidget(avatar_lbl)

        logo = QLabel("Slaughter")
        logo.setObjectName("logo")
        tb.addWidget(logo)

        ver = QLabel("v3.6")
        ver.setObjectName("verBadge")
        tb.addWidget(ver)

        tb.addStretch(1)

        self.global_search = QLineEdit()
        self.global_search.setObjectName("topSearch")
        self.global_search.setPlaceholderText("Search Slaughter...  (Ctrl+K)")
        self.global_search.setFixedWidth(310)
        self.global_search.textChanged.connect(self._on_quick_search)
        tb.addWidget(self.global_search)

        sc = QShortcut(QKeySequence("Ctrl+K"), self)
        sc.activated.connect(lambda: (self.global_search.setFocus(), self.global_search.selectAll()))

        tb.addStretch(1)

        self.sidebar_pill = QLabel("READY")
        self.sidebar_pill.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.sidebar_pill.setObjectName("statusPill")
        tb.addWidget(self.sidebar_pill)

        root.addWidget(topbar)

        body = QHBoxLayout()
        body.setContentsMargins(0, 0, 0, 0)
        body.setSpacing(0)

        rail = QFrame()
        rail.setObjectName("iconRail")
        rail.setFixedWidth(48)
        rl = QVBoxLayout(rail)
        rl.setContentsMargins(4, 10, 4, 10)
        rl.setSpacing(6)

        from PySide6.QtCore import QSize
        self.rail_buttons = []
        rail_items = [
            ("combat", "Combat & Clicker", 0),
            ("crosshair", "Crosshair Overlay", 1),
            ("macros", "Macros & Slot Switch", 2),
            ("recorder", "Input Recorder", 3),
            ("music", "Music Player", 5),
            ("mods", "Mods & FFlags", 6),
            ("settings", "Tweaks & Settings", 9),
        ]
        for kind, tip, target_idx in rail_items:
            rb = QPushButton("")
            rb.setObjectName("railButton")
            rb.setToolTip(tip)
            rb.setCheckable(True)
            rb.setFixedSize(38, 36)
            rb.setIcon(self._make_rail_icon(kind, "#8b949e"))
            rb.setIconSize(QSize(17, 17))
            rb.clicked.connect(lambda checked=False, i=target_idx: self.change_page(i))
            rl.addWidget(rb, 0, Qt.AlignmentFlag.AlignHCenter)
            self.rail_buttons.append((rb, target_idx, kind))

        rl.addStretch()
        body.addWidget(rail)

        sec_panel = QFrame()
        sec_panel.setObjectName("secPanel")
        sec_panel.setFixedWidth(182)
        sp = QVBoxLayout(sec_panel)
        sp.setContentsMargins(10, 14, 10, 12)
        sp.setSpacing(3)

        sec_hdr = QLabel("SECTIONS")
        sec_hdr.setObjectName("secHeader")
        sp.addWidget(sec_hdr)
        sp.addSpacing(4)

        self.section_items = [
            ("Combat & Clicker", 0, "cps clicker hitreg ping anti ghost sword"),
            ("Crosshair", 1, "crosshair ring dot plus overlay color"),
            ("HUD", 12, "hud gui overlay fps ping cps keystrokes clock"),
            ("Macros", 2, "macro crossbow cb slot switch stay"),
            ("Recorder", 3, "record playback bridge"),
            ("Video Editor", 4, "video editor shaders effects glow vhs rgb montage export mp4"),
            ("Music", 5, "spotify youtube soundcloud mp3 volume"),
            ("Mods", 6, "mods roblox bloxstrap fps"),
            ("FFlags", 7, "fflag injector fastflags"),
            ("FFlag Presets", 8, "presets custom flags"),
            ("Tweaks", 9, "tweaks fps boost windows optimize speed ram power game mode ping latency"),
            ("Appearance", 10, "theme color font size"),
            ("Settings", 11, "settings priority update"),
        ]
        for name, index, _kw in self.section_items:
            btn = QPushButton(name)
            btn.setObjectName("navButton")
            btn.setCheckable(True)
            btn.clicked.connect(lambda checked=False, i=index: self.change_page(i))
            sp.addWidget(btn)
            self.nav_buttons.append((btn, index))

        sp.addStretch()



        body.addWidget(sec_panel)

        content = QFrame()
        content.setObjectName("content")
        cl = QVBoxLayout(content)
        cl.setContentsMargins(24, 18, 24, 16)
        cl.addWidget(self.pages)
        body.addWidget(content, 1)

        root.addLayout(body, 1)

        self.build_clicker_page()
        self.build_crosshair_page()
        self.build_macro_page()
        self.build_recorder_page()
        self.build_editor_page()
        self.build_music_page()
        self.build_mods_page()
        self.build_fflag_injector_page()
        self.build_fflag_presets_page()
        self.build_utilities_page()
        self.build_personalization_page()
        self.build_settings_page()
        self.build_hud_page()

        for _w in (self.findChildren(QSlider) + self.findChildren(QSpinBox)):
            _w.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
            _w.wheelEvent = lambda ev: ev.ignore()

        self.change_page(0)

    def _on_quick_search(self, text):
        q = text.strip().lower()
        if not q:
            return
        for name, idx, kw in getattr(self, "section_items", []):
            if q in name.lower() or q in kw:
                self.change_page(idx)
                break

    def make_scroll_page(self):
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setFrameShape(QFrame.Shape.NoFrame)
        container = QWidget()
        layout = QVBoxLayout(container)
        layout.setContentsMargins(2, 2, 12, 12)
        layout.setSpacing(14)
        scroll.setWidget(container)
        return scroll, layout

    def make_card(self, parent_layout, title, subtitle=None):
        card = QFrame()
        card.setObjectName("card")
        cl = QVBoxLayout(card)
        cl.setContentsMargins(16, 14, 16, 14)
        cl.setSpacing(10)
        hd = QLabel(title.upper())
        hd.setObjectName("cardTitle")
        cl.addWidget(hd)
        if subtitle:
            sb = QLabel(subtitle)
            sb.setObjectName("muted")
            sb.setWordWrap(True)
            cl.addWidget(sb)
        parent_layout.addWidget(card)
        return cl

    def build_clicker_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("Combat & Clicker")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        
        settings_card = self.make_card(layout, "Click Speed & Jitter")

        self.cps_slider, self.cps_value = self.add_setting(
            settings_card, "CPS", 10, 125,
            int(self.settings.value("cps", 16))
        )

        self.cdc_slider, self.cdc_value = self.add_setting(
            settings_card, "CDC (ms)", 20, 90,
            int(self.settings.value("cdc", 35))
        )

        ac_preset_card = self.make_card(
            layout,
            "Auto Clicker Presets",
            "Save custom CPS + CDC profiles with your own name and load them anytime."
        )
        p_row1 = QHBoxLayout()
        p_row1.setSpacing(10)
        self.ac_preset_combo = QComboBox()
        self.refresh_ac_preset_combo()
        load_p_btn = QPushButton("LOAD PRESET")
        load_p_btn.setObjectName("startButton")
        load_p_btn.clicked.connect(self.load_selected_ac_preset)
        del_p_btn = QPushButton("DELETE")
        del_p_btn.setObjectName("actionButton")
        del_p_btn.clicked.connect(self.delete_selected_ac_preset)
        p_row1.addWidget(self.ac_preset_combo, 1)
        p_row1.addWidget(load_p_btn)
        p_row1.addWidget(del_p_btn)
        ac_preset_card.addLayout(p_row1)

        p_row2 = QHBoxLayout()
        p_row2.setSpacing(10)
        self.ac_preset_name_input = QLineEdit()
        self.ac_preset_name_input.setPlaceholderText("Custom preset name (e.g. Ranked Sword, Godbridge)...")
        save_p_btn = QPushButton("SAVE NEW PRESET")
        save_p_btn.setObjectName("actionButton")
        save_p_btn.clicked.connect(self.save_named_ac_preset)
        p_row2.addWidget(self.ac_preset_name_input, 1)
        p_row2.addWidget(save_p_btn)
        ac_preset_card.addLayout(p_row2)

        # COMBAT HIT-REGISTRATION CARD (ANTI-GHOST HIT + HIT-REG OPTIMIZER)
        combat_box = self.make_card(
            layout,
            "Combat Hit-Registration",
            "Tune click timing and input frame duration for maximum damage registration in Roblox BedWars."
        )

        self.chk_anti_ghost = QCheckBox("Anti-Ghost Hit  â€”  Drift-free precision pacing (zero CPS cap, zero random pauses)")
        self.chk_anti_ghost.setChecked(self.anti_ghost_hit)
        self.chk_anti_ghost.stateChanged.connect(self.on_combat_settings_changed)
        combat_box.addWidget(self.chk_anti_ghost)

        self.chk_hitreg_opt = QCheckBox("Hit-Reg Optimizer  â€”  Crisp 9ms frame-synced click pulse so every hit registers at full CPS")
        self.chk_hitreg_opt.setChecked(self.hitreg_optimizer)
        self.chk_hitreg_opt.stateChanged.connect(self.on_combat_settings_changed)
        combat_box.addWidget(self.chk_hitreg_opt)

        ping_row = QHBoxLayout()
        ping_row.setSpacing(14)
        ping_lbl = QLabel("Ping Target (ms)")
        ping_lbl.setMinimumWidth(110)

        self.ping_slider = QSlider(Qt.Orientation.Horizontal)
        self.ping_slider.setRange(20, 350)
        self.ping_slider.setValue(self.target_ping_ms)

        self.ping_spin = QSpinBox()
        self.ping_spin.setRange(20, 350)
        self.ping_spin.setValue(self.target_ping_ms)
        self.ping_spin.setMinimumWidth(65)

        self.ping_slider.valueChanged.connect(self.ping_spin.setValue)
        self.ping_spin.valueChanged.connect(self.ping_slider.setValue)
        self.ping_slider.valueChanged.connect(self.on_combat_settings_changed)

        ping_row.addWidget(ping_lbl)
        ping_row.addWidget(self.ping_slider, 1)
        ping_row.addWidget(self.ping_spin)
        combat_box.addLayout(ping_row)

        self.hitreg_info_label = QLabel()
        self.hitreg_info_label.setObjectName("accentText")
        self.hitreg_info_label.setWordWrap(True)
        preset34_btn = QPushButton("34 HIT-REG PRESET")
        preset34_btn.setObjectName("startButton")
        preset34_btn.clicked.connect(self.apply_34_hitreg_preset)
        combat_box.addWidget(self.hitreg_info_label)
        combat_box.addWidget(preset34_btn)

        # TRACKING OPTIMIZER & MOUSE SMOOTHNESS CARD
        tracking_box = self.make_card(
            layout,
            "Tracking & Mouse Smoothness",
            "Eliminate micro-jitter and stabilize cursor tracking while clicking at high CPS."
        )

        self.chk_tracking_opt = QCheckBox("Tracking Optimizer")
        self.chk_tracking_opt.setChecked(self.tracking_optimizer)
        self.chk_tracking_opt.stateChanged.connect(self.on_tracking_settings_changed)
        tracking_box.addWidget(self.chk_tracking_opt)

        self.chk_mouse_smooth = QCheckBox("Mouse Smoothness")
        self.chk_mouse_smooth.setChecked(self.mouse_smoothness)
        self.chk_mouse_smooth.stateChanged.connect(self.on_tracking_settings_changed)
        tracking_box.addWidget(self.chk_mouse_smooth)

        smooth_row = QHBoxLayout()
        smooth_row.setSpacing(14)
        smooth_lbl = QLabel("Smoothness (%)")
        smooth_lbl.setMinimumWidth(110)

        self.smooth_slider = QSlider(Qt.Orientation.Horizontal)
        self.smooth_slider.setRange(0, 100)
        self.smooth_slider.setValue(self.smoothness_strength)

        self.smooth_spin = QSpinBox()
        self.smooth_spin.setRange(0, 100)
        self.smooth_spin.setValue(self.smoothness_strength)
        self.smooth_spin.setMinimumWidth(65)

        self.smooth_slider.valueChanged.connect(self.smooth_spin.setValue)
        self.smooth_spin.valueChanged.connect(self.smooth_slider.setValue)
        self.smooth_slider.valueChanged.connect(self.on_tracking_settings_changed)

        smooth_row.addWidget(smooth_lbl)
        smooth_row.addWidget(self.smooth_slider, 1)
        smooth_row.addWidget(self.smooth_spin)
        tracking_box.addLayout(smooth_row)


        binds_row = QHBoxLayout()
        binds_row.setSpacing(18)

        act_card_frame = QFrame()
        act_card_frame.setObjectName("card")
        act_layout = QVBoxLayout(act_card_frame)
        act_layout.setContentsMargins(20, 18, 20, 18)
        act_layout.setSpacing(18)

        act_title = QLabel("Activation Hotkey")
        act_title.setObjectName("cardTitle")
        act_layout.addWidget(act_title)

        act_desc = QLabel("Key or mouse button that toggles clicking ON/OFF.")
        act_desc.setObjectName("muted")
        act_desc.setWordWrap(True)
        act_layout.addWidget(act_desc)

        act_controls = QHBoxLayout()
        act_controls.setSpacing(10)
        self.activation_button = QPushButton()
        self.activation_button.setObjectName("hotkeyButton")
        self.activation_button.clicked.connect(
            lambda: self.start_capture("activation")
        )
        self.mode_combo = QComboBox()
        self.mode_combo.addItems(["Toggle", "Hold"])
        self.mode_combo.setCurrentText(self.activation_mode)
        self.mode_combo.setMinimumWidth(95)
        self.mode_combo.currentTextChanged.connect(self.on_mode_changed)
        act_controls.addWidget(self.activation_button, 1)
        act_controls.addWidget(self.mode_combo)
        act_layout.addLayout(act_controls)

        inp_card_frame = QFrame()
        inp_card_frame.setObjectName("card")
        inp_layout = QVBoxLayout(inp_card_frame)
        inp_layout.setContentsMargins(20, 18, 20, 18)
        inp_layout.setSpacing(18)

        inp_title = QLabel("Choose Input")
        inp_title.setObjectName("cardTitle")
        inp_layout.addWidget(inp_title)

        inp_desc = QLabel("Button or key that gets spam-clicked when active.")
        inp_desc.setObjectName("muted")
        inp_desc.setWordWrap(True)
        inp_layout.addWidget(inp_desc)

        self.click_button = QPushButton()
        self.click_button.setObjectName("hotkeyButton")
        self.click_button.clicked.connect(
            lambda: self.start_capture("click")
        )
        inp_layout.addWidget(self.click_button)

        binds_row.addWidget(act_card_frame, 1)
        binds_row.addWidget(inp_card_frame, 1)
        layout.addLayout(binds_row)

        simulator_card = self.make_card(layout, "Clicker Status & Controls")

        status_row = QHBoxLayout()
        self.simulator_status = QLabel("Status: STOPPED")
        self.simulator_status.setObjectName("statusOff")
        status_row.addWidget(self.simulator_status)

        status_row.addStretch()

        self.counter_label = QLabel("Clicks sent: 0")
        self.counter_label.setObjectName("muted")
        status_row.addWidget(self.counter_label)
        simulator_card.addLayout(status_row)

        controls = QHBoxLayout()
        controls.setSpacing(12)

        self.start_button = QPushButton("START")
        self.start_button.setObjectName("startButton")
        self.start_button.clicked.connect(self.start_simulator)

        self.stop_button = QPushButton("STOP")
        self.stop_button.setObjectName("stopButton")
        self.stop_button.clicked.connect(self.stop_simulator)

        save = QPushButton("SAVE CONFIGURATION")
        save.setObjectName("actionButton")
        save.clicked.connect(self.save_clicker_settings)

        controls.addWidget(self.start_button)
        controls.addWidget(self.stop_button)
        controls.addWidget(save)
        simulator_card.addLayout(controls)

        generator = self.make_card(
            layout,
            "Random MS Generator",
            "Generate randomized CPS and CDC values for natural timing."
        )

        self.generated_label = QLabel("No values generated yet.")
        self.generated_label.setObjectName("accentText")
        generator.addWidget(self.generated_label)

        generate = QPushButton("Generate Random Values")
        generate.setObjectName("actionButton")
        generate.clicked.connect(self.generate_values)
        generator.addWidget(generate)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def add_setting(self, layout, name, minimum, maximum, default):
        row = QHBoxLayout()
        row.setSpacing(14)

        label = QLabel(name)
        label.setMinimumWidth(75)

        slider = QSlider(Qt.Orientation.Horizontal)
        slider.setRange(minimum, maximum)
        slider.setValue(max(minimum, min(maximum, default)))

        value = QSpinBox()
        value.setRange(minimum, maximum)
        value.setValue(slider.value())
        value.setMinimumWidth(65)

        slider.valueChanged.connect(value.setValue)
        value.valueChanged.connect(slider.setValue)

        key_name = "cps" if "CPS" in name else "cdc"
        slider.valueChanged.connect(
            lambda v, k=key_name: self.settings.setValue(k, v)
        )

        row.addWidget(label)
        row.addWidget(slider, 1)
        row.addWidget(value)

        layout.addLayout(row)
        return slider, value

    def start_capture(self, mode):
        self.stop_simulator()
        self.capturing = mode
        if mode == "activation":
            self.activation_button.setText("Press ANY key or mouse button...")
        elif mode == "cb_hotkey":
            self.cb_hotkey_btn.setText("Press ANY key or mouse button...")
        elif mode == "qs_hotkey":
            self.qs_hotkey_btn.setText("Press ANY key or mouse button...")
        elif mode == "rec_record":
            self.rec_bind_btn.setText("Press ANY key or mouse button...")
        elif mode == "rec_play":
            self.rec_play_bind_btn.setText("Press ANY key or mouse button...")
        else:
            self.click_button.setText("Press input to spam (Left/Right/Key)...")

        threading.Timer(0.25, self._arm_capture, args=[mode]).start()

    def _arm_capture(self, mode):
        self._armed_mode = mode

    def hotkey_poll_loop(self):
        self._armed_mode = None
        prev_down = set()
        skip_vks = {0x10, 0x11, 0x12}

        while self.app_running:
            currently_down = set()
            for vk in range(0x01, 0xFF):
                if vk in skip_vks:
                    continue
                if user32.GetAsyncKeyState(vk) & 0x8000:
                    currently_down.add(vk)

            newly_pressed = currently_down - prev_down

            if self._armed_mode and newly_pressed:
                vk = next(iter(newly_pressed))
                mode = self._armed_mode
                self._armed_mode = None
                self.capturing = None
                self.signals.binding_captured.emit(mode, vk)
                prev_down = currently_down
                time.sleep(0.08)
                continue

            if not self._armed_mode:
                if self.rec_record_vk in newly_pressed:
                    self.toggle_recording()
                if self.rec_play_vk in newly_pressed:
                    self.toggle_playback()
                if self.cb_enabled and self.cb_hotkey_vk in newly_pressed:
                    threading.Thread(target=self.execute_cb_switch, daemon=True).start()
                if self.qs_enabled and self.qs_hotkey_vk in newly_pressed:
                    threading.Thread(target=self.execute_quick_swap, daemon=True).start()
                if getattr(self, "ss_enabled", False) and self.ss_hotkey_vk in newly_pressed:
                    threading.Thread(target=self.execute_slot_switch, daemon=True).start()
                if self.activation_mode == "Toggle":
                    if self.activation_vk in newly_pressed:
                        self.simulator_running = not self.simulator_running
                        self.signals.status_changed.emit(self.simulator_running)
                else:
                    is_held = self.activation_vk in currently_down
                    if is_held != self.simulator_running:
                        self.simulator_running = is_held
                        self.signals.status_changed.emit(self.simulator_running)

            prev_down = currently_down
            time.sleep(0.006)

    def on_binding_captured(self, mode, vk):
        if mode == "activation":
            self.activation_vk = vk
            self.settings.setValue("activation_vk", vk)
        elif mode == "cb_hotkey":
            self.cb_hotkey_vk = vk
            self.settings.setValue("cb_hotkey_vk", vk)
        elif mode == "qs_hotkey":
            self.qs_hotkey_vk = vk
            self.settings.setValue("qs_hotkey_vk", vk)
        elif mode == "ss_hotkey":
            self.ss_hotkey_vk = vk
            self.settings.setValue("ss_hotkey_vk", vk)
        elif mode == "rec_record":
            self.rec_record_vk = vk
            self.settings.setValue("rec_record_vk", vk)
        elif mode == "rec_play":
            self.rec_play_vk = vk
            self.settings.setValue("rec_play_vk", vk)
        else:
            self.click_vk = vk
            self.settings.setValue("click_vk", vk)
        self.refresh_binding_labels()
        self.update_hitreg_label()

    def on_mode_changed(self, mode):
        self.activation_mode = mode
        self.settings.setValue("activation_mode", mode)
        self.stop_simulator()

    def refresh_binding_labels(self):
        self.activation_button.setText(
            f"{self.activation_mode} Hotkey: {get_vk_name(self.activation_vk)}"
        )
        self.click_button.setText(
            f"Spam Input: {get_vk_name(self.click_vk)}"
        )
        if hasattr(self, "cb_hotkey_btn"):
            self.cb_hotkey_btn.setText(
                f"CB Switch Hotkey: {get_vk_name(self.cb_hotkey_vk)}"
            )
        if hasattr(self, "qs_hotkey_btn"):
            self.qs_hotkey_btn.setText(
                f"Quick-Swap Hotkey: {get_vk_name(self.qs_hotkey_vk)}"
            )
        if hasattr(self, "ss_hotkey_btn"):
            self.ss_hotkey_btn.setText(
                f"Slot Switch Hotkey: {get_vk_name(self.ss_hotkey_vk)}"
            )
        if hasattr(self, "rec_bind_btn"):
            self.rec_bind_btn.setText(
                f"Record Hotkey: {get_vk_name(self.rec_record_vk)}"
            )
        if hasattr(self, "rec_play_bind_btn"):
            self.rec_play_bind_btn.setText(
                f"Play Hotkey: {get_vk_name(self.rec_play_vk)}"
            )

    def start_simulator(self):
        self.simulator_running = True
        self.signals.status_changed.emit(True)

    def stop_simulator(self):
        self.simulator_running = False
        self.signals.status_changed.emit(False)

    def on_status_changed(self, running):
        if hasattr(self, "sidebar_pill"):
            self.sidebar_pill.setText("â—  ACTIVE" if running else "â—  READY")
        if running:
            self.simulator_status.setText("Status: RUNNING")
            self.simulator_status.setObjectName("statusOn")
        else:
            self.simulator_status.setText("Status: STOPPED")
            self.simulator_status.setObjectName("statusOff")
        self.simulator_status.style().unpolish(self.simulator_status)
        self.simulator_status.style().polish(self.simulator_status)

    def on_click_count_updated(self, count):
        self.counter_label.setText(f"Clicks sent: {count}")

    def on_combat_settings_changed(self, _=None):
        self.anti_ghost_hit = self.chk_anti_ghost.isChecked()
        self.hitreg_optimizer = self.chk_hitreg_opt.isChecked()
        self.settings.setValue("anti_ghost_hit", "true" if self.anti_ghost_hit else "false")
        if hasattr(self, "ping_slider"):
            self.target_ping_ms = self.ping_slider.value()
        self.settings.setValue("hitreg_optimizer", "true" if self.hitreg_optimizer else "false")
        self.settings.setValue("target_ping_ms", getattr(self, "target_ping_ms", 120))
        self.settings.setValue("tracking_optimizer", "true" if self.tracking_optimizer else "false")
        self.settings.setValue("mouse_smoothness", "true" if self.mouse_smoothness else "false")
        self.settings.setValue("smoothness_strength", self.smoothness_strength)
        self.settings.setValue("crosshair_enabled", "true" if self.crosshair_enabled else "false")
        self.settings.setValue("crosshair_size", self.crosshair_size)
        self.settings.setValue("crosshair_shape", self.crosshair_shape)
        self.settings.setValue("crosshair_thickness", self.crosshair_thickness)
        self.settings.setValue("crosshair_idle_color", self.crosshair_idle_color)
        self.settings.setValue("crosshair_active_color", self.crosshair_active_color)
        self.update_hitreg_label()

    def update_hitreg_label(self):
        if not hasattr(self, "hitreg_info_label"):
            return
        if self.anti_ghost_hit and self.hitreg_optimizer:
            self.hitreg_info_label.setText(
                "Mode: Max Ranked PvP  â€¢  Full-Speed Hit-Reg  â€¢  Drift-Free Pacing + Crisp 9ms Click Pulse"
            )
        elif self.anti_ghost_hit:
            self.hitreg_info_label.setText(
                "Mode: Anti-Ghost Hit Only  â€¢  Server hit-window pacing active (12-15 CPS melee cap)"
            )
        elif self.hitreg_optimizer:
            self.hitreg_info_label.setText(
                "Mode: Hit-Reg Optimizer Only  â€¢  Full CPS with frame-synced hold & Gaussian packet smoothing"
            )
        else:
            self.hitreg_info_label.setText(
                "Mode: Raw Uncapped CPS  â€¢  Best for high-CPS bridging & block placement"
            )

    def pick_crosshair_color(self, target):
        current = QColor(self.crosshair_idle_color if target == "idle" else self.crosshair_active_color)
        chosen = QColorDialog.getColor(current, self, "Choose Crosshair Color")
        if chosen.isValid():
            hex_val = chosen.name()
            if target == "idle":
                self.crosshair_idle_color = hex_val
                self.settings.setValue("crosshair_idle_color", hex_val)
                self.btn_xhair_idle_color.setText(f"Idle Color ({hex_val.upper()})")
            else:
                self.crosshair_active_color = hex_val
                self.settings.setValue("crosshair_active_color", hex_val)
                self.btn_xhair_active_color.setText(f"Active Color ({hex_val.upper()})")
            self.crosshair_overlay.update()

    def on_crosshair_settings_changed(self, _=None):
        self.crosshair_enabled = self.chk_crosshair.isChecked()
        self.crosshair_size = self.xhair_slider.value()
        self.crosshair_shape = self.xhair_shape_combo.currentText()
        self.crosshair_thickness = self.xhair_thick_slider.value()
        self.settings.setValue("crosshair_enabled", "true" if self.crosshair_enabled else "false")
        self.settings.setValue("crosshair_size", self.crosshair_size)
        self.settings.setValue("crosshair_shape", self.crosshair_shape)
        self.settings.setValue("crosshair_thickness", self.crosshair_thickness)
        self.settings.setValue("crosshair_idle_color", self.crosshair_idle_color)
        self.settings.setValue("crosshair_active_color", self.crosshair_active_color)
        if self.crosshair_enabled:
            self.crosshair_overlay.recenter()
            self.crosshair_overlay.show()
            self.crosshair_overlay.update()
        else:
            self.crosshair_overlay.hide()

    def on_tracking_settings_changed(self, _=None):
        self.tracking_optimizer = self.chk_tracking_opt.isChecked()
        self.mouse_smoothness = self.chk_mouse_smooth.isChecked()
        self.smoothness_strength = self.smooth_slider.value()
        self.settings.setValue("tracking_optimizer", "true" if self.tracking_optimizer else "false")
        self.settings.setValue("mouse_smoothness", "true" if self.mouse_smoothness else "false")
        self.settings.setValue("smoothness_strength", self.smoothness_strength)
        self.settings.setValue("crosshair_enabled", "true" if self.crosshair_enabled else "false")
        self.settings.setValue("crosshair_size", self.crosshair_size)
        self.settings.setValue("crosshair_shape", self.crosshair_shape)
        self.settings.setValue("crosshair_thickness", self.crosshair_thickness)
        self.settings.setValue("crosshair_idle_color", self.crosshair_idle_color)
        self.settings.setValue("crosshair_active_color", self.crosshair_active_color)

    def mouse_stabilizer_loop(self):
        class _POINT(ctypes.Structure):
            _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]
        class _MI(ctypes.Structure):
            _fields_ = [("dx", ctypes.c_long), ("dy", ctypes.c_long), ("mouseData", ctypes.c_ulong),
                        ("dwFlags", ctypes.c_ulong), ("time", ctypes.c_ulong), ("dwExtraInfo", ctypes.POINTER(ctypes.c_ulong))]
        class _U(ctypes.Union):
            _fields_ = [("mi", _MI)]
        class _INP(ctypes.Structure):
            _fields_ = [("type", ctypes.c_ulong), ("union", _U)]

        pt = _POINT()
        sz = ctypes.sizeof(_INP)
        last_x, last_y = None, None
        rem_x, rem_y = 0.0, 0.0

        def _rel_move(mdx, mdy):
            if mdx == 0 and mdy == 0:
                return
            inp = _INP(type=0)
            inp.union.mi = _MI(int(mdx), int(mdy), 0, 0x0001, 0, None)
            user32.SendInput(1, ctypes.byref(inp), sz)

        while self.app_running:
            if self.simulator_running and (getattr(self, "tracking_optimizer", False) or getattr(self, "mouse_smoothness", False)):
                user32.GetCursorPos(ctypes.byref(pt))
                if last_x is None:
                    last_x, last_y = pt.x, pt.y
                else:
                    dx = pt.x - last_x
                    dy = pt.y - last_y
                    last_x, last_y = pt.x, pt.y

                    # Only process real hand movement (ignore 0 or 3D camera center-lock resets > 180px)
                    if 0 < abs(dx) < 180 and 0 < abs(dy) < 180:
                        adj_x, adj_y = 0.0, 0.0
                        # Tracking Optimizer: cancels 1px jitter micro-shakes while keeping smooth horizontal tracking
                        if getattr(self, "tracking_optimizer", False):
                            if abs(dx) == 1 and abs(dy) <= 1:
                                adj_x -= dx * 0.5
                            if abs(dy) == 1 and abs(dx) >= 3:
                                # Dampen accidental vertical bounce during horizontal strafe-tracking
                                adj_y -= dy * 0.65

                        # Mouse Smoothness: applies gentle counter-dampening proportional to Smoothness Strength
                        if getattr(self, "mouse_smoothness", False):
                            strength = max(0, min(getattr(self, "smoothness_strength", 35), 100)) / 100.0
                            damp = strength * 0.28
                            adj_x -= dx * damp
                            adj_y -= dy * damp

                        rem_x += adj_x
                        rem_y += adj_y
                        ix, iy = int(rem_x), int(rem_y)
                        if ix != 0 or iy != 0:
                            rem_x -= ix
                            rem_y -= iy
                            _rel_move(ix, iy)
                            user32.GetCursorPos(ctypes.byref(pt))
                            last_x, last_y = pt.x, pt.y
                time.sleep(0.008)
            else:
                last_x, last_y = None, None
                rem_x, rem_y = 0.0, 0.0
                time.sleep(0.015)

    def click_worker_loop(self):
        try:
            ctypes.windll.kernel32.SetThreadPriority(
                ctypes.windll.kernel32.GetCurrentThread(), 15
            )
        except Exception:
            pass

        next_click_time = time.perf_counter()
        phase_step = 0
        while self.app_running:
            if self.simulator_running and not getattr(self, "cb_in_progress", False) and (time.perf_counter() - getattr(self, "last_cb_end_time", 0.0) >= 0.014):
                raw_cps = max(1, self.cps_slider.value())
                cdc_ms = self.cdc_slider.value()
                base_delay = 1.0 / raw_cps

                if self.hitreg_optimizer:
                    hold_sec = min(base_delay * 0.55, 0.0055)
                    phase_step = (phase_step + 1) % 8
                    ps = min(max(getattr(self, "target_ping_ms", 120) / 120.0, 0.75), 1.45)
                    sweep = ((phase_step - 3.5) / 3.5) * (0.00042 * ps)
                    jitter = sweep + random.gauss(0.0, (cdc_ms / 1000.0) * 0.03)
                else:
                    hold_sec = min(base_delay * 0.25, 0.0035)
                    jitter = random.uniform(-cdc_ms / 4000.0, cdc_ms / 4000.0)

                step = max(0.0022, base_delay + jitter)
                min_release_gap = max(0.0026, base_delay * 0.45)

                if self.anti_ghost_hit:
                    now = time.perf_counter()
                    if now - next_click_time > base_delay:
                        next_click_time = now

                    send_input_vk(self.click_vk, hold_sec=hold_sec)
                    self.simulated_clicks += 1
                    if self.simulated_clicks % 5 == 0:
                        self.signals.click_count_updated.emit(self.simulated_clicks)

                    next_click_time += step
                    sleep_for = next_click_time - time.perf_counter()
                    if sleep_for < min_release_gap:
                        precise_sleep(min_release_gap)
                        next_click_time = time.perf_counter()
                    else:
                        precise_sleep(sleep_for)
                else:
                    send_input_vk(self.click_vk, hold_sec=hold_sec)
                    self.simulated_clicks += 1
                    if self.simulated_clicks % 5 == 0:
                        self.signals.click_count_updated.emit(self.simulated_clicks)
                    rest_delay = max(min_release_gap, step - hold_sec)
                    precise_sleep(rest_delay)
            else:
                next_click_time = time.perf_counter()
                time.sleep(0.006)

    def save_clicker_settings(self):
        self.settings.setValue("cps", self.cps_slider.value())
        self.settings.setValue("cdc", self.cdc_slider.value())
        self.settings.setValue("activation_vk", self.activation_vk)
        self.settings.setValue("activation_mode", self.activation_mode)
        self.settings.setValue("click_vk", self.click_vk)
        self.settings.setValue("anti_ghost_hit", "true" if self.anti_ghost_hit else "false")
        self.settings.setValue("hitreg_optimizer", "true" if self.hitreg_optimizer else "false")
        self.settings.setValue("tracking_optimizer", "true" if self.tracking_optimizer else "false")
        self.settings.setValue("mouse_smoothness", "true" if self.mouse_smoothness else "false")
        self.settings.setValue("smoothness_strength", self.smoothness_strength)
        self.settings.setValue("crosshair_enabled", "true" if self.crosshair_enabled else "false")
        self.settings.setValue("crosshair_size", self.crosshair_size)
        self.settings.setValue("crosshair_shape", self.crosshair_shape)
        self.settings.setValue("crosshair_thickness", self.crosshair_thickness)
        self.settings.setValue("crosshair_idle_color", self.crosshair_idle_color)
        self.settings.setValue("crosshair_active_color", self.crosshair_active_color)
        self.generated_label.setText("Configuration saved!")

    def apply_34_hitreg_preset(self):
        self.cps_slider.setValue(115)
        self.cdc_slider.setValue(14)
        self.chk_anti_ghost.setChecked(True)
        self.chk_hitreg_opt.setChecked(True)
        self.save_clicker_settings()
        self.generated_label.setText("34 Hit-Reg Preset applied (115 CPS | 18ms CDC | Precision Pacing)!")

    def generate_values(self):
        cps = random.randint(10, 90)
        cdc = random.randint(20, 90)
        self.cps_slider.setValue(cps)
        self.cdc_slider.setValue(cdc)
        self.generated_label.setText(f"Generated CPS: {cps}  {chr(124)}  Generated CDC: {cdc}")

    def execute_cb_switch(self):
        was_clicking = self.simulator_running
        if was_clicking:
            self.simulator_running = False
        try:
            # Ensure mouse button is fully released before switching to CB
            _send_mouse_flag(0x0004)
            precise_sleep(0.015)

            cb_vk = 0x30 + self.cb_bow_slot
            sword_vk = 0x30 + self.cb_sword_slot
            delay_sec = max(0.030, self.cb_delay_ms / 1000.0)

            # 1. Equip Crossbow
            send_input_vk(cb_vk, hold_sec=0.020)
            precise_sleep(delay_sec)

            # 2. Fire Crossbow cleanly & release LMB before swapping back
            send_input_vk(0x01, hold_sec=0.025)
            _send_mouse_flag(0x0004)
            precise_sleep(max(delay_sec, 0.055))

            # 3. Equip Sword cleanly without buffered ghost swings
            send_input_vk(sword_vk, hold_sec=0.020)
            precise_sleep(0.045)
        finally:
            if was_clicking:
                self.simulator_running = True

    def save_cb_settings(self):
        self.cb_enabled = self.cb_enable_chk.isChecked()
        self.cb_sword_slot = int(self.cb_sword_combo.currentText())
        self.cb_bow_slot = int(self.cb_bow_combo.currentText())
        self.cb_delay_ms = self.cb_delay_slider.value()
        self.settings.setValue("cb_enabled", "true" if self.cb_enabled else "false")
        self.settings.setValue("cb_sword_slot", self.cb_sword_slot)
        self.settings.setValue("cb_bow_slot", self.cb_bow_slot)
        self.settings.setValue("cb_delay_ms", self.cb_delay_ms)
        self.settings.setValue("cb_hotkey_vk", self.cb_hotkey_vk)
        self.cb_status_label.setText("Crossbow Switch settings saved!")

    def build_crosshair_page(self):
        scroll, layout = self.make_scroll_page()
        heading = QLabel("Crosshair Overlay")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)
        box = self.make_card(layout, "Custom Center-Screen Crosshair")

        self.chk_crosshair = QCheckBox("Show Center-Screen Crosshair")
        self.chk_crosshair.setChecked(self.crosshair_enabled)
        self.chk_crosshair.stateChanged.connect(self.on_crosshair_settings_changed)
        box.addWidget(self.chk_crosshair)

        r1 = QHBoxLayout(); r1.setSpacing(14)
        l1 = QLabel("Crosshair Shape"); l1.setMinimumWidth(120)
        self.xhair_shape_combo = QComboBox()
        self.xhair_shape_combo.addItems(["Ring + Dot", "Plus (+)", "Cross (X)", "Dot Only"])
        self.xhair_shape_combo.setCurrentText(self.crosshair_shape)
        self.xhair_shape_combo.currentTextChanged.connect(self.on_crosshair_settings_changed)
        r1.addWidget(l1); r1.addWidget(self.xhair_shape_combo, 1); box.addLayout(r1)

        r2 = QHBoxLayout(); r2.setSpacing(14)
        l2 = QLabel("Crosshair Size (px)"); l2.setMinimumWidth(120)
        self.xhair_slider = QSlider(Qt.Orientation.Horizontal); self.xhair_slider.setRange(6, 40); self.xhair_slider.setValue(self.crosshair_size)
        self.xhair_spin = QSpinBox(); self.xhair_spin.setRange(6, 40); self.xhair_spin.setValue(self.crosshair_size); self.xhair_spin.setMinimumWidth(65)
        self.xhair_slider.valueChanged.connect(self.xhair_spin.setValue); self.xhair_spin.valueChanged.connect(self.xhair_slider.setValue)
        self.xhair_slider.valueChanged.connect(self.on_crosshair_settings_changed)
        r2.addWidget(l2); r2.addWidget(self.xhair_slider, 1); r2.addWidget(self.xhair_spin); box.addLayout(r2)

        r3 = QHBoxLayout(); r3.setSpacing(14)
        l3 = QLabel("Line Thickness"); l3.setMinimumWidth(120)
        self.xhair_thick_slider = QSlider(Qt.Orientation.Horizontal); self.xhair_thick_slider.setRange(1, 6); self.xhair_thick_slider.setValue(self.crosshair_thickness)
        self.xhair_thick_spin = QSpinBox(); self.xhair_thick_spin.setRange(1, 6); self.xhair_thick_spin.setValue(self.crosshair_thickness); self.xhair_thick_spin.setMinimumWidth(65)
        self.xhair_thick_slider.valueChanged.connect(self.xhair_thick_spin.setValue); self.xhair_thick_spin.valueChanged.connect(self.xhair_thick_slider.setValue)
        self.xhair_thick_slider.valueChanged.connect(self.on_crosshair_settings_changed)
        r3.addWidget(l3); r3.addWidget(self.xhair_thick_slider, 1); r3.addWidget(self.xhair_thick_spin); box.addLayout(r3)

        cr = QHBoxLayout(); cr.setSpacing(12)
        self.btn_xhair_idle_color = QPushButton(f"Idle Color ({self.crosshair_idle_color.upper()})")
        self.btn_xhair_idle_color.setObjectName("actionButton")
        self.btn_xhair_idle_color.clicked.connect(lambda: self.pick_crosshair_color("idle"))
        self.btn_xhair_active_color = QPushButton(f"Active Color ({self.crosshair_active_color.upper()})")
        self.btn_xhair_active_color.setObjectName("actionButton")
        self.btn_xhair_active_color.clicked.connect(lambda: self.pick_crosshair_color("active"))
        cr.addWidget(self.btn_xhair_idle_color); cr.addWidget(self.btn_xhair_active_color); box.addLayout(cr)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def build_macro_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("Macros")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        sub = QLabel("Automate instant BedWars item combos with custom hotbar slots.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        card = self.make_card(
            layout,
            "Crossbow Switch Macro (CB -> Fire -> Sword)",
            "Press your hotkey to swap to your Crossbow slot, fire, and instantly swap back to your Sword."
        )

        self.cb_enable_chk = QCheckBox("Enable Crossbow Switch Macro")
        self.cb_enable_chk.setChecked(self.cb_enabled)
        self.cb_enable_chk.stateChanged.connect(
            lambda _: setattr(self, "cb_enabled", self.cb_enable_chk.isChecked())
        )
        card.addWidget(self.cb_enable_chk)

        slots_row = QHBoxLayout()
        slots_row.setSpacing(16)

        slots_row.addWidget(QLabel("Sword Slot (1-9):"))
        self.cb_sword_combo = QComboBox()
        self.cb_sword_combo.addItems([str(i) for i in range(1, 10)])
        self.cb_sword_combo.setCurrentText(str(self.cb_sword_slot))
        self.cb_sword_combo.currentTextChanged.connect(
            lambda v: setattr(self, "cb_sword_slot", int(v))
        )
        slots_row.addWidget(self.cb_sword_combo)

        slots_row.addSpacing(12)

        slots_row.addWidget(QLabel("Crossbow Slot (1-9):"))
        self.cb_bow_combo = QComboBox()
        self.cb_bow_combo.addItems([str(i) for i in range(1, 10)])
        self.cb_bow_combo.setCurrentText(str(self.cb_bow_slot))
        self.cb_bow_combo.currentTextChanged.connect(
            lambda v: setattr(self, "cb_bow_slot", int(v))
        )
        slots_row.addWidget(self.cb_bow_combo)

        slots_row.addStretch()
        card.addLayout(slots_row)

        delay_row = QHBoxLayout()
        delay_row.setSpacing(14)
        delay_lbl = QLabel("Swap Delay (ms)")
        delay_lbl.setMinimumWidth(110)

        self.cb_delay_slider = QSlider(Qt.Orientation.Horizontal)
        self.cb_delay_slider.setRange(15, 150)
        self.cb_delay_slider.setValue(self.cb_delay_ms)

        self.cb_delay_spin = QSpinBox()
        self.cb_delay_spin.setRange(15, 150)
        self.cb_delay_spin.setValue(self.cb_delay_ms)
        self.cb_delay_spin.setMinimumWidth(65)

        self.cb_delay_slider.valueChanged.connect(self.cb_delay_spin.setValue)
        self.cb_delay_spin.valueChanged.connect(self.cb_delay_slider.setValue)
        self.cb_delay_slider.valueChanged.connect(
            lambda v: setattr(self, "cb_delay_ms", v)
        )

        delay_row.addWidget(delay_lbl)
        delay_row.addWidget(self.cb_delay_slider, 1)
        delay_row.addWidget(self.cb_delay_spin)
        card.addLayout(delay_row)

        btn_row = QHBoxLayout()
        btn_row.setSpacing(12)

        self.cb_hotkey_btn = QPushButton()
        self.cb_hotkey_btn.setObjectName("hotkeyButton")
        self.cb_hotkey_btn.clicked.connect(lambda: self.start_capture("cb_hotkey"))

        cb_save_btn = QPushButton("SAVE MACRO")
        cb_save_btn.setObjectName("startButton")
        cb_save_btn.clicked.connect(self.save_cb_settings)

        btn_row.addWidget(self.cb_hotkey_btn, 1)
        btn_row.addWidget(cb_save_btn)
        card.addLayout(btn_row)

        self.cb_status_label = QLabel("Click 'CB Switch Hotkey' to bind ANY key or mouse button.")
        self.cb_status_label.setObjectName("accentText")
        card.addWidget(self.cb_status_label)

        qs_card = self.make_card(
            layout,
            "Quick-Swap Macro (Pearl / Block / Heal -> Use -> Sword)",
            "Swap to any utility slot, use it, and swap straight back to your Sword."
        )
        self.qs_enable_chk = QCheckBox("Enable Quick-Swap Macro")
        self.qs_enable_chk.setChecked(self.qs_enabled)
        self.qs_enable_chk.stateChanged.connect(lambda _: setattr(self, "qs_enabled", self.qs_enable_chk.isChecked()))
        qs_card.addWidget(self.qs_enable_chk)

        qs_slots = QHBoxLayout()
        qs_slots.setSpacing(14)
        qs_slots.addWidget(QLabel("Sword Slot:"))
        self.qs_sword_combo = QComboBox()
        self.qs_sword_combo.addItems([str(i) for i in range(1, 10)])
        self.qs_sword_combo.setCurrentText(str(self.qs_sword_slot))
        qs_slots.addWidget(self.qs_sword_combo)

        qs_slots.addWidget(QLabel("Item Slot:"))
        self.qs_item_combo = QComboBox()
        self.qs_item_combo.addItems([str(i) for i in range(1, 10)])
        self.qs_item_combo.setCurrentText(str(self.qs_item_slot))
        qs_slots.addWidget(self.qs_item_combo)

        self.qs_rmb_chk = QCheckBox("Use Right-Click (RMB)")
        self.qs_rmb_chk.setChecked(self.qs_use_rmb)
        qs_slots.addWidget(self.qs_rmb_chk)
        qs_card.addLayout(qs_slots)

        qs_delay_row = QHBoxLayout()
        qs_delay_row.setSpacing(12)
        qs_delay_row.addWidget(QLabel("Swap Delay (ms):"))
        self.qs_delay_slider = QSlider(Qt.Orientation.Horizontal)
        self.qs_delay_slider.setRange(20, 150)
        self.qs_delay_slider.setValue(self.qs_delay_ms)
        self.qs_delay_spin = QSpinBox()
        self.qs_delay_spin.setRange(20, 150)
        self.qs_delay_spin.setValue(self.qs_delay_ms)
        self.qs_delay_slider.valueChanged.connect(self.qs_delay_spin.setValue)
        self.qs_delay_spin.valueChanged.connect(self.qs_delay_slider.setValue)
        qs_delay_row.addWidget(self.qs_delay_slider, 1)
        qs_delay_row.addWidget(self.qs_delay_spin)
        qs_card.addLayout(qs_delay_row)

        qs_btn_row = QHBoxLayout()
        qs_btn_row.setSpacing(12)
        self.qs_hotkey_btn = QPushButton(f"Quick-Swap Hotkey: {get_vk_name(self.qs_hotkey_vk)}")
        self.qs_hotkey_btn.setObjectName("actionButton")
        self.qs_hotkey_btn.clicked.connect(lambda: self.arm_capture("qs_hotkey"))
        qs_save_btn = QPushButton("SAVE QUICK-SWAP")
        qs_save_btn.setObjectName("startButton")
        qs_save_btn.clicked.connect(self.save_qs_settings)
        qs_btn_row.addWidget(self.qs_hotkey_btn)
        qs_btn_row.addWidget(qs_save_btn)
        qs_card.addLayout(qs_btn_row)

        self.qs_status_label = QLabel("")
        self.qs_status_label.setObjectName("accentText")
        qs_card.addWidget(self.qs_status_label)

        ss_card = self.make_card(layout, "Slot Switch Macro (Stay on Slot)")

        self.ss_enable_chk = QCheckBox("Enable Slot Switch Macro")
        self.ss_enable_chk.setChecked(self.ss_enabled)
        self.ss_enable_chk.stateChanged.connect(
            lambda _: setattr(self, "ss_enabled", self.ss_enable_chk.isChecked())
        )
        ss_card.addWidget(self.ss_enable_chk)

        ss_slot_row = QHBoxLayout()
        ss_slot_row.setSpacing(14)
        ss_slot_row.addWidget(QLabel("Target Hotbar Slot (1-9):"))
        self.ss_slot_combo = QComboBox()
        self.ss_slot_combo.addItems([str(i) for i in range(1, 10)])
        self.ss_slot_combo.setCurrentText(str(self.ss_target_slot))
        self.ss_slot_combo.currentTextChanged.connect(
            lambda v: setattr(self, "ss_target_slot", int(v))
        )
        ss_slot_row.addWidget(self.ss_slot_combo)
        ss_slot_row.addStretch()
        ss_card.addLayout(ss_slot_row)

        ss_btn_row = QHBoxLayout()
        ss_btn_row.setSpacing(12)
        self.ss_hotkey_btn = QPushButton(f"Slot Switch Hotkey: {get_vk_name(self.ss_hotkey_vk)}")
        self.ss_hotkey_btn.setObjectName("actionButton")
        self.ss_hotkey_btn.clicked.connect(lambda: self.arm_capture("ss_hotkey"))
        ss_save_btn = QPushButton("Save Slot Switch")
        ss_save_btn.setObjectName("startButton")
        ss_save_btn.clicked.connect(self.save_ss_settings)
        ss_btn_row.addWidget(self.ss_hotkey_btn)
        ss_btn_row.addWidget(ss_save_btn)
        ss_card.addLayout(ss_btn_row)

        self.ss_status_label = QLabel("")
        self.ss_status_label.setObjectName("accentText")
        ss_card.addWidget(self.ss_status_label)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def execute_slot_switch(self):
        slot_vk = 0x30 + max(1, min(int(self.ss_target_slot), 9))
        _emit_hw_key(slot_vk, False)
        precise_sleep(0.010)
        _emit_hw_key(slot_vk, True)
        self.last_cb_end_time = time.perf_counter()

    def save_ss_settings(self):
        self.ss_enabled = self.ss_enable_chk.isChecked()
        self.ss_target_slot = int(self.ss_slot_combo.currentText())
        self.settings.setValue("ss_enabled", "true" if self.ss_enabled else "false")
        self.settings.setValue("ss_target_slot", self.ss_target_slot)
        self.settings.setValue("ss_hotkey_vk", self.ss_hotkey_vk)
        self.ss_status_label.setText(f"Slot Switch saved (switches to Slot {self.ss_target_slot} and stays)!")

    def execute_quick_swap(self):
        if getattr(self, "cb_in_progress", False):
            return
        item_vk = 0x30 + self.qs_item_slot
        sword_vk = 0x30 + self.qs_sword_slot
        delay_sec = max(0.020, self.qs_delay_ms / 1000.0)
        btn_down = 0x0008 if self.qs_use_rmb else 0x0002
        btn_up = 0x0010 if self.qs_use_rmb else 0x0004
        self.cb_in_progress = True

        class _MI(ctypes.Structure):
            _fields_ = [("dx", ctypes.c_long), ("dy", ctypes.c_long), ("mouseData", ctypes.c_ulong),
                        ("dwFlags", ctypes.c_ulong), ("time", ctypes.c_ulong), ("dwExtraInfo", ctypes.POINTER(ctypes.c_ulong))]
        class _KI(ctypes.Structure):
            _fields_ = [("wVk", ctypes.c_ushort), ("wScan", ctypes.c_ushort), ("dwFlags", ctypes.c_ulong),
                        ("time", ctypes.c_ulong), ("dwExtraInfo", ctypes.POINTER(ctypes.c_ulong))]
        class _U(ctypes.Union):
            _fields_ = [("mi", _MI), ("ki", _KI)]
        class _INP(ctypes.Structure):
            _fields_ = [("type", ctypes.c_ulong), ("union", _U)]

        sz = ctypes.sizeof(_INP)
        def _hm(fl):
            i = _INP(type=0); i.union.mi = _MI(0, 0, 0, fl, 0, None)
            user32.SendInput(1, ctypes.byref(i), sz)
        def _hk(vk, fl):
            sc = user32.MapVirtualKeyW(vk, 0)
            i = _INP(type=1); i.union.ki = _KI(vk, sc, (0x0008 | fl) if sc else fl, 0, None)
            user32.SendInput(1, ctypes.byref(i), sz)

        try:
            _hm(0x0004)
            precise_sleep(0.004)
            _hk(item_vk, 0); precise_sleep(0.012); _hk(item_vk, 2)
            precise_sleep(delay_sec)
            _hm(btn_down); precise_sleep(0.018); _hm(btn_up)
            precise_sleep(delay_sec)
            _hk(sword_vk, 0); precise_sleep(0.012); _hk(sword_vk, 2)
            precise_sleep(0.014)
        finally:
            self.cb_in_progress = False

    def save_qs_settings(self):
        self.qs_enabled = self.qs_enable_chk.isChecked()
        self.qs_sword_slot = int(self.qs_sword_combo.currentText())
        self.qs_item_slot = int(self.qs_item_combo.currentText())
        self.qs_delay_ms = self.qs_delay_slider.value()
        self.qs_use_rmb = self.qs_rmb_chk.isChecked()
        self.settings.setValue("qs_enabled", "true" if self.qs_enabled else "false")
        self.settings.setValue("qs_sword_slot", self.qs_sword_slot)
        self.settings.setValue("qs_item_slot", self.qs_item_slot)
        self.settings.setValue("qs_delay_ms", self.qs_delay_ms)
        self.settings.setValue("qs_use_rmb", "true" if self.qs_use_rmb else "false")
        self.settings.setValue("qs_hotkey_vk", self.qs_hotkey_vk)
        self.qs_status_label.setText("Quick-Swap Macro saved!")

    def build_recorder_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("Input Recorder")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        sub = QLabel("Zero-FPS-drop nanosecond input recorder for bridging, combos, and repeatable actions.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        ctrl_card = self.make_card(
            layout,
            "Recorder Controls & Hotkeys",
            "Lightweight native event capture with zero screen-recording overhead so FPS stays untouched."
        )

        self.rec_status_label = QLabel("Status: IDLE  â€¢  0 actions recorded")
        self.rec_status_label.setObjectName("accentText")
        ctrl_card.addWidget(self.rec_status_label)

        btn_row = QHBoxLayout()
        btn_row.setSpacing(10)

        rec_start_btn = QPushButton("RECORD / STOP")
        rec_start_btn.setObjectName("stopButton")
        rec_start_btn.clicked.connect(self.toggle_recording)

        rec_play_btn = QPushButton("PLAY / STOP")
        rec_play_btn.setObjectName("startButton")
        rec_play_btn.clicked.connect(self.toggle_playback)

        rec_clear_btn = QPushButton("CLEAR")
        rec_clear_btn.setObjectName("actionButton")
        rec_clear_btn.clicked.connect(self.clear_recording)

        btn_row.addWidget(rec_start_btn)
        btn_row.addWidget(rec_play_btn)
        btn_row.addWidget(rec_clear_btn)
        ctrl_card.addLayout(btn_row)

        hk_row = QHBoxLayout()
        hk_row.setSpacing(10)

        self.rec_bind_btn = QPushButton()
        self.rec_bind_btn.setObjectName("hotkeyButton")
        self.rec_bind_btn.clicked.connect(lambda: self.start_capture("rec_record"))

        self.rec_play_bind_btn = QPushButton()
        self.rec_play_bind_btn.setObjectName("hotkeyButton")
        self.rec_play_bind_btn.clicked.connect(lambda: self.start_capture("rec_play"))

        hk_row.addWidget(self.rec_bind_btn, 1)
        hk_row.addWidget(self.rec_play_bind_btn, 1)
        ctrl_card.addLayout(hk_row)

        opts_card = self.make_card(
            layout,
            "Playback & File Options",
            "Customize playback speed, looping, and save/load macro files."
        )

        self.chk_rec_mouse_move = QCheckBox("Record Mouse Cursor Path (Leave unchecked for pure keyboard + click speed)")
        self.chk_rec_mouse_move.stateChanged.connect(
            lambda _: setattr(self, "rec_record_mouse_move", self.chk_rec_mouse_move.isChecked())
        )
        opts_card.addWidget(self.chk_rec_mouse_move)

        self.chk_rec_loop = QCheckBox("Loop Playback Continuously Until Stopped")
        self.chk_rec_loop.stateChanged.connect(
            lambda _: setattr(self, "rec_loop", self.chk_rec_loop.isChecked())
        )
        opts_card.addWidget(self.chk_rec_loop)

        spd_row = QHBoxLayout()
        spd_row.addWidget(QLabel("Playback Speed:"))
        self.rec_speed_combo = QComboBox()
        self.rec_speed_combo.addItems(["0.5x", "0.75x", "1.0x (Normal)", "1.25x", "1.5x", "2.0x"])
        self.rec_speed_combo.setCurrentText("1.0x (Normal)")
        self.rec_speed_combo.currentTextChanged.connect(self.on_rec_speed_changed)
        spd_row.addWidget(self.rec_speed_combo)
        spd_row.addStretch()
        opts_card.addLayout(spd_row)

        file_row = QHBoxLayout()
        file_row.setSpacing(10)

        save_rec_btn = QPushButton("SAVE MACRO (.JSON)")
        save_rec_btn.setObjectName("actionButton")
        save_rec_btn.clicked.connect(self.save_recording_file)

        load_rec_btn = QPushButton("LOAD MACRO (.JSON)")
        load_rec_btn.setObjectName("actionButton")
        load_rec_btn.clicked.connect(self.load_recording_file)

        file_row.addWidget(save_rec_btn)
        file_row.addWidget(load_rec_btn)
        opts_card.addLayout(file_row)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def build_editor_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("Video Editor")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        top_card = self.make_card(layout, "Clip Preview & Timeline")
        self.ve_video_path = ""
        self.ve_playing = False
        self.ve_frame_img = None

        self.ve_preview_lbl = QLabel("No clip loaded — click 'Import Video' to load an MP4 / MKV / MOV clip")
        self.ve_preview_lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.ve_preview_lbl.setMinimumHeight(240)
        self.ve_preview_lbl.setStyleSheet("background: #090b10; border: 1px solid #1e2532; border-radius: 6px; color: #7d8590;")
        top_card.addWidget(self.ve_preview_lbl)

        scrubber_row = QHBoxLayout(); scrubber_row.setSpacing(10)
        self.ve_time_lbl = QLabel("00:00"); self.ve_time_lbl.setMinimumWidth(42)
        self.ve_scrubber = QSlider(Qt.Orientation.Horizontal); self.ve_scrubber.setRange(0, 1000)
        self.ve_scrubber.sliderMoved.connect(self._ve_seek_preview)
        scrubber_row.addWidget(self.ve_time_lbl); scrubber_row.addWidget(self.ve_scrubber, 1)
        top_card.addLayout(scrubber_row)

        tr_btns = QHBoxLayout(); tr_btns.setSpacing(10)
        imp_btn = QPushButton("Import Video"); imp_btn.setObjectName("startButton")
        imp_btn.clicked.connect(self._ve_import_video)
        self.ve_play_btn = QPushButton("Play / Pause"); self.ve_play_btn.setObjectName("actionButton")
        self.ve_play_btn.clicked.connect(self._ve_toggle_play)
        exp_btn = QPushButton("Export Rendered MP4"); exp_btn.setObjectName("startButton")
        exp_btn.clicked.connect(self._ve_export_video)
        tr_btns.addWidget(imp_btn); tr_btns.addWidget(self.ve_play_btn); tr_btns.addStretch(); tr_btns.addWidget(exp_btn)
        top_card.addLayout(tr_btns)

        fx_card = self.make_card(layout, "Shaders & Visual Effects")
        sh_row = QHBoxLayout(); sh_row.setSpacing(12)
        sh_lbl = QLabel("Shader Preset"); sh_lbl.setMinimumWidth(120)
        self.ve_shader_combo = QComboBox()
        self.ve_shader_combo.addItems([
            "None (Clean)", "Montage Glow & Pop", "Chromatic Aberration (RGB Split)",
            "VHS / CRT Scanlines", "Cyberpunk Neon", "High-Contrast PvP",
            "Noir Monochrome", "Inverted Negative"
        ])
        self.ve_shader_combo.currentTextChanged.connect(self._ve_render_preview_frame)
        sh_row.addWidget(sh_lbl); sh_row.addWidget(self.ve_shader_combo, 1)
        fx_card.addLayout(sh_row)

        def _add_fx_slider(parent, label_text, lo, hi, default_v):
            r = QHBoxLayout(); r.setSpacing(12)
            lb = QLabel(label_text); lb.setMinimumWidth(120)
            sl = QSlider(Qt.Orientation.Horizontal); sl.setRange(lo, hi); sl.setValue(default_v)
            sp = QSpinBox(); sp.setRange(lo, hi); sp.setValue(default_v); sp.setMinimumWidth(65)
            sl.valueChanged.connect(sp.setValue); sp.valueChanged.connect(sl.setValue)
            sl.valueChanged.connect(self._ve_render_preview_frame)
            r.addWidget(lb); r.addWidget(sl, 1); r.addWidget(sp)
            parent.addLayout(r)
            return sl

        self.ve_bright_sl = _add_fx_slider(fx_card, "Brightness", -80, 80, 0)
        self.ve_contrast_sl = _add_fx_slider(fx_card, "Contrast (%)", 50, 200, 100)
        self.ve_sat_sl = _add_fx_slider(fx_card, "Saturation (%)", 0, 220, 100)
        self.ve_rgb_sl = _add_fx_slider(fx_card, "RGB Split (px)", 0, 18, 0)
        self.ve_vignette_sl = _add_fx_slider(fx_card, "Vignette (%)", 0, 100, 0)
        self.ve_speed_sl = _add_fx_slider(fx_card, "Clip Speed (%)", 25, 200, 100)

        self.ve_status_lbl = QLabel("Ready — import a clip to preview shaders & export MP4.")
        self.ve_status_lbl.setObjectName("accentText")
        fx_card.addWidget(self.ve_status_lbl)

        self.ve_timer = QTimer(self)
        self.ve_timer.setInterval(33)
        self.ve_timer.timeout.connect(self._ve_tick_playback)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def refresh_editor_list(self):
        pass

    def on_rec_status_updated(self, msg):
        if hasattr(self, "rec_status_label"):
            self.rec_status_label.setText(msg)

    def _ve_import_video(self):
        path, _ = QFileDialog.getOpenFileName(self, "Select Video Clip", "", "Video Files (*.mp4 *.mkv *.avi *.mov *.webm)")
        if not path:
            return
        self.ve_video_path = path
        self.ve_scrubber.setValue(0)
        self._ve_grab_frame_at_ratio(0.0)
        self.ve_status_lbl.setText(f"Loaded: {os.path.basename(path)}")

    def _ve_toggle_play(self):
        if not self.ve_video_path:
            return
        self.ve_playing = not self.ve_playing
        self.ve_timer.start() if self.ve_playing else self.ve_timer.stop()

    def _ve_tick_playback(self):
        if not self.ve_playing or not self.ve_video_path:
            return
        step = max(1, int(round(4 * (self.ve_speed_sl.value() / 100.0))))
        nxt = (self.ve_scrubber.value() + step) % 1000
        self.ve_scrubber.setValue(nxt)
        self._ve_grab_frame_at_ratio(nxt / 1000.0)

    def _ve_seek_preview(self, val):
        if self.ve_video_path:
            self._ve_grab_frame_at_ratio(val / 1000.0)

    def _ve_grab_frame_at_ratio(self, ratio):
        if not self.ve_video_path:
            return
        try:
            import cv2
            cap = cv2.VideoCapture(self.ve_video_path)
            total = int(cap.get(cv2.CAP_PROP_FRAME_COUNT)) or 1
            fps = cap.get(cv2.CAP_PROP_FPS) or 30.0
            tf = min(total - 1, max(0, int(total * ratio)))
            cap.set(cv2.CAP_PROP_POS_FRAMES, tf)
            ok, frame = cap.read()
            cap.release()
            if ok and frame is not None:
                sec = int(tf / max(1.0, fps))
                self.ve_time_lbl.setText(f"{sec // 60:02d}:{sec % 60:02d}")
                rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
                h, w, ch = rgb.shape
                self.ve_frame_img = QImage(rgb.data, w, h, ch * w, QImage.Format.Format_RGB888).copy()
                self._ve_render_preview_frame()
                return
        except Exception:
            pass
        try:
            tmp_png = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_ve_preview.png")
            subprocess.run(["ffmpeg", "-y", "-ss", str(round(ratio * 10.0, 2)), "-i", self.ve_video_path, "-vframes", "1", tmp_png],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000)
            if os.path.exists(tmp_png):
                img = QImage(tmp_png)
                if not img.isNull():
                    self.ve_frame_img = img.convertToFormat(QImage.Format.Format_RGB888)
                    self._ve_render_preview_frame()
        except Exception:
            pass

    def _ve_apply_shader_to_qimage(self, src_img):
        from PySide6.QtGui import QRadialGradient
        img = src_img.scaled(640, 360, Qt.AspectRatioMode.KeepAspectRatio, Qt.TransformationMode.SmoothTransformation).convertToFormat(QImage.Format.Format_ARGB32)
        w, h = img.width(), img.height()
        preset = self.ve_shader_combo.currentText()
        bright = self.ve_bright_sl.value()
        contrast = self.ve_contrast_sl.value() / 100.0
        rgb_shift = self.ve_rgb_sl.value()
        vig = self.ve_vignette_sl.value() / 100.0

        if preset == "Montage Glow & Pop":
            contrast = max(contrast, 1.22); bright += 10
        elif preset == "Chromatic Aberration (RGB Split)":
            rgb_shift = max(rgb_shift, 6)
        elif preset == "High-Contrast PvP":
            contrast = max(contrast, 1.35)
        elif preset == "Inverted Negative":
            img.invertPixels()

        out = QImage(img)
        p = QPainter(out)
        if preset == "Cyberpunk Neon":
            p.fillRect(0, 0, w, h, QColor(140, 30, 220, 42))
        elif preset == "Montage Glow & Pop":
            p.fillRect(0, 0, w, h, QColor(255, 220, 170, 24))
        elif preset == "Noir Monochrome":
            p.end()
            out = out.convertToFormat(QImage.Format.Format_Grayscale8).convertToFormat(QImage.Format.Format_ARGB32)
            p = QPainter(out)

        if bright > 0:
            p.fillRect(0, 0, w, h, QColor(255, 255, 255, min(140, int(bright * 1.4))))
        elif bright < 0:
            p.fillRect(0, 0, w, h, QColor(0, 0, 0, min(160, int(-bright * 1.6))))

        if contrast > 1.01:
            p.setCompositionMode(QPainter.CompositionMode.CompositionMode_Overlay)
            p.setOpacity(min(0.65, (contrast - 1.0) * 0.85))
            p.drawImage(0, 0, out)
            p.setCompositionMode(QPainter.CompositionMode.CompositionMode_SourceOver)
            p.setOpacity(1.0)

        if rgb_shift > 0:
            p.setCompositionMode(QPainter.CompositionMode.CompositionMode_Screen)
            p.setOpacity(0.32)
            p.drawImage(-rgb_shift, 0, img)
            p.drawImage(rgb_shift, 0, img)
            p.setCompositionMode(QPainter.CompositionMode.CompositionMode_SourceOver)
            p.setOpacity(1.0)

        if preset == "VHS / CRT Scanlines":
            pen = QPen(QColor(0, 0, 0, 95)); pen.setWidth(1); p.setPen(pen)
            for y in range(0, h, 3):
                p.drawLine(0, y, w, y)

        if vig > 0.01:
            grad = QRadialGradient(w / 2.0, h / 2.0, max(w, h) * 0.62)
            grad.setColorAt(0.45, QColor(0, 0, 0, 0))
            grad.setColorAt(1.0, QColor(0, 0, 0, min(230, int(vig * 220))))
            p.fillRect(0, 0, w, h, grad)
        p.end()
        return out

    def _ve_render_preview_frame(self):
        if self.ve_frame_img is not None:
            self.ve_preview_lbl.setPixmap(QPixmap.fromImage(self._ve_apply_shader_to_qimage(self.ve_frame_img)))

    def _ve_export_video(self):
        if not self.ve_video_path:
            self.ve_status_lbl.setText("Import a video clip first before exporting!")
            return
        out_path, _ = QFileDialog.getSaveFileName(self, "Export Rendered Clip", "slaughter_edit.mp4", "MP4 Video (*.mp4)")
        if not out_path:
            return
        preset = self.ve_shader_combo.currentText()
        bright = round(self.ve_bright_sl.value() / 100.0, 2)
        contrast = round(self.ve_contrast_sl.value() / 100.0, 2)
        sat = round(self.ve_sat_sl.value() / 100.0, 2)
        spd = max(0.25, min(self.ve_speed_sl.value() / 100.0, 2.0))
        rgb = self.ve_rgb_sl.value()
        if preset == "Montage Glow & Pop":
            contrast = max(contrast, 1.25); sat = max(sat, 1.35)
        elif preset == "High-Contrast PvP":
            contrast = max(contrast, 1.35)
        elif preset == "Noir Monochrome":
            sat = 0.0
        vf_parts = [f"eq=brightness={bright}:contrast={contrast}:saturation={sat}", f"setpts={round(1.0/spd, 3)}*PTS"]
        if preset == "Chromatic Aberration (RGB Split)" or rgb > 0:
            vf_parts.append(f"rgbashift=rh=-{max(4, rgb)}:bh={max(4, rgb)}")
        if preset == "VHS / CRT Scanlines":
            vf_parts.append("drawgrid=w=0:h=3:t=1:c=black@0.45")
        if preset == "Cyberpunk Neon":
            vf_parts.append("colorbalance=rs=0.15:bs=0.25")
        if preset == "Inverted Negative":
            vf_parts.append("negate")
        if self.ve_vignette_sl.value() > 0:
            vf_parts.append("vignette=PI/4")
        self.ve_status_lbl.setText("Rendering MP4 with shaders...")
        QApplication.processEvents()
        try:
            res = subprocess.run(["ffmpeg", "-y", "-i", self.ve_video_path, "-vf", ",".join(vf_parts), "-an", "-c:v", "libx264", "-preset", "fast", out_path],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, creationflags=0x08000000)
            self.ve_status_lbl.setText(f"Exported -> {os.path.basename(out_path)}" if res.returncode == 0 else "Export requires FFmpeg in PATH.")
        except Exception:
            self.ve_status_lbl.setText("FFmpeg not found in PATH — live preview shaders still active!")


    def on_rec_speed_changed(self, text):
        self.rec_speed = float(text.split("x")[0])

    def on_rec_status_updated(self, text):
        if hasattr(self, "rec_status_label"):
            self.rec_status_label.setText(text)
        self.refresh_editor_list()

    def clear_recording(self):
        self.rec_recording = False
    def on_rec_speed_changed(self, text):
        self.rec_speed = float(text.split("x")[0])

    def on_rec_status_updated(self, text):
        if hasattr(self, "rec_status_label"):
            self.rec_status_label.setText(text)
        if hasattr(self, "refresh_editor_list"):
            self.refresh_editor_list()

    def clear_recording(self):
        self.rec_recording = False
        self.rec_playing = False
        self.rec_events = []
        self.signals.rec_status_updated.emit("Status: CLEARED  â€¢  0 actions recorded")


    def toggle_recording(self):
        if self.rec_playing:
            return
        if not self.rec_recording:
            self.rec_events = []
            self.rec_recording = True
            self.signals.rec_status_updated.emit("Status: RECORDING... (Press Record Hotkey again to stop)")
            threading.Thread(target=self.record_worker_loop, daemon=True).start()
        else:
            self.rec_recording = False
            self.signals.rec_status_updated.emit(
                f"Status: SAVED IN MEMORY  â€¢  {len(self.rec_events)} actions ready"
            )

    def record_worker_loop(self):
        prev_down = set()
        for vk in range(0x01, 0xFF):
            if user32.GetAsyncKeyState(vk) & 0x8000:
                prev_down.add(vk)

        last_time = time.perf_counter()

        class POINT(ctypes.Structure):
            _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]

        pt = POINT()
        user32.GetCursorPos(ctypes.byref(pt))
        prev_xy = (pt.x, pt.y)

        ignore_vks = {0x10, 0x11, 0x12, self.rec_record_vk, self.rec_play_vk}

        while self.rec_recording and self.app_running:
            now = time.perf_counter()
            currently_down = set()

            for vk in range(0x01, 0xFF):
                if vk in ignore_vks:
                    continue
                if user32.GetAsyncKeyState(vk) & 0x8000:
                    currently_down.add(vk)

            for vk in (currently_down - prev_down):
                dt = now - last_time
                last_time = now
                self.rec_events.append({"t": dt, "type": "down", "vk": vk})

            for vk in (prev_down - currently_down):
                dt = now - last_time
                last_time = now
                self.rec_events.append({"t": dt, "type": "up", "vk": vk})

            if self.rec_record_mouse_move:
                user32.GetCursorPos(ctypes.byref(pt))
                xy = (pt.x, pt.y)
                if xy != prev_xy:
                    dt = now - last_time
                    last_time = now
                    self.rec_events.append({"t": dt, "type": "move", "x": xy[0], "y": xy[1]})
                    prev_xy = xy

            prev_down = currently_down
            time.sleep(0.002)

    def toggle_playback(self):
        if self.rec_recording or not self.rec_events:
            return
        if not self.rec_playing:
            self.rec_playing = True
            self.signals.rec_status_updated.emit(
                f"Status: PLAYING ({len(self.rec_events)} actions)..."
            )
            threading.Thread(target=self.playback_worker_loop, daemon=True).start()
        else:
            self.rec_playing = False
            self.signals.rec_status_updated.emit("Status: STOPPED")

    def _send_raw_state(self, vk, is_down):
        if vk in MOUSE_DOWN_UP:
            down, up = MOUSE_DOWN_UP[vk]
            user32.mouse_event(down if is_down else up, 0, 0, 0, 0)
        elif vk in XBUTTON_DOWN_UP:
            down, up, xdata = XBUTTON_DOWN_UP[vk]
            user32.mouse_event(down if is_down else up, 0, 0, xdata, 0)
        else:
            user32.keybd_event(vk, 0, 0 if is_down else 0x0002, 0)

    def playback_worker_loop(self):
        while self.rec_playing and self.app_running:
            for ev in list(self.rec_events):
                if not self.rec_playing or not self.app_running:
                    break
                wait = ev["t"] / max(0.1, self.rec_speed)
                if wait > 0:
                    time.sleep(wait)
                etype = ev["type"]
                if etype == "down":
                    self._send_raw_state(ev["vk"], True)
                elif etype == "up":
                    self._send_raw_state(ev["vk"], False)
                elif etype == "move":
                    user32.SetCursorPos(ev["x"], ev["y"])
            if not self.rec_loop:
                break

        self.rec_playing = False
        self.signals.rec_status_updated.emit(
            f"Status: FINISHED  â€¢  {len(self.rec_events)} actions ready"
        )

    def save_recording_file(self):
        if not self.rec_events:
            self.signals.rec_status_updated.emit("Nothing recorded yet to save!")
            return
        path, _ = QFileDialog.getSaveFileName(self, "Save Macro", "macro.json", "JSON Files (*.json)")
        if path:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(self.rec_events, f)
            self.signals.rec_status_updated.emit(f"Saved {len(self.rec_events)} actions to file!")

    def load_recording_file(self):
        path, _ = QFileDialog.getOpenFileName(self, "Load Macro", "", "JSON Files (*.json)")
        if path:
            with open(path, "r", encoding="utf-8") as f:
                self.rec_events = json.load(f)
            self.signals.rec_status_updated.emit(
                f"Loaded {len(self.rec_events)} actions from file!"
            )


    def build_music_page(self):
        scroll, layout = self.make_scroll_page()
        heading = QLabel("Music")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        wc = self.make_card(layout, "Web Music Players (Browser — No App Needed)")
        wb = QHBoxLayout(); wb.setSpacing(10)

        b1 = QPushButton("Spotify Web Player"); b1.setObjectName("startButton")
        b1.clicked.connect(lambda: webbrowser.open("https://" + "https://spotify.com"))

        b2 = QPushButton("YouTube Music"); b2.setObjectName("actionButton")
        b2.clicked.connect(lambda: webbrowser.open("https://" + "https://youtube.com"))

        b3 = QPushButton("SoundCloud"); b3.setObjectName("actionButton")
        b3.clicked.connect(lambda: webbrowser.open("https://" + "soundcloud.com"))

        wb.addWidget(b1); wb.addWidget(b2); wb.addWidget(b3)
        wc.addLayout(wb)

        lc = self.make_card(layout, "Local Audio Player (MP3 / WAV / OGG)")
        self.playlist_box = QListWidget(); self.playlist_box.setMinimumHeight(150)
        self.playlist_files = []
        self.playlist_box.itemDoubleClicked.connect(self.play_selected_track)
        lc.addWidget(self.playlist_box)

        vol_row = QHBoxLayout(); vol_row.setSpacing(12)
        vol_lbl = QLabel("Volume")
        vol_lbl.setMinimumWidth(65)
        self.music_vol_slider = QSlider(Qt.Orientation.Horizontal)
        self.music_vol_slider.setRange(0, 100)
        self.music_vol_slider.setValue(70)
        self.music_vol_val = QLabel("70%")
        self.music_vol_val.setMinimumWidth(40)
        self.music_vol_slider.valueChanged.connect(self.on_music_volume_changed)
        vol_row.addWidget(vol_lbl); vol_row.addWidget(self.music_vol_slider, 1); vol_row.addWidget(self.music_vol_val)
        lc.addLayout(vol_row)

        mb = QHBoxLayout(); mb.setSpacing(10)
        ab = QPushButton("Add Songs"); ab.setObjectName("actionButton"); ab.clicked.connect(self.add_local_songs)
        pb = QPushButton("Play / Pause"); pb.setObjectName("startButton"); pb.clicked.connect(self.toggle_local_music)
        mb.addWidget(ab); mb.addWidget(pb); lc.addLayout(mb)

        if HAS_MULTIMEDIA:
            self.media_player = QMediaPlayer()
            self.audio_output = QAudioOutput()
            self.audio_output.setVolume(0.7)
            self.media_player.setAudioOutput(self.audio_output)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def on_music_volume_changed(self, val):
        self.music_vol_val.setText(f"{val}%")
        if HAS_MULTIMEDIA and hasattr(self, "audio_output"):
            self.audio_output.setVolume(val / 100.0)

    def add_local_songs(self):
        files, _ = QFileDialog.getOpenFileNames(self, "Select Audio Files", "", "Audio Files (*.mp3 *.wav *.ogg)")
        for fp in files:
            if fp not in self.playlist_files:
                self.playlist_files.append(fp)
                self.playlist_box.addItem(os.path.basename(fp))

    def play_selected_track(self, item):
        idx = self.playlist_box.row(item)
        if 0 <= idx < len(self.playlist_files) and HAS_MULTIMEDIA:
            self.media_player.setSource(QUrl.fromLocalFile(self.playlist_files[idx]))
            self.media_player.play()

    def toggle_local_music(self):
        if not HAS_MULTIMEDIA:
            return
        if self.media_player.playbackState() == QMediaPlayer.PlaybackState.PlayingState:
            self.media_player.pause()
        elif self.playlist_files:
            if self.playlist_box.currentRow() < 0:
                self.playlist_box.setCurrentRow(0)
            self.play_selected_track(self.playlist_box.currentItem())
        else:
            self.media_player.play()

    def build_mods_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("Mods")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        sub = QLabel("Customize Roblox skyboxes and crosshairs with automatic backup & restore.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        # CARD 1: 8 CUSTOM SKY COLORS
        sky_card = self.make_card(
            layout,
            "Custom Sky Colors (8 Presets)",
            "Replaces Roblox skybox textures for clean PvP visibility. Restart Roblox after applying."
        )

        self.sky_presets = [
            ("Storm Gray", (110, 114, 122), (75, 79, 86)),
            ("Midnight Void", (12, 12, 18), (4, 4, 8)),
            ("Cyber Purple", (88, 38, 148), (36, 14, 68)),
            ("Crimson Blood", (135, 22, 34), (58, 8, 14)),
            ("Arctic Blue", (68, 142, 214), (28, 72, 128)),
            ("Sakura Pink", (218, 128, 172), (142, 68, 108)),
            ("Emerald Toxic", (24, 148, 88), (10, 68, 40)),
            ("Sunset Gold", (222, 134, 46), (128, 62, 18)),
        ]

        sky_grid = QGridLayout()
        sky_grid.setSpacing(10)

        for idx, (name, top_rgb, bot_rgb) in enumerate(self.sky_presets):
            btn = QPushButton(f"  {name}")
            btn.setStyleSheet(
                f"background: qlineargradient(x1:0, y1:0, x2:1, y2:0, "
                f"stop:0 rgb{top_rgb}, stop:1 rgb{bot_rgb}); "
                f"color: #ffffff; border: 1px solid rgba(255,255,255,0.22); "
                f"border-radius: 8px; padding: 10px 12px; font-weight: 800; text-align: left;"
            )
            btn.clicked.connect(
                lambda checked=False, n=name, t=top_rgb, b=bot_rgb: self.apply_sky_mod(n, t, b)
            )
            sky_grid.addWidget(btn, idx // 2, idx % 2)

        sky_card.addLayout(sky_grid)

        custom_sky_row = QHBoxLayout()
        custom_sky_row.setSpacing(10)

        self.top_sky_btn = QPushButton("Pick Top Sky Color")
        self.top_sky_btn.clicked.connect(lambda: self.pick_custom_sky_color("top"))

        self.bot_sky_btn = QPushButton("Pick Bottom Sky Color")
        self.bot_sky_btn.clicked.connect(lambda: self.pick_custom_sky_color("bot"))

        apply_custom_sky_btn = QPushButton("APPLY CUSTOM SKY")
        apply_custom_sky_btn.setObjectName("startButton")
        apply_custom_sky_btn.clicked.connect(self.apply_custom_sky_colors)

        custom_sky_row.addWidget(self.top_sky_btn)
        custom_sky_row.addWidget(self.bot_sky_btn)
        custom_sky_row.addWidget(apply_custom_sky_btn)
        sky_card.addLayout(custom_sky_row)
        self.refresh_custom_sky_buttons()

        restore_sky_btn = QPushButton("RESTORE DEFAULT ROBLOX SKY")
        restore_sky_btn.setObjectName("stopButton")
        restore_sky_btn.clicked.connect(self.restore_default_sky)
        sky_card.addWidget(restore_sky_btn)

        self.sky_status_label = QLabel("Sky Status: Ready")
        self.sky_status_label.setObjectName("accentText")
        self.sky_status_label.setWordWrap(True)
        sky_card.addWidget(self.sky_status_label)

        # CARD 2: CUSTOM CURSORS
        cur_card = self.make_card(
            layout,
            "Custom Crosshair Cursors (6 Presets)",
            "Replaces Roblox KeyboardMouse cursors with crisp PvP crosshairs."
        )

        self.cursor_presets = [
            ("Clean White Cross", "cross", QColor(255, 255, 255)),
            ("Neon Purple Cross", "cross", QColor(180, 92, 255)),
            ("Cyan Precision Dot", "dot", QColor(34, 211, 238)),
            ("Crimson Cross", "cross", QColor(239, 68, 68)),
            ("Lime Mini-Cross", "mini", QColor(74, 222, 128)),
            ("Gold Target Ring", "ring", QColor(250, 204, 21)),
        ]

        cur_grid = QGridLayout()
        cur_grid.setSpacing(10)

        for idx, (name, style, color) in enumerate(self.cursor_presets):
            btn = QPushButton(name)
            btn.setObjectName("actionButton")
            btn.clicked.connect(
                lambda checked=False, n=name, s=style, c=color: self.apply_cursor_mod(n, s, c)
            )
            cur_grid.addWidget(btn, idx // 2, idx % 2)

        cur_card.addLayout(cur_grid)

        upload_cur_btn = QPushButton("UPLOAD CUSTOM .PNG CURSOR FROM PC")
        upload_cur_btn.setObjectName("startButton")
        upload_cur_btn.clicked.connect(self.upload_custom_png_cursor)
        cur_card.addWidget(upload_cur_btn)

        restore_cur_btn = QPushButton("RESTORE DEFAULT ROBLOX CURSOR")
        restore_cur_btn.setObjectName("stopButton")
        restore_cur_btn.clicked.connect(self.restore_default_cursor)
        cur_card.addWidget(restore_cur_btn)

        self.cursor_status_label = QLabel("Cursor Status: Ready")
        self.cursor_status_label.setObjectName("accentText")
        self.cursor_status_label.setWordWrap(True)
        cur_card.addWidget(self.cursor_status_label)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def refresh_custom_sky_buttons(self):
        if hasattr(self, "top_sky_btn"):
            self.top_sky_btn.setStyleSheet(
                f"background: {self.custom_sky_top.name()}; color: #ffffff; "
                f"border: 1px solid rgba(255,255,255,0.3); border-radius: 8px; padding: 10px; font-weight: 800;"
            )
            self.bot_sky_btn.setStyleSheet(
                f"background: {self.custom_sky_bot.name()}; color: #ffffff; "
                f"border: 1px solid rgba(255,255,255,0.3); border-radius: 8px; padding: 10px; font-weight: 800;"
            )

    def pick_custom_sky_color(self, which):
        initial = self.custom_sky_top if which == "top" else self.custom_sky_bot
        chosen = QColorDialog.getColor(initial, self, "Choose Sky Color")
        if chosen.isValid():
            if which == "top":
                self.custom_sky_top = chosen
                self.settings.setValue("custom_sky_top", chosen.name())
            else:
                self.custom_sky_bot = chosen
                self.settings.setValue("custom_sky_bot", chosen.name())
            self.refresh_custom_sky_buttons()

    def apply_custom_sky_colors(self):
        top_rgb = (self.custom_sky_top.red(), self.custom_sky_top.green(), self.custom_sky_top.blue())
        bot_rgb = (self.custom_sky_bot.red(), self.custom_sky_bot.green(), self.custom_sky_bot.blue())
        self.apply_sky_mod(f"Custom ({self.custom_sky_top.name()} -> {self.custom_sky_bot.name()})", top_rgb, bot_rgb)

    def upload_custom_png_cursor(self):
        file_path, _ = QFileDialog.getOpenFileName(
            self, "Select Custom Cursor PNG", "", "PNG Images (*.png);;All Images (*.png *.jpg *.jpeg *.webp)"
        )
        if not file_path:
            return

        src_img = QImage(file_path)
        if src_img.isNull():
            self.cursor_status_label.setText("Error: Could not load that image file.")
            return

        content_dirs = self.get_roblox_content_dirs()
        if not content_dirs:
            self.cursor_status_label.setText("Error: Could not find Roblox content folder.")
            return

        scaled = src_img.scaled(
            64, 64,
            Qt.AspectRatioMode.KeepAspectRatio,
            Qt.TransformationMode.SmoothTransformation
        )
        canvas = QImage(64, 64, QImage.Format.Format_RGBA8888)
        canvas.fill(Qt.GlobalColor.transparent)
        painter = QPainter(canvas)
        x = (64 - scaled.width()) // 2
        y = (64 - scaled.height()) // 2
        painter.drawImage(x, y, scaled)
        painter.end()

        applied = 0
        for cdir in content_dirs:
            cur_dir = os.path.join(cdir, "textures", "Cursors", "KeyboardMouse")
            os.makedirs(cur_dir, exist_ok=True)
            backup_dir = os.path.join(cur_dir, "_slaughter_backup")
            os.makedirs(backup_dir, exist_ok=True)

            for target in ["ArrowCursor.png", "ArrowFarCursor.png"]:
                tpath = os.path.join(cur_dir, target)
                bpath = os.path.join(backup_dir, target)
                if os.path.isfile(tpath) and not os.path.exists(bpath):
                    shutil.copy2(tpath, bpath)
                canvas.save(tpath, "PNG")
            applied += 1

        self.cursor_status_label.setText(
            f"Installed custom cursor '{os.path.basename(file_path)}' to {applied} Roblox folder(s)!"
        )

    def get_roblox_content_dirs(self):
        local_app = os.environ.get("LOCALAPPDATA", "")
        found = []
        for pattern in [
            os.path.join(local_app, "Roblox", "Versions", "version-*", "content"),
            os.path.join(local_app, "Bloxstrap", "Modifications", "content"),
            os.path.join(local_app, "Fishstrap", "Modifications", "content"),
        ]:
            for match in glob.glob(pattern):
                if os.path.isdir(match):
                    found.append(match)
        return found

    def make_sky_face_image(self, face, top_rgb, bot_rgb):
        img = QImage(256, 256, QImage.Format.Format_RGBA8888)
        if face == "up":
            img.fill(QColor(*top_rgb))
        elif face == "dn":
            img.fill(QColor(*bot_rgb))
        else:
            for y in range(256):
                ratio = y / 255.0
                r = int(top_rgb[0] * (1 - ratio) + bot_rgb[0] * ratio)
                g = int(top_rgb[1] * (1 - ratio) + bot_rgb[1] * ratio)
                b = int(top_rgb[2] * (1 - ratio) + bot_rgb[2] * ratio)
                for x in range(256):
                    img.setPixelColor(x, y, QColor(r, g, b))
        return img

    def apply_sky_mod(self, name, top_rgb, bot_rgb):
        content_dirs = self.get_roblox_content_dirs()
        if not content_dirs:
            self.sky_status_label.setText("Error: Could not find Roblox content folder.")
            return

        faces = ["bk", "dn", "ft", "lf", "rt", "up"]
        applied = 0

        for cdir in content_dirs:
            sky_dir = os.path.join(cdir, "sky")
            os.makedirs(sky_dir, exist_ok=True)
            backup_dir = os.path.join(sky_dir, "_slaughter_backup")
            os.makedirs(backup_dir, exist_ok=True)

            # Backup existing sky files once
            for fname in os.listdir(sky_dir):
                fpath = os.path.join(sky_dir, fname)
                bpath = os.path.join(backup_dir, fname)
                if os.path.isfile(fpath) and not os.path.exists(bpath):
                    shutil.copy2(fpath, bpath)

            # Write new sky textures for all common Roblox sky naming conventions
            prefixes = ["sky512_", "null_plainsky512_"]
            for existing in os.listdir(sky_dir):
                for face in faces:
                    if existing.lower().endswith(f"_{face}.tex") or existing.lower().endswith(f"_{face}.png"):
                        prefixes.append(existing[:-(len(face) + 4)])

            for prefix in set(prefixes):
                for face in faces:
                    img = self.make_sky_face_image(face, top_rgb, bot_rgb)
                    for ext in [".tex", ".png"]:
                        out_path = os.path.join(sky_dir, f"{prefix}{face}{ext}")
                        img.save(out_path, "PNG")
            applied += 1

        self.sky_status_label.setText(
            f"Applied '{name}' sky to {applied} Roblox folder(s)! Restart Roblox to see it."
        )

    def restore_default_sky(self):
        content_dirs = self.get_roblox_content_dirs()
        restored = 0
        for cdir in content_dirs:
            sky_dir = os.path.join(cdir, "sky")
            backup_dir = os.path.join(sky_dir, "_slaughter_backup")
            if os.path.isdir(backup_dir):
                for fname in os.listdir(sky_dir):
                    fpath = os.path.join(sky_dir, fname)
                    if os.path.isfile(fpath):
                        os.remove(fpath)
                for fname in os.listdir(backup_dir):
                    shutil.copy2(os.path.join(backup_dir, fname), os.path.join(sky_dir, fname))
                restored += 1
        self.sky_status_label.setText(f"Restored default Roblox sky in {restored} folder(s).")

    def make_cursor_image(self, style, color):
        img = QImage(64, 64, QImage.Format.Format_RGBA8888)
        img.fill(Qt.GlobalColor.transparent)
        painter = QPainter(img)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)

        # Subtle dark outline for contrast on bright backgrounds
        outline_pen = QPen(QColor(0, 0, 0, 210), 4)
        main_pen = QPen(color, 2)

        cx, cy = 32, 32
        if style == "cross":
            for pen in (outline_pen, main_pen):
                painter.setPen(pen)
                painter.drawLine(cx - 11, cy, cx - 3, cy)
                painter.drawLine(cx + 3, cy, cx + 11, cy)
                painter.drawLine(cx, cy - 11, cx, cy - 3)
                painter.drawLine(cx, cy + 3, cx, cy + 11)
        elif style == "mini":
            for pen in (outline_pen, main_pen):
                painter.setPen(pen)
                painter.drawLine(cx - 7, cy, cx - 2, cy)
                painter.drawLine(cx + 2, cy, cx + 7, cy)
                painter.drawLine(cx, cy - 7, cx, cy - 2)
                painter.drawLine(cx, cy + 2, cx, cy + 7)
        elif style == "dot":
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QColor(0, 0, 0, 210))
            painter.drawEllipse(cx - 4, cy - 4, 8, 8)
            painter.setBrush(color)
            painter.drawEllipse(cx - 3, cy - 3, 6, 6)
        elif style == "ring":
            for pen in (outline_pen, main_pen):
                painter.setPen(pen)
                painter.drawEllipse(cx - 8, cy - 8, 16, 16)

        painter.end()
        return img

    def apply_cursor_mod(self, name, style, color):
        content_dirs = self.get_roblox_content_dirs()
        if not content_dirs:
            self.cursor_status_label.setText("Error: Could not find Roblox content folder.")
            return

        applied = 0
        for cdir in content_dirs:
            cur_dir = os.path.join(cdir, "textures", "Cursors", "KeyboardMouse")
            os.makedirs(cur_dir, exist_ok=True)
            backup_dir = os.path.join(cur_dir, "_slaughter_backup")
            os.makedirs(backup_dir, exist_ok=True)

            for target in ["ArrowCursor.png", "ArrowFarCursor.png"]:
                tpath = os.path.join(cur_dir, target)
                bpath = os.path.join(backup_dir, target)
                if os.path.isfile(tpath) and not os.path.exists(bpath):
                    shutil.copy2(tpath, bpath)
                img = self.make_cursor_image(style, color)
                img.save(tpath, "PNG")
            applied += 1

        self.cursor_status_label.setText(
            f"Applied '{name}' cursor to {applied} Roblox folder(s)! Restart Roblox to see it."
        )

    def restore_default_cursor(self):
        content_dirs = self.get_roblox_content_dirs()
        restored = 0
        for cdir in content_dirs:
            cur_dir = os.path.join(cdir, "textures", "Cursors", "KeyboardMouse")
            backup_dir = os.path.join(cur_dir, "_slaughter_backup")
            if os.path.isdir(backup_dir):
                for fname in os.listdir(backup_dir):
                    shutil.copy2(os.path.join(backup_dir, fname), os.path.join(cur_dir, fname))
                restored += 1
        self.cursor_status_label.setText(f"Restored default Roblox cursor in {restored} folder(s).")

    def get_ac_presets(self):
        raw = self.settings.value("ac_named_presets", "")
        if raw:
            try:
                data = json.loads(raw)
                if isinstance(data, dict) and data:
                    return data
            except Exception:
                pass
        return {
            "34 Hit-Reg (105 CPS)": {"cps": 105, "cdc": 14, "ghost": True, "opt": True},
            "Ranked PvP (22 CPS)": {"cps": 22, "cdc": 35, "ghost": True, "opt": True},
            "Bridging / Clutch (55 CPS)": {"cps": 55, "cdc": 28, "ghost": True, "opt": True}
        }

    def refresh_ac_preset_combo(self):
        if not hasattr(self, "ac_preset_combo"):
            return
        presets = self.get_ac_presets()
        self.ac_preset_combo.clear()
        for name, cfg in presets.items():
            self.ac_preset_combo.addItem(f"{name}  [{cfg['cps']} CPS â€¢ {cfg['cdc']}ms]", name)

    def save_named_ac_preset(self):
        name = self.ac_preset_name_input.text().strip()
        if not name:
            self.generated_label.setText("Enter a preset name first!")
            return
        presets = self.get_ac_presets()
        presets[name] = {
            "cps": self.cps_slider.value(),
            "cdc": self.cdc_slider.value(),
            "ghost": self.chk_anti_ghost.isChecked(),
            "opt": self.chk_hitreg_opt.isChecked()
        }
        self.settings.setValue("ac_named_presets", json.dumps(presets))
        self.ac_preset_name_input.clear()
        self.refresh_ac_preset_combo()
        self.generated_label.setText(f"Saved preset '{name}'!")

    def load_selected_ac_preset(self):
        name = self.ac_preset_combo.currentData()
        presets = self.get_ac_presets()
        if name in presets:
            cfg = presets[name]
            self.cps_slider.setValue(int(cfg.get("cps", 20)))
            self.cdc_slider.setValue(int(cfg.get("cdc", 35)))
            self.chk_anti_ghost.setChecked(bool(cfg.get("ghost", True)))
            self.chk_hitreg_opt.setChecked(bool(cfg.get("opt", True)))
            self.save_clicker_settings()
            self.generated_label.setText(f"Loaded preset '{name}' ({cfg['cps']} CPS, {cfg['cdc']}ms CDC)!")

    def delete_selected_ac_preset(self):
        name = self.ac_preset_combo.currentData()
        presets = self.get_ac_presets()
        if name in presets and len(presets) > 1:
            del presets[name]
            self.settings.setValue("ac_named_presets", json.dumps(presets))
            self.refresh_ac_preset_combo()
            self.generated_label.setText(f"Deleted preset '{name}'.")

    def get_roblox_version_dirs(self):
        dirs = []
        base = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Roblox", "Versions")
        if os.path.isdir(base):
            for entry in os.listdir(base):
                vdir = os.path.join(base, entry)
                if os.path.isfile(os.path.join(vdir, "RobloxPlayerBeta.exe")):
                    dirs.append(vdir)
        return dirs

    def read_current_fflags(self):
        for vdir in self.get_roblox_version_dirs():
            f = os.path.join(vdir, "ClientSettings", "ClientAppSettings.json")
            if os.path.isfile(f):
                try:
                    with open(f, "r", encoding="utf-8") as fp:
                        return json.load(fp)
                except Exception:
                    pass
        return {}

    def write_fflags_to_roblox(self, new_flags, replace_all=False):
        vdirs = self.get_roblox_version_dirs()
        if not vdirs:
            return 0
        current = {} if replace_all else self.read_current_fflags()
        current.update(new_flags)
        count = 0
        for vdir in vdirs:
            cs_dir = os.path.join(vdir, "ClientSettings")
            os.makedirs(cs_dir, exist_ok=True)
            with open(os.path.join(cs_dir, "ClientAppSettings.json"), "w", encoding="utf-8") as fp:
                json.dump(current, fp, indent=4)
            count += 1
        return count

    def build_fflag_injector_page(self):
        scroll, layout = self.make_scroll_page()
        heading = QLabel("FFlag Injector")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)
        sub = QLabel("Inject custom FastFlags or paste raw JSON directly into Roblox ClientAppSettings.json.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        single_card = self.make_card(layout, "Add Single FastFlag", "Enter a FastFlag name and value (True, False, or number).")
        row = QHBoxLayout()
        row.setSpacing(10)
        self.ff_name_input = QLineEdit()
        self.ff_name_input.setPlaceholderText("Flag Name (e.g. DFIntTaskSchedulerTargetFps)")
        self.ff_val_input = QLineEdit()
        self.ff_val_input.setPlaceholderText("Value (e.g. 240 or True)")
        add_ff_btn = QPushButton("INJECT FLAG")
        add_ff_btn.setObjectName("startButton")
        add_ff_btn.clicked.connect(self.inject_single_fflag)
        row.addWidget(self.ff_name_input, 2)
        row.addWidget(self.ff_val_input, 1)
        row.addWidget(add_ff_btn)
        single_card.addLayout(row)

        json_card = self.make_card(layout, "Bulk JSON FastFlag Editor", "Edit or paste your ClientAppSettings.json flags.")
        self.ff_json_editor = QTextEdit()
        self.ff_json_editor.setMinimumHeight(170)
        existing = self.read_current_fflags()
        if existing:
            self.ff_json_editor.setPlainText(json.dumps(existing, indent=4))
        json_card.addWidget(self.ff_json_editor)

        btn_row = QHBoxLayout()
        btn_row.setSpacing(10)
        inject_json_btn = QPushButton("APPLY JSON FFLAGS")
        inject_json_btn.setObjectName("startButton")
        inject_json_btn.clicked.connect(self.inject_json_fflags)
        reload_json_btn = QPushButton("LOAD ACTIVE FLAGS")
        reload_json_btn.setObjectName("actionButton")
        reload_json_btn.clicked.connect(self.reload_fflag_editor)
        clear_ff_btn = QPushButton("CLEAR ALL FFLAGS")
        clear_ff_btn.setObjectName("actionButton")
        clear_ff_btn.clicked.connect(self.clear_all_fflags)
        launch_rbx_btn = QPushButton("LAUNCH ROBLOX")
        launch_rbx_btn.setObjectName("startButton")
        launch_rbx_btn.clicked.connect(self.launch_roblox_client)
        btn_row.addWidget(inject_json_btn)
        btn_row.addWidget(reload_json_btn)
        btn_row.addWidget(clear_ff_btn)
        btn_row.addWidget(launch_rbx_btn)
        json_card.addLayout(btn_row)

        self.ff_status_label = QLabel("")
        self.ff_status_label.setObjectName("accentText")
        layout.addWidget(self.ff_status_label)
        layout.addStretch()
        self.pages.addWidget(scroll)

    def inject_single_fflag(self):
        name = self.ff_name_input.text().strip()
        raw_val = self.ff_val_input.text().strip()
        if not name or not raw_val:
            self.ff_status_label.setText("Enter both a FastFlag name and value.")
            return
        if raw_val.lower() == "true":
            val = True
        elif raw_val.lower() == "false":
            val = False
        else:
            try:
                val = int(raw_val)
            except ValueError:
                try:
                    val = float(raw_val)
                except ValueError:
                    val = raw_val
        n = self.write_fflags_to_roblox({name: val})
        self.reload_fflag_editor()
        self.ff_status_label.setText(f"Injected {name} = {val} into {n} Roblox folder(s)!")

    def inject_json_fflags(self):
        try:
            parsed = json.loads(self.ff_json_editor.toPlainText())
            if not isinstance(parsed, dict):
                raise ValueError("Root must be a JSON object")
        except Exception as e:
            self.ff_status_label.setText(f"Invalid JSON: {e}")
            return
        n = self.write_fflags_to_roblox(parsed, replace_all=True)
        self.ff_status_label.setText(f"Applied {len(parsed)} FastFlags to {n} Roblox folder(s)!")

    def reload_fflag_editor(self):
        if hasattr(self, "ff_json_editor"):
            self.ff_json_editor.setPlainText(json.dumps(self.read_current_fflags(), indent=4))

    def clear_all_fflags(self):
        n = self.write_fflags_to_roblox({}, replace_all=True)
        self.reload_fflag_editor()
        self.ff_status_label.setText(f"Cleared all custom FastFlags in {n} Roblox folder(s).")

    def launch_roblox_client(self):
        try:
            os.startfile("roblox-player:")
            if hasattr(self, "ff_status_label"):
                self.ff_status_label.setText("Launching Roblox...")
            return
        except Exception:
            pass
        versions_dir = os.path.join(os.environ.get("LOCALAPPDATA", ""), "Roblox", "Versions")
        launchers = glob.glob(os.path.join(versions_dir, "*", "RobloxPlayerLauncher.exe"))
        if launchers:
            latest = max(launchers, key=os.path.getmtime)
            subprocess.Popen([latest], close_fds=True)
            if hasattr(self, "ff_status_label"):
                self.ff_status_label.setText("Launching RobloxPlayerLauncher.exe...")
        elif hasattr(self, "ff_status_label"):
            self.ff_status_label.setText("Could not find Roblox installation.")

    def build_fflag_presets_page(self):
        scroll, layout = self.make_scroll_page()
        heading = QLabel("Custom FFlag Presets")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)
        sub = QLabel("Create, save, and apply your own custom FastFlag preset packs.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        create_card = self.make_card(layout, "Create Custom Preset", "Enter a preset name and paste valid JSON FastFlags below.")

        self.custom_ff_name = QLineEdit()
        self.custom_ff_name.setPlaceholderText("Preset Name (e.g., My Comp Flags)")
        create_card.addWidget(self.custom_ff_name)

        self.custom_ff_json = QTextEdit()
        self.custom_ff_json.setPlaceholderText('{\n    "DFIntTaskSchedulerTargetFps": 240\n}')
        self.custom_ff_json.setMinimumHeight(130)
        create_card.addWidget(self.custom_ff_json)

        create_btns = QHBoxLayout()
        create_btns.setSpacing(10)

        grab_btn = QPushButton("GRAB FROM FFLAG INJECTOR")
        grab_btn.setObjectName("actionButton")
        grab_btn.clicked.connect(self.grab_fflags_for_preset)

        save_preset_btn = QPushButton("SAVE CUSTOM PRESET")
        save_preset_btn.setObjectName("startButton")
        save_preset_btn.clicked.connect(self.save_custom_fflag_preset)

        create_btns.addWidget(grab_btn)
        create_btns.addWidget(save_preset_btn)
        create_card.addLayout(create_btns)

        saved_card = self.make_card(layout, "Your Saved FFlag Presets", "Select a preset below to apply, edit, or delete it.")

        self.custom_ff_list = QListWidget()
        self.custom_ff_list.setMinimumHeight(130)
        saved_card.addWidget(self.custom_ff_list)

        saved_btns = QHBoxLayout()
        saved_btns.setSpacing(10)

        apply_btn = QPushButton("APPLY SELECTED PRESET")
        apply_btn.setObjectName("startButton")
        apply_btn.clicked.connect(self.apply_selected_custom_fflag_preset)

        load_edit_btn = QPushButton("EDIT IN BOX ABOVE")
        load_edit_btn.setObjectName("actionButton")
        load_edit_btn.clicked.connect(self.edit_selected_custom_fflag_preset)

        del_btn = QPushButton("DELETE PRESET")
        del_btn.setObjectName("actionButton")
        del_btn.clicked.connect(self.delete_selected_custom_fflag_preset)

        saved_btns.addWidget(apply_btn)
        saved_btns.addWidget(load_edit_btn)
        saved_btns.addWidget(del_btn)
        saved_card.addLayout(saved_btns)

        self.ff_preset_status = QLabel("")
        self.ff_preset_status.setObjectName("accentText")
        layout.addWidget(self.ff_preset_status)
        layout.addStretch()
        self.pages.addWidget(scroll)

        self.refresh_custom_fflag_presets_list()

    def _get_saved_custom_fflag_presets(self):
        raw = self.settings.value("custom_fflag_presets_json", "{}")
        try:
            data = json.loads(raw)
            return data if isinstance(data, dict) else {}
        except Exception:
            return {}

    def _set_saved_custom_fflag_presets(self, data):
        self.settings.setValue("custom_fflag_presets_json", json.dumps(data))

    def refresh_custom_fflag_presets_list(self):
        if not hasattr(self, "custom_ff_list"):
            return
        self.custom_ff_list.clear()
        presets = self._get_saved_custom_fflag_presets()
        for name, flags in presets.items():
            count = len(flags) if isinstance(flags, dict) else 0
            self.custom_ff_list.addItem(f"{name}  ({count} flags)")

    def grab_fflags_for_preset(self):
        if hasattr(self, "ff_json_editor"):
            self.custom_ff_json.setPlainText(self.ff_json_editor.toPlainText())
            self.ff_preset_status.setText("Loaded flags from FFlag Injector editor!")

    def save_custom_fflag_preset(self):
        name = self.custom_ff_name.text().strip()
        if not name:
            self.ff_preset_status.setText("Enter a preset name first.")
            return
        try:
            parsed = json.loads(self.custom_ff_json.toPlainText())
            if not isinstance(parsed, dict) or not parsed:
                raise ValueError("Must be a non-empty JSON object")
        except Exception as e:
            self.ff_preset_status.setText(f"Invalid JSON: {e}")
            return

        presets = self._get_saved_custom_fflag_presets()
        presets[name] = parsed
        self._set_saved_custom_fflag_presets(presets)
        self.refresh_custom_fflag_presets_list()
        self.ff_preset_status.setText(f"Saved custom preset '{name}' ({len(parsed)} flags)!")

    def _selected_custom_fflag_name(self):
        if not hasattr(self, "custom_ff_list") or not self.custom_ff_list.currentItem():
            return None
        text = self.custom_ff_list.currentItem().text()
        return text.split("  (")[0]

    def apply_selected_custom_fflag_preset(self):
        name = self._selected_custom_fflag_name()
        if not name:
            self.ff_preset_status.setText("Select a saved preset from the list first.")
            return
        presets = self._get_saved_custom_fflag_presets()
        flags = presets.get(name)
        if not isinstance(flags, dict):
            return
        n = self.write_fflags_to_roblox(flags, replace_all=True)
        self.reload_fflag_editor()
        self.ff_preset_status.setText(f"Applied '{name}' ({len(flags)} flags) to {n} Roblox folder(s)!")

    def edit_selected_custom_fflag_preset(self):
        name = self._selected_custom_fflag_name()
        if not name:
            self.ff_preset_status.setText("Select a saved preset to edit.")
            return
        presets = self._get_saved_custom_fflag_presets()
        flags = presets.get(name, {})
        self.custom_ff_name.setText(name)
        self.custom_ff_json.setPlainText(json.dumps(flags, indent=4))
        self.ff_preset_status.setText(f"Loaded '{name}' into editor above.")

    def delete_selected_custom_fflag_preset(self):
        name = self._selected_custom_fflag_name()
        if not name:
            self.ff_preset_status.setText("Select a saved preset to delete.")
            return
        presets = self._get_saved_custom_fflag_presets()
        if name in presets:
            del presets[name]
            self._set_saved_custom_fflag_presets(presets)
            self.refresh_custom_fflag_presets_list()
            self.ff_preset_status.setText(f"Deleted preset '{name}'.")

    def build_hud_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("HUD")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        # Card 1: In-Game Performance HUD (FPS, Ping, CPS, Status, Clock)
        h_card = self.make_card(
            layout,
            "In-Game Performance HUD",
            "Draggable always-on-top overlay displaying live FPS, Ping, CPS, and status over Roblox."
        )

        self.hud_enable_chk = QCheckBox("Enable Performance HUD Overlay")
        self.hud_enable_chk.setChecked(self.hud_enabled)
        self.hud_enable_chk.stateChanged.connect(self._on_hud_settings_changed)
        h_card.addWidget(self.hud_enable_chk)

        mod_row1 = QHBoxLayout(); mod_row1.setSpacing(18)
        self.hud_fps_chk = QCheckBox("Show Live FPS")
        self.hud_fps_chk.setChecked(self.hud_show_fps)
        self.hud_fps_chk.stateChanged.connect(self._on_hud_settings_changed)

        self.hud_ping_chk = QCheckBox("Show Live Ping (ms)")
        self.hud_ping_chk.setChecked(self.hud_show_ping)
        self.hud_ping_chk.stateChanged.connect(self._on_hud_settings_changed)

        self.hud_cps_chk = QCheckBox("Show Live CPS")
        self.hud_cps_chk.setChecked(self.hud_show_cps)
        self.hud_cps_chk.stateChanged.connect(self._on_hud_settings_changed)

        self.hud_clock_chk = QCheckBox("Show Status & Clock")
        self.hud_clock_chk.setChecked(self.hud_show_clock)
        self.hud_clock_chk.stateChanged.connect(self._on_hud_settings_changed)

        mod_row1.addWidget(self.hud_fps_chk)
        mod_row1.addWidget(self.hud_ping_chk)
        mod_row1.addWidget(self.hud_cps_chk)
        mod_row1.addWidget(self.hud_clock_chk)
        mod_row1.addStretch()
        h_card.addLayout(mod_row1)

        lay_row = QHBoxLayout(); lay_row.setSpacing(12)
        lay_row.addWidget(QLabel("HUD Layout:"))
        self.hud_layout_combo = QComboBox()
        self.hud_layout_combo.addItems(["Horizontal Bar", "Vertical Stack"])
        self.hud_layout_combo.setCurrentText("Vertical Stack" if self.hud_vertical else "Horizontal Bar")
        self.hud_layout_combo.currentTextChanged.connect(self._on_hud_settings_changed)
        lay_row.addWidget(self.hud_layout_combo)

        reset_hud_btn = QPushButton("Reset HUD Position")
        reset_hud_btn.setObjectName("actionButton")
        reset_hud_btn.clicked.connect(self._reset_hud_position)
        lay_row.addWidget(reset_hud_btn)
        lay_row.addStretch()
        h_card.addLayout(lay_row)

        hop_row = QHBoxLayout(); hop_row.setSpacing(12)
        hop_row.addWidget(QLabel("HUD Opacity (%):"))
        self.hud_op_slider = QSlider(Qt.Orientation.Horizontal)
        self.hud_op_slider.setRange(35, 100)
        self.hud_op_slider.setValue(self.hud_opacity)
        self.hud_op_spin = QSpinBox()
        self.hud_op_spin.setRange(35, 100)
        self.hud_op_spin.setValue(self.hud_opacity)
        self.hud_op_slider.valueChanged.connect(self.hud_op_spin.setValue)
        self.hud_op_spin.valueChanged.connect(self.hud_op_slider.setValue)
        self.hud_op_slider.valueChanged.connect(self._on_hud_settings_changed)
        hop_row.addWidget(self.hud_op_slider, 1)
        hop_row.addWidget(self.hud_op_spin)
        h_card.addLayout(hop_row)

        # Card 2: Keystrokes Overlay Controls
        k_card = self.make_card(
            layout,
            "On-Screen Keystrokes Overlay",
            "Displays live W A S D, LMB/RMB, and SPACE key presses on top of Roblox."
        )

        self.ks_enable_chk = QCheckBox("Enable Keystrokes Overlay")
        self.ks_enable_chk.setChecked(self.ks_enabled)
        self.ks_enable_chk.stateChanged.connect(self.toggle_keystrokes_overlay)
        k_card.addWidget(self.ks_enable_chk)

        self.ks_extra_chk = QCheckBox("Show LMB / RMB & SPACE Bar (uncheck for W A S D only)")
        self.ks_extra_chk.setChecked(self.ks_extra_rows)
        self.ks_extra_chk.stateChanged.connect(self.toggle_keystrokes_extra)
        k_card.addWidget(self.ks_extra_chk)

        ks_op_row = QHBoxLayout(); ks_op_row.setSpacing(12)
        ks_op_row.addWidget(QLabel("Keystrokes Opacity (%):"))
        self.ks_op_slider = QSlider(Qt.Orientation.Horizontal)
        self.ks_op_slider.setRange(30, 100)
        self.ks_op_slider.setValue(self.ks_opacity)
        self.ks_op_spin = QSpinBox()
        self.ks_op_spin.setRange(30, 100)
        self.ks_op_spin.setValue(self.ks_opacity)
        self.ks_op_slider.valueChanged.connect(self.ks_op_spin.setValue)
        self.ks_op_spin.valueChanged.connect(self.ks_op_slider.setValue)
        self.ks_op_slider.valueChanged.connect(self.on_ks_opacity_changed)
        ks_op_row.addWidget(self.ks_op_slider, 1)
        ks_op_row.addWidget(self.ks_op_spin)
        k_card.addLayout(ks_op_row)

        reset_ks_btn = QPushButton("Reset Keystrokes Position")
        reset_ks_btn.setObjectName("actionButton")
        reset_ks_btn.clicked.connect(lambda: (self.keystrokes_overlay.move(30, 120), self.settings.setValue("ks_x", 30), self.settings.setValue("ks_y", 120)))
        k_card.addWidget(reset_ks_btn)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def _on_hud_settings_changed(self, *_):
        if not hasattr(self, "perf_hud"):
            return
        self.hud_enabled = self.hud_enable_chk.isChecked()
        self.hud_show_fps = self.hud_fps_chk.isChecked()
        self.hud_show_ping = self.hud_ping_chk.isChecked()
        self.hud_show_cps = self.hud_cps_chk.isChecked()
        self.hud_show_clock = self.hud_clock_chk.isChecked()
        self.hud_vertical = (self.hud_layout_combo.currentText() == "Vertical Stack")
        self.hud_opacity = self.hud_op_slider.value()

        self.settings.setValue("hud_enabled", "true" if self.hud_enabled else "false")
        self.settings.setValue("hud_show_fps", "true" if self.hud_show_fps else "false")
        self.settings.setValue("hud_show_ping", "true" if self.hud_show_ping else "false")
        self.settings.setValue("hud_show_cps", "true" if self.hud_show_cps else "false")
        self.settings.setValue("hud_show_clock", "true" if self.hud_show_clock else "false")
        self.settings.setValue("hud_vertical", "true" if self.hud_vertical else "false")
        self.settings.setValue("hud_opacity", self.hud_opacity)

        self.perf_hud.set_vertical(self.hud_vertical)
        self.perf_hud.apply_hud_style()
        if self.hud_enabled:
            self.perf_hud.show()
            self.perf_hud._refresh_stats()
        else:
            self.perf_hud.hide()

    def _reset_hud_position(self):
        if hasattr(self, "perf_hud"):
            self.perf_hud.move(24, 24)
            self.settings.setValue("hud_x", 24)
            self.settings.setValue("hud_y", 24)


    def build_settings_page(self):
        scroll, layout = self.make_scroll_page()
        heading = QLabel("Settings")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)
        sub = QLabel("Windows FPS & stutter optimizations plus Silent Auto-Update.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        win_card = self.make_card(layout, "Windows FPS & Stutter Boost", "Eliminate background Windows stutters, CPU downclocking, and timer drift.")
        self.hp_chk = QCheckBox("Run Slaughter at High Windows Process Priority (prevents CPS/timer lag)")
        self.hp_chk.setChecked(self.high_priority_enabled)
        self.hp_chk.stateChanged.connect(self.toggle_high_priority)
        win_card.addWidget(self.hp_chk)

        win_btn_grid = QGridLayout()
        win_btn_grid.setSpacing(10)
        pwr_btn = QPushButton("HIGH-PERFORMANCE POWER PLAN")
        pwr_btn.setObjectName("startButton")
        pwr_btn.clicked.connect(self.enable_high_perf_power)
        dvr_btn = QPushButton("DISABLE GAME BAR & DVR STUTTER")
        dvr_btn.setObjectName("actionButton")
        dvr_btn.clicked.connect(self.disable_windows_dvr)
        temp_btn = QPushButton("CLEAR TEMP & SHADER CACHE")
        temp_btn.setObjectName("actionButton")
        temp_btn.clicked.connect(self.clean_windows_temp)
        all_win_btn = QPushButton("APPLY ALL WINDOWS BOOSTS")
        all_win_btn.setObjectName("startButton")
        all_win_btn.clicked.connect(self.apply_all_windows_boosts)
        win_btn_grid.addWidget(pwr_btn, 0, 0)
        win_btn_grid.addWidget(dvr_btn, 0, 1)
        win_btn_grid.addWidget(temp_btn, 1, 0)
        win_btn_grid.addWidget(all_win_btn, 1, 1)
        win_card.addLayout(win_btn_grid)

        self.win_opt_status = QLabel("")
        self.win_opt_status.setObjectName("accentText")
        win_card.addWidget(self.win_opt_status)

        upd_card = self.make_card(layout, "Auto Update", "Automatically keeps Slaughter updated to the latest version.")
        self.auto_upd_chk = QCheckBox("Auto-Update automatically when Slaughter opens")
        self.auto_upd_chk.setChecked(self.auto_update_enabled)
        self.auto_upd_chk.stateChanged.connect(self.save_auto_update_settings)
        upd_card.addWidget(self.auto_upd_chk)

        check_upd_btn = QPushButton("CHECK FOR UPDATES")
        check_upd_btn.setObjectName("startButton")
        check_upd_btn.clicked.connect(self.on_manual_update_check)
        upd_card.addWidget(check_upd_btn)

        self.upd_status_label = QLabel(f"Current Version: v{self.app_version}")
        self.upd_status_label.setObjectName("muted")
        upd_card.addWidget(self.upd_status_label)
        layout.addStretch()
        self.pages.addWidget(scroll)

    def apply_high_priority(self, silent=False):
        try:
            ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x00000080)
            if not silent and hasattr(self, "win_opt_status"):
                self.win_opt_status.setText("Process priority set to HIGH.")
        except Exception as e:
            if not silent and hasattr(self, "win_opt_status"):
                self.win_opt_status.setText(f"Priority error: {e}")

    def toggle_high_priority(self):
        self.high_priority_enabled = self.hp_chk.isChecked()
        self.settings.setValue("high_priority_enabled", "true" if self.high_priority_enabled else "false")
        if self.high_priority_enabled:
            self.apply_high_priority()
        else:
            ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x00000020)
            self.win_opt_status.setText("Process priority set to Normal.")

    def enable_high_perf_power(self):
        try:
            subprocess.run(["powercfg", "/setactive", "8c5e7fda-e8bf-4a96-9a85-a6e23a8c635c"], creationflags=0x08000000)
            self.win_opt_status.setText("Enabled Windows High-Performance Power Plan!")
        except Exception as e:
            self.win_opt_status.setText(f"Power plan error: {e}")

    def disable_windows_dvr(self):
        try:
            subprocess.run(["reg", "add", r"HKCU\System\GameConfigStore", "/v", "GameDVR_Enabled", "/t", "REG_DWORD", "/d", "0", "/f"], creationflags=0x08000000)
            subprocess.run(["reg", "add", r"HKCU\Software\Microsoft\Windows\CurrentVersion\GameDVR", "/v", "AppCaptureEnabled", "/t", "REG_DWORD", "/d", "0", "/f"], creationflags=0x08000000)
            self.win_opt_status.setText("Disabled Xbox Game Bar & Background DVR capture!")
        except Exception as e:
            self.win_opt_status.setText(f"DVR tweak error: {e}")

    def clean_windows_temp(self):
        removed = 0
        for folder in [os.environ.get("TEMP", ""), os.path.join(os.environ.get("LOCALAPPDATA", ""), "Temp")]:
            if folder and os.path.isdir(folder):
                for item in os.listdir(folder):
                    p = os.path.join(folder, item)
                    try:
                        if os.path.isfile(p) or os.path.islink(p):
                            os.unlink(p)
                            removed += 1
                        elif os.path.isdir(p):
                            shutil.rmtree(p, ignore_errors=True)
                            removed += 1
                    except Exception:
                        pass
        self.win_opt_status.setText(f"Cleaned {removed} temporary/cache items!")

    def disable_network_throttling(self):
        try:
            subprocess.run(["reg", "add", r"HKLM\SOFTWARE\Microsoft\Windows NT\CurrentVersion\Multimedia\SystemProfile", "/v", "NetworkThrottlingIndex", "/t", "REG_DWORD", "/d", "4294967295", "/f"], creationflags=0x08000000)
            subprocess.run(["reg", "add", r"HKLM\SOFTWARE\Microsoft\Windows NT\CurrentVersion\Multimedia\SystemProfile", "/v", "SystemResponsiveness", "/t", "REG_DWORD", "/d", "0", "/f"], creationflags=0x08000000)
            subprocess.run(["netsh", "int", "tcp", "set", "global", "autotuninglevel=normal"], creationflags=0x08000000)
            self.win_opt_status.setText("Disabled Windows Network Throttling & Packet Batching!")
        except Exception as e:
            self.win_opt_status.setText(f"Network tweak error: {e}")

    def apply_all_windows_boosts(self):
        self.apply_high_priority(silent=True)
        self.enable_high_perf_power()
        self.disable_windows_dvr()
        self.disable_network_throttling()
        self.clean_windows_temp()
        self.win_opt_status.setText("All Windows FPS, Input & Zero-Throttle Network boosts applied!")

    def save_auto_update_settings(self):
        self.auto_update_enabled = self.auto_upd_chk.isChecked()
        self.settings.setValue("auto_update_enabled", "true" if self.auto_update_enabled else "false")

    def on_manual_update_check(self):
        self.save_auto_update_settings()
        if not self.update_manifest_url:
            self.upd_status_label.setText("Paste your raw GitHub manifest URL first.")
            return
        self.upd_status_label.setText("Checking for updates...")
        threading.Thread(target=self.check_for_updates, args=(False,), daemon=True).start()

    def check_for_updates(self, silent=True):
        url = "https://" + "cdn.jsdelivr.net/gh/ashrafayaad2013-spec/slaughter-updates@main/version.json"
        core_url = "https://" + "cdn.jsdelivr.net/gh/ashrafayaad2013-spec/slaughter-updates@main/app_core.py"
        try:
            ctx = ssl._create_unverified_context()
            req = urllib.request.Request(f"{url}?t={int(time.time())}", headers={"User-Agent": "Slaughter-Updater"})
            with urllib.request.urlopen(req, timeout=6, context=ctx) as resp:
                manifest = json.loads(resp.read().decode("utf-8"))
            remote_ver = str(manifest.get("version", self.app_version)).strip()
            if remote_ver == self.app_version:
                if not silent and hasattr(self, "upd_status_label"):
                    self.upd_status_label.setText(f"Already up to date (v{self.app_version}).")
                return
            if not silent and hasattr(self, "upd_status_label"):
                self.upd_status_label.setText(f"Updating to v{remote_ver}...")
            req_code = urllib.request.Request(f"{core_url}?t={int(time.time())}", headers={"User-Agent": "Slaughter-Updater"})
            with urllib.request.urlopen(req_code, timeout=10, context=ctx) as resp_code:
                new_code = resp_code.read().decode("utf-8")
            compile(new_code, "app_core.py", "exec")
            base_dir = os.path.dirname(sys.executable) if getattr(sys, "frozen", False) else os.path.dirname(os.path.abspath(__file__))
            target_core = os.path.join(base_dir, "app_core.py")
            with open(target_core, "w", encoding="utf-8") as cf:
                cf.write(new_code)
            os.execv(sys.executable, [sys.executable] + sys.argv)
        except Exception as e:
            if not silent and hasattr(self, "upd_status_label"):
                self.upd_status_label.setText(f"Update check failed: {e}")

    def build_utilities_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("Tweaks")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        sub = QLabel("Optimize Roblox client performance and unlock higher FPS.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        fps_card = self.make_card(
            layout,
            "Roblox Client FPS Booster (FastFlags)",
            "Writes an optimized ClientAppSettings.json into your Roblox Versions folder."
        )

        fps_row = QHBoxLayout()
        fps_row.addWidget(QLabel("Target FPS Cap:"))
        self.fps_cap_combo = QComboBox()
        self.fps_cap_combo.addItems(["144", "240", "360", "999 (Uncapped)"])
        self.fps_cap_combo.setCurrentText(self.settings.value("fps_cap", "240"))
        fps_row.addWidget(self.fps_cap_combo)
        fps_row.addStretch()
        fps_card.addLayout(fps_row)

        self.chk_low_gfx = QCheckBox("Disable Post-Processing & Reduce Shadow/Lighting Overhead")
        self.chk_low_gfx.setChecked(self.settings.value("chk_low_gfx", "true") == "true")
        fps_card.addWidget(self.chk_low_gfx)

        self.chk_no_telemetry = QCheckBox("Disable Background Telemetry & Profiler Overhead")
        self.chk_no_telemetry.setChecked(self.settings.value("chk_no_telemetry", "true") == "true")
        fps_card.addWidget(self.chk_no_telemetry)

        self.chk_textures = QCheckBox("Low-Detail Texture Quality (Max FPS in BedWars)")
        self.chk_textures.setChecked(self.settings.value("chk_textures", "false") == "true")
        fps_card.addWidget(self.chk_textures)

        btn_row = QHBoxLayout()
        btn_row.setSpacing(12)

        apply_fps_btn = QPushButton("APPLY ROBLOX FPS BOOST")
        apply_fps_btn.setObjectName("startButton")
        apply_fps_btn.clicked.connect(self.apply_roblox_fps_boost)

        reset_fps_btn = QPushButton("RESTORE DEFAULT ROBLOX SETTINGS")
        reset_fps_btn.setObjectName("stopButton")
        reset_fps_btn.clicked.connect(self.reset_roblox_fps_boost)

        btn_row.addWidget(apply_fps_btn)
        btn_row.addWidget(reset_fps_btn)
        fps_card.addLayout(btn_row)

        self.fps_status_label = QLabel("Status: Ready")
        self.fps_status_label.setObjectName("accentText")
        self.fps_status_label.setWordWrap(True)
        fps_card.addWidget(self.fps_status_label)

        win_card = self.make_card(
            layout,
            "Windows Max-FPS & Speed Optimizer",
            "Eliminate CPU downclocking, background capture lag, network throttling, and desktop stutter."
        )

        self.tw_power_chk = QCheckBox("Unlock & Activate Ultimate / High Performance Power Plan (Max CPU Clocks)")
        self.tw_power_chk.setChecked(True)
        win_card.addWidget(self.tw_power_chk)

        self.tw_gamemode_chk = QCheckBox("Enable Windows Game Mode & Hardware GPU Scheduling + Disable Game DVR")
        self.tw_gamemode_chk.setChecked(True)
        win_card.addWidget(self.tw_gamemode_chk)

        self.tw_net_chk = QCheckBox("Disable Windows Network Throttling & Boost Multimedia/Game Priority")
        self.tw_net_chk.setChecked(True)
        win_card.addWidget(self.tw_net_chk)

        self.tw_ui_chk = QCheckBox("Disable Window Animations & Transparency Lag (Instant Desktop & Alt-Tab)")
        self.tw_ui_chk.setChecked(True)
        win_card.addWidget(self.tw_ui_chk)

        self.tw_clean_chk = QCheckBox("Deep Clean Windows Temp, Prefetch & Roblox Stale Logs + Flush Standby RAM")
        self.tw_clean_chk.setChecked(True)
        win_card.addWidget(self.tw_clean_chk)

        win_btns = QHBoxLayout()
        win_btns.setSpacing(10)

        apply_all_tw_btn = QPushButton("APPLY ALL WINDOWS TWEAKS")
        apply_all_tw_btn.setObjectName("startButton")
        apply_all_tw_btn.clicked.connect(self.apply_all_windows_tweaks)

        temp_btn = QPushButton("Clean Temp & Flush RAM")
        temp_btn.setObjectName("actionButton")
        temp_btn.clicked.connect(self.deep_clean_and_flush_ram)

        restore_tw_btn = QPushButton("Restore Defaults")
        restore_tw_btn.setObjectName("stopButton")
        restore_tw_btn.clicked.connect(self.restore_windows_tweaks)

        win_btns.addWidget(apply_all_tw_btn)
        win_btns.addWidget(temp_btn)
        win_btns.addWidget(restore_tw_btn)
        win_card.addLayout(win_btns)

        self.win_status_label = QLabel("System status: Ready")
        self.win_status_label.setObjectName("accentText")
        self.win_status_label.setWordWrap(True)
        win_card.addWidget(self.win_status_label)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def find_roblox_version_dirs(self):
        local_app = os.environ.get("LOCALAPPDATA", "")
        paths = [
            os.path.join(local_app, "Roblox", "Versions", "version-*"),
            os.path.join(local_app, "Bloxstrap", "Modifications"),
            os.path.join(local_app, "Fishstrap", "Modifications"),
        ]
        found = []
        for pattern in paths:
            for match in glob.glob(pattern):
                if os.path.isdir(match):
                    found.append(match)
        return found

    def apply_roblox_fps_boost(self):
        dirs = self.find_roblox_version_dirs()
        if not dirs:
            self.fps_status_label.setText(
                "Error: Could not find Roblox folder in AppData\\Local\\Roblox\\Versions."
            )
            return

        raw_fps = self.fps_cap_combo.currentText().split()[0]
        target_fps = int(raw_fps)

        flags = {
            "DFIntTaskSchedulerTargetFps": target_fps,
            "FFlagTaskSchedulerLimitTargetFpsTo2402": "False",
        }

        if self.chk_low_gfx.isChecked():
            flags.update({
                "FFlagDisablePostFx": "True",
                "DFIntDebugFRMQualityLevelOverride": 1,
                "FIntRenderShadowIntensity": 0,
                "FFlagGlobalWindRendering": "False",
            })

        if self.chk_no_telemetry.isChecked():
            flags.update({
                "FFlagDebugDisableTelemetryEphemeralCounter": "True",
                "FFlagDebugDisableTelemetryEphemeralStat": "True",
                "FFlagDebugDisableTelemetryEventIngest": "True",
                "FFlagDebugDisableTelemetryPoint": "True",
                "FFlagDebugDisableTelemetryV2Counter": "True",
                "FFlagDebugDisableTelemetryV2Event": "True",
                "FFlagDebugDisableTelemetryV2Stat": "True",
            })

        if self.chk_textures.isChecked():
            flags.update({
                "DFFlagTextureQualityOverrideEnabled": "True",
                "DFIntTextureQualityOverride": 0,
            })

        applied_count = 0
        for folder in dirs:
            client_settings = os.path.join(folder, "ClientSettings")
            os.makedirs(client_settings, exist_ok=True)
            json_path = os.path.join(client_settings, "ClientAppSettings.json")
            with open(json_path, "w", encoding="utf-8") as f:
                json.dump(flags, f, indent=4)
            applied_count += 1

        self.fps_status_label.setText(
            f"Applied {target_fps} FPS boost to {applied_count} Roblox folder(s)! Restart Roblox to take effect."
        )

    def reset_roblox_fps_boost(self):
        dirs = self.find_roblox_version_dirs()
        removed = 0
        for folder in dirs:
            json_path = os.path.join(folder, "ClientSettings", "ClientAppSettings.json")
            if os.path.exists(json_path):
                os.remove(json_path)
                removed += 1
        self.fps_status_label.setText(
            f"Removed custom FastFlags from {removed} folder(s). Roblox restored to default."
        )

    def enable_high_performance_power(self):
        try:
            subprocess.run(
                ["powercfg", "/setactive", "8c5e7fda-e8bf-4a96-9a85-a6e23a8c635c"],
                check=False,
                creationflags=subprocess.CREATE_NO_WINDOW
            )
            self.win_status_label.setText("Windows High Performance power plan activated!")
        except Exception as e:
            self.win_status_label.setText(f"Could not switch power plan: {e}")

    def clear_temp_cache(self):
        temp_dir = os.environ.get("TEMP", "")
        deleted = 0
        if temp_dir and os.path.isdir(temp_dir):
            for entry in os.listdir(temp_dir):
                full_path = os.path.join(temp_dir, entry)
                try:
                    if os.path.isfile(full_path) or os.path.islink(full_path):
                        os.unlink(full_path)
                        deleted += 1
                    elif os.path.isdir(full_path):
                        shutil.rmtree(full_path, ignore_errors=True)
                        deleted += 1
                except Exception:
                    pass
        self.win_status_label.setText(f"Cleaned {deleted} temporary cache items.")

    def apply_all_windows_tweaks(self):
        import winreg
        applied = []
        self.win_status_label.setText("Applying Windows & Roblox Max-FPS tweaks...")
        QApplication.processEvents()

        if self.tw_power_chk.isChecked():
            try:
                subprocess.run(["powercfg", "-duplicatescheme", "e9a42b02-d5df-448d-aa00-03f14749eb61"],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000)
                res = subprocess.run(["powercfg", "-setactive", "e9a42b02-d5df-448d-aa00-03f14749eb61"],
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000)
                if res.returncode != 0:
                    subprocess.run(["powercfg", "-setactive", "8c5e7fda-e8bf-4a96-9a85-a6e23a8c635c"],
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000)
                applied.append("Max Power Plan")
            except Exception:
                pass

        if self.tw_gamemode_chk.isChecked():
            try:
                with winreg.CreateKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\GameBar") as k:
                    winreg.SetValueEx(k, "AllowAutoGameMode", 0, winreg.REG_DWORD, 1)
                    winreg.SetValueEx(k, "AutoGameModeEnabled", 0, winreg.REG_DWORD, 1)
                with winreg.CreateKey(winreg.HKEY_CURRENT_USER, r"System\GameConfigStore") as k:
                    winreg.SetValueEx(k, "GameDVR_Enabled", 0, winreg.REG_DWORD, 0)
                    winreg.SetValueEx(k, "GameDVR_FSEBehaviorMode", 0, winreg.REG_DWORD, 2)
                applied.append("Game Mode + DVR Off")
            except Exception:
                pass

        if self.tw_net_chk.isChecked():
            try:
                with winreg.CreateKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Windows NT\CurrentVersion\Multimedia\SystemProfile") as k:
                    winreg.SetValueEx(k, "NetworkThrottlingIndex", 0, winreg.REG_DWORD, 0xFFFFFFFF)
                    winreg.SetValueEx(k, "SystemResponsiveness", 0, winreg.REG_DWORD, 0)
                with winreg.CreateKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Windows NT\CurrentVersion\Multimedia\SystemProfile\Tasks\Games") as k:
                    winreg.SetValueEx(k, "GPU Priority", 0, winreg.REG_DWORD, 8)
                    winreg.SetValueEx(k, "Priority", 0, winreg.REG_DWORD, 6)
                    winreg.SetValueEx(k, "Scheduling Category", 0, winreg.REG_SZ, "High")
                applied.append("Low-Latency Network/GPU")
            except Exception:
                applied.append("User-Level Priority")

        if self.tw_ui_chk.isChecked():
            try:
                with winreg.CreateKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize") as k:
                    winreg.SetValueEx(k, "EnableTransparency", 0, winreg.REG_DWORD, 0)
                with winreg.CreateKey(winreg.HKEY_CURRENT_USER, r"Control Panel\Desktop") as k:
                    winreg.SetValueEx(k, "MenuShowDelay", 0, winreg.REG_SZ, "0")
                with winreg.CreateKey(winreg.HKEY_CURRENT_USER, r"Control Panel\Desktop\WindowMetrics") as k:
                    winreg.SetValueEx(k, "MinAnimate", 0, winreg.REG_SZ, "0")
                applied.append("Zero-Lag UI")
            except Exception:
                pass

        if self.tw_clean_chk.isChecked():
            freed_mb = self._run_cleanup_and_trim()
            applied.append(f"Cleaned {freed_mb} MB + RAM Trimmed")

        self.win_status_label.setText("Applied: " + "  •  ".join(applied) if applied else "Select at least one tweak above.")

    def _run_cleanup_and_trim(self):
        freed_bytes = 0
        targets = [
            os.environ.get("TEMP", ""),
            os.path.join(os.environ.get("LOCALAPPDATA", ""), "Roblox", "logs"),
            os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Temp"),
        ]
        for folder in targets:
            if not folder or not os.path.isdir(folder):
                continue
            for root_d, dirs, files in os.walk(folder):
                for fn in files:
                    fp = os.path.join(root_d, fn)
                    try:
                        sz = os.path.getsize(fp)
                        os.remove(fp)
                        freed_bytes += sz
                    except Exception:
                        pass
        try:
            ctypes.windll.psapi.EmptyWorkingSet(ctypes.windll.kernel32.GetCurrentProcess())
        except Exception:
            pass
        return round(freed_bytes / (1024 * 1024), 1)

    def deep_clean_and_flush_ram(self):
        freed_mb = self._run_cleanup_and_trim()
        self.win_status_label.setText(f"Cleaned {freed_mb} MB of temp/Roblox logs and flushed idle RAM!")

    def restore_windows_tweaks(self):
        import winreg
        try:
            subprocess.run(["powercfg", "-setactive", "381b4222-f694-41f0-9685-ff5bb260df2e"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, creationflags=0x08000000)
            with winreg.CreateKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize") as k:
                winreg.SetValueEx(k, "EnableTransparency", 0, winreg.REG_DWORD, 1)
            with winreg.CreateKey(winreg.HKEY_CURRENT_USER, r"System\GameConfigStore") as k:
                winreg.SetValueEx(k, "GameDVR_Enabled", 0, winreg.REG_DWORD, 1)
        except Exception:
            pass
        self.win_status_label.setText("Restored balanced Windows power plan, transparency, and default capture settings.")

    def toggle_keystrokes_overlay(self):
        self.ks_enabled = self.ks_enable_chk.isChecked()
        self.settings.setValue("ks_enabled", "true" if self.ks_enabled else "false")
        if self.ks_enabled:
            self.keystrokes_overlay.show()
        else:
            self.keystrokes_overlay.hide()

    def toggle_keystrokes_extra(self):
        self.ks_extra_rows = self.ks_extra_chk.isChecked()
        self.settings.setValue("ks_extra_rows", "true" if self.ks_extra_rows else "false")
        self.keystrokes_overlay.set_extra_rows_visible(self.ks_extra_rows)

    def on_ks_opacity_changed(self, val):
        self.ks_opacity = val
        self.settings.setValue("ks_opacity", val)
        self.keystrokes_overlay.apply_overlay_style(force=True)

    def closeEvent(self, event):
        if hasattr(self, "keystrokes_overlay"):
            self.keystrokes_overlay.close()
        super().closeEvent(event)

    def build_personalization_page(self):
        scroll, layout = self.make_scroll_page()

        heading = QLabel("Personalization")
        heading.setObjectName("pageTitle")
        layout.addWidget(heading)

        sub = QLabel("Customize Slaughter V1 color theme, custom accent color, and UI text size.")
        sub.setObjectName("muted")
        layout.addWidget(sub)

        card = self.make_card(
            layout,
            "GUI Theme Presets (8 Themes)",
            "Switch Slaughter look anytime."
        )

        grid = QGridLayout()
        grid.setSpacing(10)
        preset_names = ["Purple", "Dark", "Light", "Crimson", "Emerald", "Ocean Blue", "Sunset Gold", "Cyber Pink"]
        for idx, theme_name in enumerate(preset_names):
            accent = self.themes[theme_name]["accent"]
            btn = QPushButton(theme_name)
            btn.setStyleSheet(
                f"background: {accent}; color: #ffffff; border: none; "
                f"border-radius: 8px; padding: 10px 14px; font-weight: 800;"
            )
            btn.clicked.connect(
                lambda checked=False, t=theme_name: self.set_theme(t)
            )
            grid.addWidget(btn, idx // 4, idx % 4)
        card.addLayout(grid)

        custom_btn = QPushButton("PICK ANY CUSTOM ACCENT COLOR")
        custom_btn.setObjectName("actionButton")
        custom_btn.clicked.connect(self.pick_custom_gui_accent)
        card.addWidget(custom_btn)

        size_card = self.make_card(
            layout,
            "UI Text Size",
            "Scale interface font size."
        )
        size_row = QHBoxLayout()
        size_row.setSpacing(14)
        size_row.addWidget(QLabel("Font Size (px):"))
        self.font_slider = QSlider(Qt.Orientation.Horizontal)
        self.font_slider.setRange(11, 18)
        self.font_slider.setValue(self.text_size)
        self.font_spin = QSpinBox()
        self.font_spin.setRange(11, 18)
        self.font_spin.setValue(self.text_size)
        self.font_slider.valueChanged.connect(self.font_spin.setValue)
        self.font_spin.valueChanged.connect(self.font_slider.setValue)
        self.font_slider.valueChanged.connect(self.on_text_size_changed)
        size_row.addWidget(self.font_slider, 1)
        size_row.addWidget(self.font_spin)
        size_card.addLayout(size_row)

        font_row = QHBoxLayout()
        font_row.setSpacing(12)
        self.font_family_label = QLabel(f"Current Font: {self.font_family}")
        self.font_family_label.setObjectName("muted")
        self.change_font_btn = QPushButton("CHANGE FONT")
        self.change_font_btn.setObjectName("actionButton")
        self.change_font_btn.clicked.connect(self.pick_custom_font)
        font_row.addWidget(self.font_family_label, 1)
        font_row.addWidget(self.change_font_btn)
        size_card.addLayout(font_row)

        layout.addStretch()
        self.pages.addWidget(scroll)

    def pick_custom_font(self):
        current = QFont(getattr(self, "font_family", "Segoe UI"), self.text_size)
        ok, chosen = QFontDialog.getFont(current, self, "Choose Slaughter Font")
        if ok:
            self.font_family = chosen.family()
            self.settings.setValue("font_family", self.font_family)
            if hasattr(self, "font_family_label"):
                self.font_family_label.setText(f"Current Font: {self.font_family}")
            self.apply_theme()

    def pick_custom_gui_accent(self):
        chosen = QColorDialog.getColor(QColor(self.custom_accent), self, "Pick Custom Slaughter Accent Color")
        if chosen.isValid():
            self.custom_accent = chosen.name()
            self.settings.setValue("custom_accent", self.custom_accent)
            self.themes["Custom"]["accent"] = self.custom_accent
            self.set_theme("Custom")

    def on_text_size_changed(self, size):
        self.text_size = size
        self.settings.setValue("text_size", size)
        self.keystrokes_overlay = KeystrokesOverlay(self)
        self.keystrokes_overlay.set_extra_rows_visible(self.ks_extra_rows)
        if self.ks_enabled:
            self.keystrokes_overlay.show()
        if self.high_priority_enabled:
            self.apply_high_priority(silent=True)
        self.apply_theme()
        if self.auto_update_enabled and self.update_manifest_url:
            QTimer.singleShot(2000, lambda: self.check_for_updates(silent=True))

    def change_page(self, index):
        self.pages.setCurrentIndex(index)
        for btn, p_idx in self.nav_buttons:
            btn.setChecked(p_idx == index)
        rail_map = {0: 0, 1: 1, 2: 2, 3: 3, 4: 3, 5: 5, 6: 6, 7: 6, 8: 6, 9: 9, 10: 9, 11: 9, 12: 1}
        active_rail = rail_map.get(index, 0)
        acc = self.themes.get(self.theme, self.themes["Purple"])["accent"]
        for item in getattr(self, "rail_buttons", []):
            rb, t_idx, kind = item
            is_act = (t_idx == active_rail)
            rb.setChecked(is_act)
            rb.setIcon(self._make_rail_icon(kind, acc if is_act else "#8b949e"))

    def _make_rail_icon(self, kind, color_hex):
        from PySide6.QtCore import QRectF
        pm = QPixmap(18, 18)
        pm.fill(Qt.GlobalColor.transparent)
        p = QPainter(pm)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        pen = QPen(QColor(color_hex))
        pen.setWidthF(1.6)
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
        p.setPen(pen)
        if kind == "combat":
            p.drawLine(3, 15, 14, 4)
            p.drawLine(11, 4, 14, 4)
            p.drawLine(14, 4, 14, 7)
            p.drawLine(4, 11, 7, 14)
        elif kind == "crosshair":
            p.drawEllipse(QRectF(3.5, 3.5, 11, 11))
            p.drawLine(9, 1, 9, 5)
            p.drawLine(9, 13, 9, 17)
            p.drawLine(1, 9, 5, 9)
            p.drawLine(13, 9, 17, 9)
        elif kind == "macros":
            p.drawLine(10, 2, 5, 10)
            p.drawLine(5, 10, 9, 10)
            p.drawLine(9, 10, 8, 16)
            p.drawLine(8, 16, 13, 8)
            p.drawLine(13, 8, 9, 8)
        elif kind == "recorder":
            p.drawEllipse(QRectF(3, 3, 12, 12))
            p.setBrush(QColor(color_hex))
            p.drawEllipse(QRectF(6.5, 6.5, 5, 5))
        elif kind == "music":
            p.drawLine(7, 13, 7, 4)
            p.drawLine(7, 4, 14, 3)
            p.drawLine(14, 3, 14, 11)
            p.drawEllipse(QRectF(4, 11, 3.5, 3.5))
            p.drawEllipse(QRectF(11, 9.5, 3.5, 3.5))
        elif kind == "mods":
            p.drawRect(QRectF(3, 3, 5, 5))
            p.drawRect(QRectF(10, 3, 5, 5))
            p.drawRect(QRectF(3, 10, 5, 5))
            p.drawRect(QRectF(10, 10, 5, 5))
        else:
            p.drawLine(3, 5, 15, 5)
            p.drawLine(3, 9, 15, 9)
            p.drawLine(3, 13, 15, 13)
            p.drawEllipse(QRectF(6, 3.8, 2.4, 2.4))
            p.drawEllipse(QRectF(10, 7.8, 2.4, 2.4))
            p.drawEllipse(QRectF(5, 11.8, 2.4, 2.4))
        p.end()
        return QIcon(pm)

    def set_theme(self, theme_name):
        self.theme = theme_name
        self.settings.setValue("theme", theme_name)
        self.keystrokes_overlay = KeystrokesOverlay(self)
        self.keystrokes_overlay.set_extra_rows_visible(self.ks_extra_rows)
        if self.ks_enabled:
            self.keystrokes_overlay.show()
        if self.high_priority_enabled:
            self.apply_high_priority(silent=True)
        self.apply_theme()
        if self.auto_update_enabled and self.update_manifest_url:
            QTimer.singleShot(2000, lambda: self.check_for_updates(silent=True))

    def apply_theme(self):
        if hasattr(self, "keystrokes_overlay"): self.keystrokes_overlay.apply_overlay_style(force=True)
        if hasattr(self, "perf_hud"): self.perf_hud.apply_hud_style()
        t = self.themes.get(self.theme, self.themes["Purple"])
        ff = getattr(self, "font_family", "Segoe UI")
        self.setStyleSheet(f"""
QMainWindow, QWidget {{ background: #0e1117; color: #e6edf3; font-family: "{ff}", sans-serif; font-size: {self.text_size}px; }}
QFrame#topbar {{ background: #0b0e14; border-bottom: 1px solid #1c222d; }}
QFrame#iconRail {{ background: #0b0e14; border-right: 1px solid #1c222d; }}
QFrame#secPanel {{ background: #10141c; border-right: 1px solid #1c222d; }}
QFrame#content {{ background: #0e1117; }}
QFrame#footBox {{ background: #141923; border: 1px solid #1e2532; border-radius: 6px; }}
QLabel#logo {{ font-size: 15px; font-weight: 800; letter-spacing: 0.5px; color: #f0f6fc; }}
QLabel#verBadge {{ background: #161b26; color: {t["accent"]}; border: 1px solid #232b3a; border-radius: 4px; padding: 2px 6px; font-size: 10px; font-weight: 700; }}
QLabel#secHeader {{ font-size: 10px; font-weight: 800; letter-spacing: 1px; color: #6e7681; padding-left: 8px; }}
QLabel#footTitle {{ font-size: 11px; font-weight: 700; color: #e6edf3; }}
QLabel#statusPill {{ background: #141923; color: {t["accent"]}; border: 1px solid {t["accent"]}; border-radius: 10px; padding: 3px 10px; font-size: 10px; font-weight: 800; }}
QLabel#pageTitle {{ font-size: 20px; font-weight: 800; color: #f0f6fc; }}
QLabel#cardTitle {{ font-size: 10px; font-weight: 800; letter-spacing: 1px; color: #8b949e; }}
QLabel#muted {{ color: #7d8590; font-size: 11px; }}
QLabel#accentText {{ color: {t["accent"]}; font-weight: 700; }}
QFrame#card {{ background: #131822; border: 1px solid #1e2532; border-radius: 8px; }}
QLineEdit#topSearch {{ background: #141923; color: #e6edf3; border: 1px solid #212836; border-radius: 6px; padding: 5px 12px; font-size: 12px; }}
QLineEdit#topSearch:focus {{ border: 1px solid {t["accent"]}; }}
QCheckBox {{ spacing: 10px; color: #e6edf3; font-weight: 500; }}
QCheckBox::indicator {{ width: 32px; height: 17px; border-radius: 8px; border: 1px solid #2b3344; background: #1a202c; }}
QCheckBox::indicator:checked {{ background: {t["accent"]}; border: 1px solid {t["accent"]}; }}
QPushButton#railButton {{ border-radius: 7px; border: none; background: transparent; color: #7d8590; font-size: 15px; font-weight: 700; }}
QPushButton#railButton:hover {{ background: #161c28; color: #f0f6fc; }}
QPushButton#railButton:checked {{ background: #192130; color: {t["accent"]}; border-left: 2px solid {t["accent"]}; }}
QPushButton#navButton {{ text-align: left; padding: 7px 10px; border-radius: 6px; border: none; background: transparent; color: #8b949e; font-size: 12px; font-weight: 600; }}
QPushButton#navButton:hover {{ background: #161c27; color: #e6edf3; }}
QPushButton#navButton:checked {{ background: #1a2230; color: #f0f6fc; font-weight: 700; }}
QPushButton#startButton {{ background: {t["accent"]}; color: #fff; border: none; border-radius: 6px; padding: 8px 15px; font-weight: 700; }}
QPushButton#actionButton, QPushButton#hotkeyButton, QPushButton#stopButton {{ background: #161b26; color: #e6edf3; border: 1px solid #242c3d; border-radius: 6px; padding: 8px 14px; font-weight: 600; }}
QPushButton#actionButton:hover, QPushButton#hotkeyButton:hover {{ border: 1px solid {t["accent"]}; }}
QLineEdit, QTextEdit, QComboBox, QSpinBox, QListWidget {{ background: #0e1219; color: #e6edf3; border: 1px solid #222938; border-radius: 6px; padding: 6px 10px; }}
QLineEdit:focus, QTextEdit:focus, QComboBox:focus, QSpinBox:focus {{ border: 1px solid {t["accent"]}; }}
QSlider::groove:horizontal {{ height: 4px; background: #1d2432; border-radius: 2px; }}
QSlider::handle:horizontal {{ background: {t["accent"]}; width: 13px; height: 13px; margin: -5px 0; border-radius: 6px; }}
QSlider::sub-page:horizontal {{ background: {t["accent"]}; border-radius: 2px; }}
""")

if __name__ == "__main__":
    app = QApplication(sys.argv)
    window = Slaughter()
    window.show()
    sys.exit(app.exec())



