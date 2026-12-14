#!/usr/bin/env python3
"""ALPINE: an arctic-themed terminal front end for local Ollama models.

Setup:   pip install textual ollama
Run:     python alpine.py
"""
import difflib
import json
import math
import random
import re
import shutil
import subprocess
import threading
import time
from datetime import datetime
from pathlib import Path
from urllib.parse import unquote

import ollama
from rich.console import Group
from rich.markdown import Markdown
from rich.text import Text
from textual import work
from textual.app import App, ComposeResult
from textual.binding import Binding
from textual.containers import Center, Horizontal, Vertical, VerticalScroll
from textual.screen import Screen
from textual.widgets import DirectoryTree, Footer, Input, OptionList, ProgressBar, Select, Static, TextArea
from textual.widgets.option_list import Option

# ---- Make it yours ---------------------------------------------------------
AI_NAME = "ALPINE"
TAGLINE = "local intelligence // offline // yours"
DEFAULT_MODEL = "qwen2.5:7b"   # used if no installed model contains "qwen"
# Default prompt. Edit it live from the ALPINE menu (System Prompt); your version is
# saved to ~/.config/alpine/system_prompt.txt and wins over this one.
DEFAULT_SYSTEM_PROMPT = (
    f"You are {AI_NAME}, a calm, concise local AI assistant running offline on "
    f"the user's own machine. If asked who you are, say you are {AI_NAME}."
)

# Themes. Every color in ALPINE comes from the active theme (Theme in the menu).
THEMES = {
    "glacier": {
        "desc": "icy blues with an aurora-teal accent",
        "bg": "#0a1420", "panel": "#10253a", "deep": "#1b3a52", "hi": "#245a7d",
        "ice": "#7fd6ff", "snow": "#e6f6ff", "aurora": "#7ff0d8", "dim": "#5d7f99", "sub": "#a9cde0",
        "gradient": ["#ffffff", "#f0fbff", "#d4f1ff", "#b0e4ff", "#8fd9ff", "#6fcdf5", "#55c0e8", "#7ff0d8"],
    },
    "aurora": {
        "desc": "northern lights: mint, teal and violet",
        "bg": "#08141a", "panel": "#0e2a2e", "deep": "#17454a", "hi": "#1f6b66",
        "ice": "#7ff0c8", "snow": "#eafff6", "aurora": "#c39bff", "dim": "#5f8a86", "sub": "#b5e6d6",
        "gradient": ["#f4fffb", "#d8fff0", "#b4f8dc", "#8ff0c8", "#7fe0d8", "#8fc8f0", "#a9a8f4", "#c39bff"],
    },
    "midnight": {
        "desc": "polar night: deep indigo with cool periwinkle",
        "bg": "#0b0e1c", "panel": "#141a33", "deep": "#222b52", "hi": "#34428a",
        "ice": "#8fa8ff", "snow": "#e9eeff", "aurora": "#6fe3ff", "dim": "#6b749c", "sub": "#b6c1f0",
        "gradient": ["#ffffff", "#e6ebff", "#cbd6ff", "#aebfff", "#93a7ff", "#7c92f5", "#6a7fe0", "#6fe3ff"],
    },
    "polar": {
        "desc": "snow and slate: near-monochrome",
        "bg": "#07090c", "panel": "#0f1419", "deep": "#1c242c", "hi": "#2f3d4a",
        "ice": "#cfe8f5", "snow": "#f4f9fc", "aurora": "#ffffff", "dim": "#6b7c88", "sub": "#9fb2bf",
        "gradient": ["#ffffff", "#f2f7fa", "#e0eaf0", "#cddae3", "#b8c8d4", "#a3b5c3", "#8ea2b2", "#79909f"],
    },
}
ICE = SNOW = AURORA = DIM = SUB = BG = ""
GRADIENT: list = []


def apply_theme(name: str) -> str:
    """Point the color names at a theme. Returns the theme actually applied."""
    global ICE, SNOW, AURORA, DIM, SUB, BG, GRADIENT
    name = name if name in THEMES else "glacier"
    t = THEMES[name]
    ICE, SNOW, AURORA, DIM, SUB, BG = t["ice"], t["snow"], t["aurora"], t["dim"], t["sub"], t["bg"]
    GRADIENT = t["gradient"]
    return name


apply_theme("glacier")

# The banner is drawn from real shapes (polygons with straight and diagonal edges)
# and converted to block characters, which terminals draw edge to edge, so the
# strokes have no hairline gaps. Each cell is sampled as a 2x2 grid of quarter
# blocks, which lets diagonal edges look smooth.
LOGO_GAP = 1            # blank columns between the logo and the first letter
LETTER_GAP = 1          # blank columns between letters
# One color per letter (L, P, I, N, E), or None to use the theme's ice color for all.
LETTER_COLORS = None

ROW_SAMPLES = 8  # horizontal scan lines per sub-pixel row; across a line the coverage is worked out exactly


def _crossings(poly: list, y: float) -> list:
    """The x ranges a polygon covers along the horizontal line at height y."""
    xs, j = [], len(poly) - 1
    for i in range(len(poly)):
        (xi, yi), (xj, yj) = poly[i], poly[j]
        if (yi > y) != (yj > y):
            xs.append(xi + (y - yi) * (xj - xi) / (yj - yi))
        j = i
    xs.sort()
    return [(xs[i], xs[i + 1]) for i in range(0, len(xs) - 1, 2)]


def _union(a: list, b: list) -> list:
    out = []
    for lo, hi in sorted(a + b):
        if out and lo <= out[-1][1]:
            out[-1] = (out[-1][0], max(out[-1][1], hi))
        else:
            out.append((lo, hi))
    return out


def _minus(a: list, b: list) -> list:
    out = []
    for lo, hi in a:
        pieces = [(lo, hi)]
        for blo, bhi in b:
            pieces = [p for plo, phi in pieces
                      for p in ((plo, min(phi, blo)), (max(plo, bhi), phi)) if p[1] > p[0]]
        out += pieces
    return out


def coverage(shapes: list, width: int, height: float, sx: int, sy: int) -> list:
    """How much of each sub-pixel the shapes cover, 0.0 to 1.0. shapes: ("+" add / "-" cut, polygon) in
    units where a terminal cell is 1 wide and 2 tall. Each cell is split into sx by sy sub-pixels."""
    rows, cols = round(height * sy / 2), width * sx
    grid = [[0.0] * cols for _ in range(rows)]
    for j in range(rows):
        for s in range(ROW_SAMPLES):
            y = (j + (s + 0.5) / ROW_SAMPLES) * 2 / sy
            spans = []
            for mode, poly in shapes:
                if min(p[1] for p in poly) <= y <= max(p[1] for p in poly):
                    spans = _union(spans, _crossings(poly, y)) if mode == "+" else _minus(spans, _crossings(poly, y))
            for lo, hi in spans:
                for px in range(max(0, int(lo * sx)), min(cols, math.ceil(hi * sx))):
                    part = min(hi, (px + 1) / sx) - max(lo, px / sx)
                    if part > 0:
                        grid[j][px] += part * sx / ROW_SAMPLES
    return grid


def box(x0, y0, x1, y1) -> list:
    return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]


# The mountain logo doubles as the "A": a solid peak with one triangular hole, like the app icon.
LOGO_SHAPES = [
    ("+", [(8, 0), (16, 16), (0, 16)]),
    ("-", [(8, 6), (11.5, 13), (4.5, 13)]),
]
LOGO_SIZE = (16, 16)  # width, height in pixels

# Letters are 12 pixels tall; their corners are cut on the same slope as the mountain.
LETTER_SHAPES = {
    "L": ([("+", box(0, 0, 2, 12)), ("+", [(0, 10), (6, 10), (5, 12), (0, 12)])], 6),
    "P": ([
        ("+", box(0, 0, 2, 12)),
        ("+", [(0, 0), (5, 0), (6, 2), (6, 6), (5, 8), (0, 8)]),
        ("-", box(2, 2, 4, 6)),
    ], 6),
    "I": ([
        ("+", box(2, 0, 4, 12)),
        ("+", [(0, 2), (1, 0), (5, 0), (6, 2)]),
        ("+", [(0, 10), (6, 10), (5, 12), (1, 12)]),
    ], 6),
    "N": ([
        ("+", box(0, 0, 2, 12)), ("+", box(7, 0, 9, 12)),
        ("+", [(1, 0), (4, 0), (9, 12), (6, 12)]),
    ], 9),
    "E": ([
        ("+", box(0, 0, 2, 12)),
        ("+", [(2, 0), (5, 0), (6, 2), (2, 2)]),
        ("+", box(2, 5, 5, 7)),
        ("+", [(2, 10), (6, 10), (5, 12), (2, 12)]),
    ], 6),
}

def _scaled(shapes: list, k: float) -> list:
    return [(mode, [(x * k, y * k) for x, y in poly]) for mode, poly in shapes]


def _gap(n: int, k: float) -> int:
    return max(1, round(n * k))


def banner_dims(k: float = 1) -> tuple:
    """(width in columns, height in terminal rows) of the banner at scale k."""
    lw = round(LOGO_SIZE[0] * k)
    letters = sum(math.ceil(w * k) for _, w in LETTER_SHAPES.values())
    return lw + _gap(LOGO_GAP, k) + letters + 4 * _gap(LETTER_GAP, k), round(LOGO_SIZE[1] * k) // 2


# How finely the banner is drawn: sub-pixels per character cell (columns, rows) and the characters used.
# "smooth" uses half blocks, "fine" quarter blocks (drawn natively by Konsole, Kitty, Alacritty, WezTerm,
# foot...), "finest" sextants, which need a terminal or font that has them.
DETAIL = {"smooth": (1, 2), "fine": (2, 2), "finest": (2, 3)}
DETAIL_ORDER = ["fine", "finest", "smooth"]
QUAD = " ▘▝▀▖▌▞▛▗▚▐▜▄▙▟█"


def glyph(detail: str, mask: int) -> str:
    """The character that lights up the sub-pixels in mask (bit i = sub-pixel i, row by row)."""
    if detail == "smooth":
        return " ▀▄█"[mask]
    if detail == "fine":
        return QUAD[mask]
    if mask == 0:
        return " "
    if mask == 63:
        return "█"
    if mask == 21:
        return "▌"  # left half
    if mask == 42:
        return "▐"  # right half
    return chr(0x1FB00 + mask - 1 - (mask > 21) - (mask > 42))


_cover_cache = {}


def banner_coverage(k: float, detail: str) -> tuple:
    """(coverage grid, columns where the logo ends and each letter starts) at scale k. Worked out once."""
    key = (k, detail)
    if key not in _cover_cache:
        sx, sy = DETAIL[detail]
        lw, lh = round(LOGO_SIZE[0] * k), LOGO_SIZE[1] * k
        width, _ = banner_dims(k)
        shapes, starts = list(_scaled(LOGO_SHAPES, k)), []
        x = lw + _gap(LOGO_GAP, k)
        for letter in "LPINE":
            letter_shapes, w = LETTER_SHAPES[letter]
            starts.append(x)
            # the letters sit on the logo's baseline
            shapes += [(mode, [(px + x, py + lh - 12 * k) for px, py in poly])
                       for mode, poly in _scaled(letter_shapes, k)]
            x += math.ceil(w * k) + _gap(LETTER_GAP, k)
        _cover_cache[key] = (coverage(shapes, width, lh, sx, sy), starts)
    return _cover_cache[key]


def _hex(c) -> str:
    return "#{:02x}{:02x}{:02x}".format(*(max(0, min(255, round(v))) for v in c))


def _rgb(h: str) -> tuple:
    h = h.lstrip("#")
    return tuple(int(h[i:i + 2], 16) for i in (0, 2, 4))


def fit_cell(targets: list, covers: list) -> tuple:
    """Split a cell's sub-pixels into two groups with one color each, as close to the targets as
    possible (a small two-means). Returns (mask of the first group, its color, other color, mean covers)."""
    n = len(targets)
    mask = [c >= 0.5 for c in covers]
    if all(mask) or not any(mask):  # nothing to split by coverage: split by brightness instead
        lum = [sum(t) for t in targets]
        mid = (max(lum) + min(lum)) / 2
        mask = [v > mid for v in lum] if max(lum) - min(lum) > 30 else [mask[0]] * n

    def mean(group):
        return tuple(sum(c[i] for c in group) / len(group) for i in range(3)) if group else None

    for _ in range(3):
        a = mean([t for t, m in zip(targets, mask) if m])
        b = mean([t for t, m in zip(targets, mask) if not m])
        if a is None or b is None:
            break
        new = [sum((t[i] - a[i]) ** 2 for i in range(3)) < sum((t[i] - b[i]) ** 2 for i in range(3)) for t in targets]
        if new == mask:
            break
        mask = new
    a = mean([t for t, m in zip(targets, mask) if m])
    b = mean([t for t, m in zip(targets, mask) if not m])
    ca = [c for c, m in zip(covers, mask) if m]
    cb = [c for c, m in zip(covers, mask) if not m]
    return (sum(1 << i for i, m in enumerate(mask) if m), a, b,
            sum(ca) / len(ca) if ca else 0.0, sum(cb) / len(cb) if cb else 0.0)


_cell_cache = {}


def banner_cells(k: float = 1, detail: str = "fine") -> list:
    """The banner as rows of cells: None (see-through) or (character, color, background, cover, background cover).
    Every sub-pixel is blended with the screen background by how much of it the shape covers, which is
    what makes the edges smooth; each cell then gets the character and two colors that match it best."""
    detail = detail if detail in DETAIL else "fine"
    key = (k, detail, BG, ICE, tuple(GRADIENT), tuple(LETTER_COLORS or ()))
    if key in _cell_cache:
        return _cell_cache[key]
    sx, sy = DETAIL[detail]
    grid, starts = banner_coverage(k, detail)
    rows_sub, height = len(grid), LOGO_SIZE[1] * k
    bg = _rgb(BG)
    letter_rgb = [_rgb(c) for c in (LETTER_COLORS or [ICE] * 5)]
    row_rgb = [_rgb(gradient_at((j + 0.5) / rows_sub * (height - 1), height)) for j in range(rows_sub)]
    cells = []
    for r in range(rows_sub // sy):
        row = []
        for c in range(len(grid[0]) // sx):
            letter = sum(1 for st in starts if c >= st) - 1  # -1 is the logo
            covers, targets = [], []
            for j in range(r * sy, r * sy + sy):
                col = row_rgb[j] if letter < 0 else letter_rgb[letter]
                for i in range(c * sx, c * sx + sx):
                    cv = min(1.0, grid[j][i])
                    covers.append(cv)
                    targets.append(tuple(bg[q] + (col[q] - bg[q]) * cv for q in range(3)))
            if max(covers) < 0.03:
                row.append(None)
                continue
            mask, a, b, ca, cb = fit_cell(targets, covers)
            full = (1 << (sx * sy)) - 1
            if mask == 0:
                row.append((" ", None, _hex(b), 0.0, cb))
            elif mask == full:
                row.append((" ", None, _hex(a), 0.0, ca))
            else:
                row.append((glyph(detail, mask), _hex(a), _hex(b), ca, cb))
        cells.append(row)
    _cell_cache[key] = cells
    return cells


def pick_scale(width: int, height: int, setting="auto") -> float:
    """The biggest banner that still leaves room for the whole menu (it needs 25 rows plus the header)."""
    if setting in (1, 1.5, 2):
        return setting
    for k in (2, 1.5, 1):
        bw, rows = banner_dims(k)
        if height >= rows + 5 + 25 + 2 and width >= bw + 4:
            return k
    return 1


def mix(a: str, b: str, t: float) -> str:
    """Blend two #rrggbb colors: t=0 gives a, t=1 gives b."""
    pa, pb = a.lstrip("#"), b.lstrip("#")
    return "#" + "".join(
        "{:02x}".format(round(int(pa[i:i + 2], 16) * (1 - t) + int(pb[i:i + 2], 16) * t)) for i in (0, 2, 4))


def gradient_at(y: float, height: float) -> str:
    """The theme's gradient, smoothly blended down the logo."""
    pos = max(0.0, min(1.0, y / max(1, height - 1))) * (len(GRADIENT) - 1)
    i = min(int(pos), len(GRADIENT) - 2)
    return mix(GRADIENT[i], GRADIENT[i + 1], pos - i)


def cell_style(cell: tuple, boost: float = 0.0) -> str:
    """Style for one banner cell; boost lightens it for the shimmer (more where the shape covers more)."""
    _, fg, bg, fc, bc = cell
    if boost:
        fg = lighten(fg, boost * fc) if fg else None
        bg = lighten(bg, boost * bc)
    return f"{fg} on {bg}" if fg else f"on {bg}"


def lighten(color: str, amount: float) -> str:
    """Mix a #rrggbb color toward white."""
    c = color.lstrip("#")
    r, g, b = (int(c[i:i + 2], 16) for i in (0, 2, 4))
    return "#{:02x}{:02x}{:02x}".format(*(round(v + (255 - v) * amount) for v in (r, g, b)))


class Snow:
    """Snowfall on a width x height grid of terminal cells. The number of flakes stays constant:
    a flake that reaches the bottom comes back at the top in a new place, so it never runs dry."""

    DENSITY = 0.022  # flakes per cell

    def __init__(self, rng=None) -> None:
        self.rng = rng or random.Random()
        self.w = self.h = 0
        self.flakes = []  # [x, y, speed, drift, tier]; tier 0 is far and dim, 2 is near and bright

    def clear(self) -> None:
        self.flakes = []

    def _new(self, y=None) -> list:
        r = self.rng
        tier = r.choice((0, 0, 1, 1, 2))
        speed = (0.18, 0.3, 0.45)[tier] * r.uniform(0.8, 1.2)
        return [r.uniform(0, self.w), r.uniform(0, self.h) if y is None else y, speed, r.uniform(-0.05, 0.05), tier]

    def fill(self) -> None:
        """Top the snowfall up to its target amount, spread over the whole area."""
        if self.w and self.h:
            want = max(3, round(self.w * self.h * self.DENSITY))
            self.flakes += [self._new() for _ in range(want - len(self.flakes))]

    def resize(self, w: int, h: int) -> None:
        if (w, h) != (self.w, self.h):
            self.w, self.h = w, h
            self.flakes = [f for f in self.flakes if f[0] < w and f[1] < h]
        self.fill()

    def step(self) -> None:
        if not (self.w and self.h):
            return
        for i, f in enumerate(self.flakes):
            f[1] += f[2]
            f[0] = (f[0] + f[3] + 0.05 * math.sin(f[1] * 1.7)) % self.w
            if f[1] >= self.h:
                self.flakes[i] = self._new(self.rng.uniform(-1.0, 0.0))
        self.fill()

    def cells(self) -> dict:
        """{row: {column: (character, color)}} for the flakes that are on screen."""
        look = (("\u00b7", DIM), ("\u2022", SUB), ("*", SNOW))
        grid = {}
        for x, y, _, _, tier in self.flakes:
            r, c = int(y), int(x)
            if 0 <= r < self.h and 0 <= c < self.w:
                grid.setdefault(r, {})[c] = look[tier]
        return grid


SHIMMER_CYCLE = 90   # frames (0.1s each) between the start of one shimmer and the next
SHIMMER_SWEEP = 40   # frames the light takes to cross the logo


class SnowArea(Static):
    """One piece of the menu background. They all draw from the single snowfall the menu keeps for
    the whole screen, so a flake falls straight down through the header, past the sides of the menu
    box and on to the bottom. Rows of art or text can be laid on top, centered; spaces in them are
    see-through, so snow still shows around the letters."""

    def __init__(self, **kw) -> None:
        super().__init__("", **kw)
        self.rows = []  # each row is a list of (char, style, base color); base is set for the shimmering banner

    def set_rows(self, rows: list) -> None:
        self.rows = rows
        self.paint()

    def on_resize(self, event) -> None:
        self.paint()

    def paint(self) -> None:
        w, h = self.size.width, self.size.height
        if w <= 0 or h <= 0:
            return
        menu = self.screen
        grid = menu.grid if menu.animated else {}
        band = None
        if menu.animated and menu.frame % SHIMMER_CYCLE < SHIMMER_SWEEP:
            band = (menu.frame % SHIMMER_CYCLE) * 2.2 - 8
        x0, y0 = self.region.x, self.region.y
        text = Text(no_wrap=True)
        for r in range(h):
            items = {c - x0: v for c, v in grid.get(y0 + r, {}).items() if x0 <= c < x0 + w}
            if r < len(self.rows):
                row = self.rows[r]
                left = max(0, (w - len(row)) // 2)
                is_text = any(ch != " " for ch, _, base in row if base is None) and not any(b for _, _, b in row)
                for i, (ch, style, base) in enumerate(row):
                    if left + i >= w:
                        break
                    if base is not None:
                        if band is not None and abs(i + 2 * r - band) < 4:
                            style = cell_style(base, (4 - abs(i + 2 * r - band)) / 4 * 0.8)
                        items[left + i] = (ch, style)
                    elif is_text or ch != " " or (style or "").startswith("on "):
                        items[left + i] = (ch, style)  # text lines are opaque, so no flake lands inside a word gap
            pos = 0
            for c in sorted(items):
                if c > pos:
                    text.append(" " * (c - pos))
                ch, style = items[c]
                text.append(ch, style=style)
                pos = c + 1
            if r < h - 1:
                text.append("\n")
        self.update(text)


def installed_models() -> list[dict]:
    """Every model Ollama has installed, with size and quantization for display."""
    try:
        out = []
        for m in ollama.list()["models"]:
            d = m.get("details") or {}
            out.append({
                "name": m.get("model") or m.get("name"),
                "size": (m.get("size") or 0) / 1e9,
                "params": d.get("parameter_size") or "",
                "quant": d.get("quantization_level") or "",
            })
        return sorted(out, key=lambda x: x["name"])
    except Exception:
        return []


CONFIG_DIR = Path.home() / ".config" / "alpine"
CONFIG_FILE = CONFIG_DIR / "model"
PROMPT_FILE = CONFIG_DIR / "system_prompt.txt"
SETTINGS_FILE = CONFIG_DIR / "settings.json"
CHATS_DIR = CONFIG_DIR / "chats"
EXPORT_DIR = Path.home() / "alpine-exports"
BACKUP_DIR = CONFIG_DIR / "backups"
# 4096 context is a safe start for 8 GB of VRAM. Raise it in Model Settings if
# `ollama ps` still shows 100% GPU.
DEFAULT_SETTINGS = {"temperature": 0.7, "top_p": 0.9, "num_ctx": 4096, "num_predict": -1}


def save_model(name: str) -> None:
    try:
        CONFIG_FILE.parent.mkdir(parents=True, exist_ok=True)
        CONFIG_FILE.write_text(name)
    except OSError:
        pass


PREFS_FILE = CONFIG_DIR / "prefs.json"
PRESETS_DIR = CONFIG_DIR / "prompts"
ACTIVE_PROMPT_FILE = CONFIG_DIR / "active_prompt"
DEFAULT_PREFS = {"theme": "glacier", "show_thinking": False, "coding_model": None,
                 "markdown": True, "animations": True, "menu_style": "auto", "banner_detail": "fine"}
# Coding mode (c in the menu, F7 in a chat) layers these on top of your normal settings
# without changing them: the 'coder' prompt, a lower temperature and a bigger context.
# It never makes the temperature higher or the context smaller than you already set.
CODING_PROMPT = "coder"
CODING_TEMPERATURE = 0.2
CODING_CONTEXT = 8192


def load_prefs() -> dict:
    try:
        return {**DEFAULT_PREFS, **json.loads(PREFS_FILE.read_text())}
    except (OSError, ValueError, TypeError):
        return dict(DEFAULT_PREFS)


def save_prefs(prefs: dict) -> None:
    try:
        CONFIG_DIR.mkdir(parents=True, exist_ok=True)
        PREFS_FILE.write_text(json.dumps(prefs, indent=2))
    except OSError:
        pass


# System prompt presets live as text files in ~/.config/alpine/prompts/.
BUILTIN_PROMPTS = {
    "default": DEFAULT_SYSTEM_PROMPT,
    "conversational": (
        f"You are {AI_NAME}, a local AI assistant. Talk like a thoughtful, warm, direct friend who knows a lot. "
        "Answer the question first, then add context only if it helps, and keep replies as short as the question "
        "deserves. Write plain conversational prose with no markdown, since this is a terminal. Be honest: if you "
        "are unsure, say so, and if the user is wrong, say so kindly. Never open with praise like 'Great question!' "
        "and never close with filler."
    ),
    "direct": (
        f"You are {AI_NAME}, a direct, concise local assistant. Answer plainly without moralizing, disclaimers, "
        "or unnecessary warnings. If you are unsure, say so instead of guessing."
    ),
    "coder": (
        f"You are {AI_NAME}, a careful coding assistant. Give working code first, then a brief explanation. "
        "Prefer simple solutions, state which language and version you assume, and point out edge cases and risks."
    ),
    "writer": (
        f"You are {AI_NAME}, a thoughtful writing partner. Match the user's voice and tone, offer concrete edits "
        "and alternatives, and keep feedback specific and kind."
    ),
}


def slug(name: str) -> str:
    return re.sub(r"[^a-z0-9_-]+", "-", name.lower()).strip("-")[:40]


def ensure_presets() -> None:
    """First run: create the built-in prompts, and carry over a prompt edited in an older version."""
    if PRESETS_DIR.exists():
        return
    try:
        PRESETS_DIR.mkdir(parents=True, exist_ok=True)
        for name, text in BUILTIN_PROMPTS.items():
            (PRESETS_DIR / f"{name}.txt").write_text(text)
        if PROMPT_FILE.exists():
            (PRESETS_DIR / "custom.txt").write_text(PROMPT_FILE.read_text())
            ACTIVE_PROMPT_FILE.write_text("custom")
    except OSError:
        pass


def list_presets() -> list:
    return sorted(p.stem for p in PRESETS_DIR.glob("*.txt"))


def read_preset(name: str):
    try:
        return (PRESETS_DIR / f"{name}.txt").read_text()
    except OSError:
        return None


def write_preset(name: str, text: str) -> None:
    PRESETS_DIR.mkdir(parents=True, exist_ok=True)
    (PRESETS_DIR / f"{name}.txt").write_text(text)


def delete_preset(name: str) -> None:
    (PRESETS_DIR / f"{name}.txt").unlink(missing_ok=True)


def set_active_prompt(name: str) -> str:
    CONFIG_DIR.mkdir(parents=True, exist_ok=True)
    ACTIVE_PROMPT_FILE.write_text(name)
    return read_preset(name) or ""


def load_active_prompt() -> tuple:
    try:
        name = ACTIVE_PROMPT_FILE.read_text().strip()
    except OSError:
        name = "default"
    text = read_preset(name)
    if text is None:
        name, text = "default", read_preset("default")
        if text is None:
            text = DEFAULT_SYSTEM_PROMPT
    return name, text


MODEL_SETTINGS_FILE = CONFIG_DIR / "model_settings.json"


def load_model_settings() -> dict:
    """Per-model overrides: {model name: {temperature, top_p, num_ctx, num_predict}}."""
    try:
        data = json.loads(MODEL_SETTINGS_FILE.read_text())
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def save_model_settings(data: dict) -> None:
    try:
        CONFIG_DIR.mkdir(parents=True, exist_ok=True)
        MODEL_SETTINGS_FILE.write_text(json.dumps(data, indent=2))
    except OSError:
        pass


def load_settings() -> dict:
    try:
        saved = json.loads(SETTINGS_FILE.read_text())
        return {**DEFAULT_SETTINGS, **{k: v for k, v in saved.items() if k in DEFAULT_SETTINGS}}
    except (OSError, ValueError, AttributeError):
        return dict(DEFAULT_SETTINGS)


def save_settings(settings: dict) -> None:
    CONFIG_DIR.mkdir(parents=True, exist_ok=True)
    SETTINGS_FILE.write_text(json.dumps(settings, indent=2))


def reset_settings() -> None:
    SETTINGS_FILE.unlink(missing_ok=True)


SETTING_FIELDS = [
    ("temperature", "TEMPERATURE", "creativity: low is focused, high is wild (0 to 2)", "number"),
    ("top_p", "TOP P", "how many word choices it considers (0 to 1)", "number"),
    ("num_ctx", "CONTEXT LENGTH", "tokens of chat it remembers. More uses more VRAM; changing it reloads the model", "integer"),
    ("num_predict", "MAX REPLY LENGTH", "cap on tokens per reply. -1 means no limit", "integer"),
]


def parse_settings(raw: dict) -> tuple:
    """Turn the text fields into real numbers. Returns (settings, error)."""
    try:
        temperature, top_p = float(raw["temperature"]), float(raw["top_p"])
        num_ctx, num_predict = int(raw["num_ctx"]), int(raw["num_predict"])
    except ValueError:
        return None, "Every field needs a number."
    if not 0 <= temperature <= 2:
        return None, "Temperature must be between 0 and 2."
    if not 0 <= top_p <= 1:
        return None, "Top P must be between 0 and 1."
    if not 512 <= num_ctx <= 131072:
        return None, "Context length must be between 512 and 131072."
    if num_predict != -1 and num_predict < 1:
        return None, "Max reply length must be -1 (no limit) or at least 1."
    return {"temperature": temperature, "top_p": top_p, "num_ctx": num_ctx, "num_predict": num_predict}, ""


def list_chats() -> list:
    chats = []
    for f in CHATS_DIR.glob("*.json"):
        try:
            chats.append(json.loads(f.read_text()))
        except (OSError, ValueError):
            pass
    return sorted(chats, key=lambda c: c.get("updated", ""), reverse=True)


def write_chat(data: dict) -> None:
    CHATS_DIR.mkdir(parents=True, exist_ok=True)
    (CHATS_DIR / f"{data['id']}.json").write_text(json.dumps(data, indent=2))


def delete_chat(chat_id: str) -> None:
    (CHATS_DIR / f"{chat_id}.json").unlink(missing_ok=True)


def export_chat(data: dict) -> Path:
    EXPORT_DIR.mkdir(parents=True, exist_ok=True)
    slug = re.sub(r"[^a-z0-9]+", "-", data["title"].lower()).strip("-")[:40] or "chat"
    path = EXPORT_DIR / f"{slug}-{data['id']}.txt"
    lines = [f"{AI_NAME} chat: {data['title']}", f"model: {data['model']}   updated: {data['updated']}", "-" * 60, ""]
    for m in data["messages"]:
        if m["role"] == "user":
            typed, names = parse_attachments(m["content"])
            names += [Path(p).name + " (image)" for p in m.get("images", [])]
            lines += [f"you: {typed}"] + [f"    [attached: {n}]" for n in names] + [""]
        elif m["role"] == "assistant":
            lines += [f"{AI_NAME.lower()}: {m['content']}", ""]
    path.write_text("\n".join(lines))
    return path


def pick_default_model() -> str:
    """Last model you picked, else the first qwen, else the first installed model."""
    names = [m["name"] for m in installed_models()]
    try:
        saved = CONFIG_FILE.read_text().strip()
        if saved in names:
            return saved
    except OSError:
        pass
    for name in names:
        if "qwen" in name.lower():
            return name
    return names[0] if names else DEFAULT_MODEL


IMAGE_EXTS = {".png", ".jpg", ".jpeg", ".webp", ".gif", ".bmp"}
MAX_TEXT_BYTES = 1_000_000
MAX_IMAGE_BYTES = 20_000_000
# Text files are pasted into your message between these markers; the chat view folds them
# back down to a one-line "[+] name" so the screen stays readable.
ATTACH_RE = re.compile(r"--- attached file: ([^\n]+?) ---\n.*?\n--- end of \1 ---\n\n?", re.S)


def parse_attachments(content: str) -> tuple:
    """Returns (what you typed, [names of attached text files])."""
    return ATTACH_RE.sub("", content).strip(), ATTACH_RE.findall(content)


def clean_path(raw: str) -> Path:
    """Accepts what a terminal pastes when you drop a file: quotes, escaped spaces, file:// links."""
    s = raw.strip()
    if len(s) >= 2 and s[0] == s[-1] and s[0] in "'\"":
        s = s[1:-1]
    if s.startswith("file://"):
        s = unquote(s[7:])
    return Path(s.replace("\\ ", " ")).expanduser()


def format_size(n: int) -> str:
    if n < 1024:
        return f"{n} B"
    return f"{n / 1024:.1f} KB" if n < 1_000_000 else f"{n / 1_000_000:.1f} MB"


try:  # Nord is an arctic palette, so it suits ALPINE; older Pygments versions fall back
    from pygments.styles import get_style_by_name
    get_style_by_name("nord")
    CODE_THEME = "nord"
except Exception:
    CODE_THEME = "monokai"
SPINNER = "\u280b\u2819\u2839\u2838\u283c\u2834\u2826\u2827\u2807\u280f"


def soften_breaks(text: str) -> str:
    """Markdown folds single newlines into spaces. Keep the model's own line breaks (outside code blocks)."""
    out, in_code = [], False
    lines = text.split("\n")
    for i, line in enumerate(lines):
        if line.lstrip().startswith("```"):
            in_code = not in_code
            out.append(line)
            continue
        nxt = lines[i + 1] if i + 1 < len(lines) else ""
        if not in_code and line.strip() and nxt.strip() and not nxt.lstrip().startswith("```"):
            line += "  "
        out.append(line)
    return "\n".join(out)


def estimate_tokens(messages: list) -> int:
    return int(sum(len(m.get("content") or "") for m in messages) / 3.5) + 4 * len(messages)


# Commands you can type in the chat box. The help screen (F1) lists these too.
SLASH = {
    "help": "show shortcuts and commands",
    "model": "/model [name]: switch model (no name opens the picker)",
    "temp": "/temp 0.3: temperature for this model (0 to 2)",
    "ctx": "/ctx 8192: context length for this model (8k works too)",
    "max": "/max 512: cap reply length (-1 means no limit)",
    "prompt": "/prompt [name]: switch system prompt (no name lists them)",
    "clear": "start a new chat",
    "regen": "regenerate the last reply",
    "edit": "edit and resend your last message",
    "stop": "stop the reply that is being written",
    "copy": "copy the last reply",
    "export": "export this chat to a text file",
    "think": "show or hide the model's reasoning",
    "code": "turn coding mode on or off",
    "attach": "/attach [path]: attach a file or image",
    "rename": "/rename new title: rename this chat",
    "md": "turn markdown formatting on or off",
    "compare": "/compare [prompt]: compare two models side by side",
}


def split_thinking(text: str) -> tuple:
    """Separate <think>...</think> reasoning from the answer. Returns (answer, thought)."""
    if "</think>" in text and "<think>" not in text:  # some models open the tag implicitly
        head, _, tail = text.partition("</think>")
        return tail.lstrip(), head.strip()
    thoughts = []
    while True:
        i = text.find("<think>")
        if i < 0:
            break
        j = text.find("</think>", i)
        if j < 0:  # still thinking
            thoughts.append(text[i + 7:])
            text = text[:i]
            break
        thoughts.append(text[i + 7:j])
        text = text[:i] + text[j + 8:]
    return text.lstrip(), "\n".join(t.strip() for t in thoughts if t.strip())


def reply_stats(chunk):
    n, ns = chunk.get("eval_count"), chunk.get("eval_duration")
    if not n or not ns:
        return None
    secs = ns / 1e9
    return f"{n / secs:.1f} tok/s  |  {n} tokens  |  {secs:.1f}s"


def copy_text(app, text: str) -> str:
    """Copy to the system clipboard. Returns which method worked."""
    for cmd in (["wl-copy"], ["xclip", "-selection", "clipboard"], ["xsel", "--clipboard", "--input"]):
        if shutil.which(cmd[0]):
            try:
                subprocess.run(cmd, input=text.encode(), stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL, timeout=3, check=True)
                return cmd[0]
            except (OSError, subprocess.SubprocessError):
                continue
    app.copy_to_clipboard(text)  # terminal clipboard (OSC 52)
    return "terminal"


def gather_status() -> dict:
    info = {"running": False, "loaded": [], "installed": [], "error": ""}
    try:
        for m in ollama.ps()["models"]:
            size, vram = m.get("size") or 0, m.get("size_vram") or 0
            exp, secs = m.get("expires_at"), None
            if isinstance(exp, str):
                try:
                    exp = datetime.fromisoformat(exp.replace("Z", "+00:00"))
                except ValueError:
                    exp = None
            if exp is not None and hasattr(exp, "timestamp"):
                secs = exp.timestamp() - time.time()
            info["loaded"].append({
                "name": m.get("model") or m.get("name"), "size": size / 1e9,
                "gpu": 100 * vram / size if size else 0, "secs": secs,
            })
        info["running"] = True
        info["installed"] = installed_models()
    except Exception as e:
        info["error"] = str(e)
    return info


# (id, hotkey, title, description)
MENU_ITEMS = [
    ("chat", "1", "NEW CHAT", "start a conversation"),
    ("resume", "2", "RESUME CHAT", "pick up where you left off"),
    ("model", "3", "SWITCH MODEL", "pick from your installed models"),
    ("manager", "4", "MANAGE MODELS", "download new models, delete old ones"),
    ("settings", "5", "MODEL SETTINGS", "temperature, context length and more"),
    ("prompt", "6", "SYSTEM PROMPTS", "switch or edit how ALPINE talks"),
    ("status", "7", "STATUS", "is Ollama running, and is it on the GPU"),
    ("theme", "8", "THEME", "change ALPINE's colors"),
    ("compare", "9", "COMPARE MODELS", "one prompt, two models, side by side"),
    ("quit", "q", "QUIT", f"close {AI_NAME}"),
]
COMPACT_BELOW = 40  # terminals shorter than this get the compact menu when the style is "auto"


def menu_option(key: str, hotkey: str, title: str, subtitle: str, compact: bool = False) -> Option:
    t = Text()
    t.append(f"  [{hotkey}]  ", style=f"bold {AURORA}")
    if compact:
        t.append(f"▸ {title:<16}", style="bold")
        t.append(subtitle, style=SUB)
    else:
        t.append(f"▸ {title}", style="bold")
        t.append(f"\n         {subtitle}", style=SUB)
    return Option(t, id=key)


class Menu(Screen):
    BINDINGS = [Binding(k, f"choose('{i}')", title.title(), show=(i == "quit")) for i, k, title, _ in MENU_ITEMS] + [
        Binding("c", "coding", "Coding mode"),
        Binding("a", "animations", "Animations"),
        Binding("v", "menu_style", "Menu size"),
        Binding("d", "detail", "Logo detail"),
    ]

    def __init__(self) -> None:
        super().__init__()
        self.snow = Snow()   # one snowfall for the whole screen
        self.grid = {}       # this frame's flakes: {row: {column: (char, color)}}
        self.frame = 0
        self.animated = False
        self.timer = None
        self.scale = 1

    def compose(self) -> ComposeResult:
        yield SnowArea(id="header")
        with Horizontal(id="mid"):
            yield SnowArea(id="snow-left")
            with Vertical(id="mid-col"):
                yield OptionList(id="menu")
                yield SnowArea(id="bed")
            yield SnowArea(id="snow-right")
        yield Footer()

    def on_mount(self) -> None:
        self.query_one("#menu", OptionList).focus()

    def compact(self) -> bool:
        style = self.app.prefs.get("menu_style", "auto")
        return style == "compact" or (style == "auto" and self.app.size.height < COMPACT_BELOW)

    def status_cells(self) -> list:
        mode = "coding" if self.app.coding_mode else "chat"
        prompt = CODING_PROMPT if self.app.coding_mode else self.app.prompt_name
        fixed = len("model  ") + len("      prompt  ") + len(prompt) + len("      mode  ") + len(mode)
        room = max(12, self.app.size.width - fixed - 4)
        model = self.app.model
        if len(model) > room:  # a long model name is shortened from the left so the line fits
            model = "\u2026" + model[-(room - 1):]
        pieces = [("model  ", DIM), (model, f"bold {AURORA}"), ("      prompt  ", DIM), (prompt, f"bold {AURORA}"),
                  ("      mode  ", DIM), (mode, f"bold {AURORA}")]
        return [(ch, st, None) for part, st in pieces for ch in part]

    def header_rows(self, compact: bool) -> list:
        def line(*pieces) -> list:
            return [(ch, st, None) for part, st in pieces for ch in part]
        status = self.status_cells()
        if compact:
            return [[], line(("\u25b2 ", f"bold {GRADIENT[2]}"), (AI_NAME, f"bold {ICE}")), status, []]
        rows = [[]]
        detail = self.app.prefs.get("banner_detail", "fine")
        rows += [[(c[0], cell_style(c), c) if c else (" ", None, None) for c in r]
                 for r in banner_cells(self.scale, detail)]
        return rows + [[], line((TAGLINE, DIM)), [], status]

    def paint_all(self) -> None:
        for area in self.query(SnowArea):
            area.paint()

    def refresh_view(self) -> None:
        """Repaint everything that bakes in colors or depends on the layout."""
        compact = self.compact()
        self.set_class(compact, "compact")
        self.scale = pick_scale(self.app.size.width, self.app.size.height, self.app.prefs.get("banner_scale", "auto"))
        self.app.refresh_css(animate=False)
        rows = self.header_rows(compact)
        header = self.query_one("#header", SnowArea)
        header.styles.height = len(rows)
        header.set_rows(rows)
        menu = self.query_one("#menu", OptionList)
        keep = menu.highlighted or 0
        menu.clear_options()
        menu.add_options([menu_option(*item, compact) for item in MENU_ITEMS])
        menu.highlighted = keep
        menu.refresh(layout=True)  # an auto-height list otherwise keeps its old height until the next resize
        self.call_after_refresh(menu.refresh, layout=True)
        self.paint_all()

    def start_animation(self) -> None:
        self.animated = bool(self.app.prefs.get("animations", True))
        if self.animated:
            self.snow.resize(self.size.width, self.size.height)
            self.grid = self.snow.cells()
            if self.timer is None:
                self.timer = self.set_interval(0.1, self.step)
        else:
            self.stop_animation()
            self.snow.clear()
            self.grid = {}
        self.paint_all()

    def stop_animation(self) -> None:
        if self.timer is not None:
            self.timer.stop()
            self.timer = None

    def step(self) -> None:
        self.frame += 1
        self.snow.resize(self.size.width, self.size.height)
        self.snow.step()
        self.grid = self.snow.cells()
        self.paint_all()

    def on_screen_resume(self) -> None:
        self.refresh_view()
        self.start_animation()

    def on_screen_suspend(self) -> None:
        self.stop_animation()

    def on_resize(self, event) -> None:
        try:
            if (self.compact() != self.has_class("compact") or self.scale != pick_scale(
                    self.app.size.width, self.app.size.height, self.app.prefs.get("banner_scale", "auto"))):
                self.refresh_view()
            else:
                self.query_one("#header", SnowArea).set_rows(self.header_rows(self.compact()))  # re-fit the status line
            if self.animated:
                self.snow.resize(self.size.width, self.size.height)
        except Exception:
            pass  # not fully built yet

    def action_animations(self) -> None:
        self.app.prefs["animations"] = not self.app.prefs.get("animations", True)
        save_prefs(self.app.prefs)
        self.start_animation()
        self.notify("Animations on." if self.app.prefs["animations"] else "Animations off.")

    def action_menu_style(self) -> None:
        order = ["auto", "full", "compact"]
        cur = self.app.prefs.get("menu_style", "auto")
        nxt = order[(order.index(cur) + 1) % 3] if cur in order else "auto"
        self.app.prefs["menu_style"] = nxt
        save_prefs(self.app.prefs)
        self.refresh_view()
        self.notify({"auto": "Menu size: automatic (compact on short terminals).",
                     "full": "Menu size: always full.", "compact": "Menu size: always compact."}[nxt])

    def action_detail(self) -> None:
        cur = self.app.prefs.get("banner_detail", "fine")
        nxt = DETAIL_ORDER[(DETAIL_ORDER.index(cur) + 1) % len(DETAIL_ORDER)] if cur in DETAIL_ORDER else "fine"
        self.app.prefs["banner_detail"] = nxt
        save_prefs(self.app.prefs)
        self.refresh_view()
        self.notify({
            "fine": "Logo detail: fine (2x2 per character).",
            "finest": "Logo detail: finest (2x3 per character). If the logo shows boxes or question marks, "
                      "your terminal can't draw these characters: press d again.",
            "smooth": "Logo detail: smooth (half blocks, works everywhere).",
        }[nxt], timeout=8 if nxt == "finest" else 4)

    def action_coding(self) -> None:
        self.notify(self.app.toggle_coding_mode())
        self.refresh_view()

    def action_choose(self, choice: str) -> None:
        screens = {"chat": Chat, "resume": ChatList, "model": ModelPicker, "manager": ModelManager,
                   "settings": SettingsEditor, "prompt": PromptPresets, "status": StatusScreen,
                   "theme": ThemePicker, "compare": CompareScreen}
        if choice in screens:
            self.app.push_screen(screens[choice]())
        elif choice == "quit":
            self.app.exit()

    def on_option_list_option_selected(self, event: OptionList.OptionSelected) -> None:
        self.action_choose(event.option.id)


class ModelPicker(Screen):
    BINDINGS = [("escape", "app.pop_screen", "Back")]

    def compose(self) -> ComposeResult:
        self.models = installed_models()
        yield Static(f"\u25b2 {AI_NAME} // SELECT MODEL", classes="titlebar")
        with Center():
            yield Static(
                f"{len(self.models)} installed   |   \u2191\u2193 browse   |   enter select   |   esc back",
                id="picker-hint",
            )
        with Center(id="models-wrap"):
            if self.models:
                yield OptionList(*[self.model_option(m) for m in self.models], id="models")
            else:
                yield OptionList(
                    Option("\n  no models found. Is Ollama running?\n", disabled=True), id="models"
                )
        yield Footer()

    def model_option(self, m: dict) -> Option:
        t = Text()
        t.append("\n  ")
        t.append(m["name"], style="bold")
        if m["name"] == self.app.model:
            t.append("   \u25cf ACTIVE", style=f"bold {AURORA}")
        size = f"{m['size']:.1f} GB" if m["size"] else ""
        detail = "  |  ".join(x for x in (m["params"], m["quant"], size) if x)
        t.append(f"\n  {detail}", style=SUB)
        return Option(t, id=m["name"])

    def on_mount(self) -> None:
        picker = self.query_one(OptionList)
        picker.focus()
        for i, m in enumerate(self.models):
            if m["name"] == self.app.model:
                picker.highlighted = i

    def on_option_list_option_selected(self, event: OptionList.OptionSelected) -> None:
        if event.option.id:
            self.app.model = event.option.id
            save_model(event.option.id)
            self.app.pop_screen()


class PromptPresets(Screen):
    BINDINGS = [
        ("escape", "back", "Back"),
        ("e", "edit", "Edit"),
        ("n", "new", "New"),
        ("d", "delete", "Delete"),
    ]

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // SYSTEM PROMPTS", classes="titlebar")
        with Center():
            yield Static("enter use   |   e edit   |   n new   |   d delete   |   esc back", id="picker-hint")
        with Center():
            yield Input(placeholder="name for the new prompt   (enter to create, esc to cancel)", id="pull-name")
        with Center(id="models-wrap"):
            yield OptionList(id="models")
        yield Footer()

    def on_mount(self) -> None:
        self.pending_delete = None
        self.reload()
        self.query_one("#models").focus()

    def on_screen_resume(self) -> None:
        self.reload()

    def reload(self) -> None:
        picker = self.query_one("#models", OptionList)
        keep = picker.highlighted or 0
        self.names = list_presets()
        picker.clear_options()
        if not self.names:
            picker.add_option(Option("\n  no prompts yet. Press n to create one.\n", disabled=True))
            return
        for n in self.names:
            lines = (read_preset(n) or "").strip().splitlines()
            preview = lines[0] if lines else "(empty: no system prompt is sent)"
            preview = preview if len(preview) <= 80 else preview[:79] + "\u2026"
            t = Text()
            t.append("\n  ")
            t.append(n, style="bold")
            if n == self.app.prompt_name:
                t.append("   \u25cf ACTIVE", style=f"bold {AURORA}")
            t.append(f"\n  {preview}", style=SUB)
            picker.add_option(Option(t, id=n))
        picker.highlighted = min(keep, len(self.names) - 1)

    def current(self):
        i = self.query_one("#models", OptionList).highlighted
        return self.names[i] if self.names and i is not None else None

    def on_option_list_option_highlighted(self, event) -> None:
        self.pending_delete = None

    def on_option_list_option_selected(self, event: OptionList.OptionSelected) -> None:
        name = self.names[event.option_index]
        self.app.prompt_name, self.app.system_prompt = name, set_active_prompt(name)
        self.notify(f"Now using the '{name}' prompt. It applies to your next new chat.")
        self.reload()

    def action_edit(self) -> None:
        name = self.current()
        if name:
            self.app.push_screen(PromptEditor(name))

    def action_new(self) -> None:
        box = self.query_one("#pull-name", Input)
        box.add_class("open")
        box.focus()

    def action_back(self) -> None:
        box = self.query_one("#pull-name", Input)
        if box.has_class("open"):
            box.remove_class("open")
            box.value = ""
            self.query_one("#models").focus()
        else:
            self.app.pop_screen()

    def on_input_submitted(self, event: Input.Submitted) -> None:
        name = slug(event.value)
        if not name:
            self.notify("Give the prompt a name (letters and numbers).", severity="error")
            return
        if name in self.names:
            self.notify(f"A prompt called '{name}' already exists.", severity="error")
            return
        try:
            write_preset(name, self.app.system_prompt)  # start from a copy of the active prompt
        except OSError as e:
            self.notify(f"Could not create it: {e}", severity="error")
            return
        self.action_back()
        self.reload()
        self.app.push_screen(PromptEditor(name))

    def action_delete(self) -> None:
        name = self.current()
        if not name:
            return
        if name == self.app.prompt_name:
            self.notify("That prompt is in use. Switch to another one before deleting it.", severity="warning")
            return
        if self.pending_delete != name:
            self.pending_delete = name
            self.notify(f"Press d again to delete '{name}'.", severity="warning")
            return
        delete_preset(name)
        self.pending_delete = None
        self.notify(f"Deleted '{name}'.")
        self.reload()


class PromptEditor(Screen):
    BINDINGS = [
        ("ctrl+s", "save", "Save"),
        ("ctrl+r", "reset", "Reset to built-in"),
        ("escape", "back", "Back"),
    ]

    def __init__(self, preset: str) -> None:
        super().__init__()
        self.preset = preset

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // PROMPT: {self.preset}", classes="titlebar")
        with Center():
            yield Static("", id="editor-status")
        with Center(id="editor-wrap"):
            yield TextArea(read_preset(self.preset) or "", id="editor", soft_wrap=True, show_line_numbers=False)
        yield Footer()

    def on_mount(self) -> None:
        self.saved = self.query_one(TextArea).text
        self.confirm_discard = False
        self.query_one(TextArea).focus()
        self.refresh_status()

    def dirty(self) -> bool:
        return self.query_one(TextArea).text != self.saved

    def refresh_status(self) -> None:
        if not hasattr(self, "saved"):
            return
        if self.dirty():
            msg = Text("\u25cf unsaved changes   (ctrl+s to save)", style="bold #ffd27f")
        elif self.preset == self.app.prompt_name:
            msg = Text("\u25cf saved   (this prompt is active; applies to your next new chat)", style=f"bold {AURORA}")
        else:
            msg = Text("\u25cf saved   (this prompt isn't active yet: pick it with enter in the list)", style=f"bold {AURORA}")
        self.query_one("#editor-status", Static).update(msg)

    def on_text_area_changed(self, event: TextArea.Changed) -> None:
        self.confirm_discard = False
        self.refresh_status()

    def store(self, text: str) -> bool:
        try:
            write_preset(self.preset, text)
        except OSError as e:
            self.notify(f"Could not save: {e}", severity="error")
            return False
        if self.preset == self.app.prompt_name:
            self.app.system_prompt = text
        self.saved = text
        self.refresh_status()
        return True

    def action_save(self) -> None:
        if self.store(self.query_one(TextArea).text):
            self.notify("Prompt saved.")

    def action_reset(self) -> None:
        if self.preset not in BUILTIN_PROMPTS:
            self.notify("Only the built-in prompts have a default to reset to.", severity="warning")
            return
        text = BUILTIN_PROMPTS[self.preset]
        self.query_one(TextArea).load_text(text)
        if self.store(text):
            self.notify("Reset to the built-in prompt.")

    def action_back(self) -> None:
        if self.dirty() and not self.confirm_discard:
            self.confirm_discard = True
            self.notify("Unsaved changes. Press esc again to discard, or ctrl+s to save.", severity="warning")
            return
        self.app.pop_screen()


class StatusScreen(Screen):
    BINDINGS = [("escape", "app.pop_screen", "Back"), ("u", "unload", "Unload models")]

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // STATUS", classes="titlebar")
        with Center():
            yield Static("checking Ollama...", id="status-body")
        yield Footer()

    def on_mount(self) -> None:
        self.poll()
        self.set_interval(2, self.poll)

    @work(thread=True, exclusive=True, group="poll")
    def poll(self) -> None:
        self.app.call_from_thread(self.paint, gather_status())

    def paint(self, info: dict) -> None:
        t = Text()
        if info["running"]:
            t.append("\u25cf Ollama is running\n\n", style=f"bold {AURORA}")
        else:
            t.append("\u25cf Ollama is not running\n", style="bold #ff9f9f")
            t.append("  start it with: sudo systemctl start ollama\n\n", style=SUB)
        inst = info["installed"]
        t.append("installed   ", style=DIM)
        t.append(f"{len(inst)} models  |  {sum(m['size'] for m in inst):.1f} GB on disk\n")
        t.append("using       ", style=DIM)
        t.append(f"{self.app.model}\n\n", style=f"bold {ICE}")
        t.append("loaded in memory\n", style=f"bold {ICE}")
        if not info["loaded"]:
            t.append("  nothing right now. A model loads when you send a message.\n", style=SUB)
        for m in info["loaded"]:
            t.append(f"\n  {m['name']}\n", style="bold")
            on_gpu = m["gpu"] >= 99.5
            where = "100% GPU" if on_gpu else f"{m['gpu']:.0f}% GPU / {100 - m['gpu']:.0f}% CPU"
            t.append(f"  {m['size']:.1f} GB  |  ", style=SUB)
            t.append(where, style=f"bold {AURORA}" if on_gpu else "bold #ffd27f")
            secs = m["secs"]
            if secs is not None:
                t.append("  |  ", style=SUB)
                t.append("stays loaded" if secs > 86400 else f"unloads in {int(max(secs, 0) // 60)}m {int(max(secs, 0) % 60)}s", style=SUB)
            t.append("\n")
            if not on_gpu:
                t.append("  Part of this model is on the CPU, which is much slower. Lower the context\n"
                         "  length in Model Settings, or pick a smaller model.\n", style="#ffd27f")
        if info["error"]:
            t.append(f"\n{info['error']}\n", style=DIM)
        try:
            self.query_one("#status-body", Static).update(t)
        except Exception:
            pass  # screen already closed

    def action_unload(self) -> None:
        self.do_unload()

    @work(thread=True, group="unload")
    def do_unload(self) -> None:
        try:
            names = [m.get("model") or m.get("name") for m in ollama.ps()["models"]]
            for n in names:
                ollama.generate(model=n, prompt="", keep_alive=0)
            msg, sev = (f"Unloaded {len(names)} model(s) from memory." if names else "Nothing is loaded."), "information"
        except Exception as e:
            msg, sev = f"Could not unload: {e}", "error"
        self.app.call_from_thread(self.notify, msg, severity=sev)
        self.poll()


class ThemePicker(Screen):
    BINDINGS = [("escape", "app.pop_screen", "Back")]

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // THEME", classes="titlebar")
        with Center():
            yield Static("enter apply   |   esc back", id="picker-hint")
        with Center(id="models-wrap"):
            yield OptionList(id="models")
        yield Footer()

    def on_mount(self) -> None:
        self.reload()
        picker = self.query_one("#models", OptionList)
        picker.focus()
        picker.highlighted = list(THEMES).index(self.app.alpine_theme)

    def reload(self) -> None:
        picker = self.query_one("#models", OptionList)
        keep = picker.highlighted or 0
        picker.clear_options()
        for name, th in THEMES.items():
            t = Text()
            t.append("\n  ")
            t.append(name, style="bold")
            if name == self.app.alpine_theme:
                t.append("   \u25cf ACTIVE", style=f"bold {AURORA}")
            t.append("\n  ")
            for key in ("deep", "hi", "ice", "aurora", "snow"):
                t.append("\u2588\u2588\u2588 ", style=th[key])
            t.append(f" {th['desc']}", style=SUB)
            picker.add_option(Option(t, id=name))
        picker.highlighted = keep

    def on_option_list_option_selected(self, event: OptionList.OptionSelected) -> None:
        self.app.set_theme(event.option.id)
        self.reload()
        self.notify(f"Theme: {event.option.id}")


def describe_model(m: dict, active: bool, coding: bool = False) -> Option:
    t = Text()
    t.append("\n  ")
    t.append(m["name"], style="bold")
    if active:
        t.append("   \u25cf ACTIVE", style=f"bold {AURORA}")
    if coding:
        t.append("   \u25c6 CODING MODEL", style=f"bold {ICE}")
    size = f"{m['size']:.1f} GB" if m["size"] else ""
    t.append("\n  " + "  |  ".join(x for x in (m["params"], m["quant"], size) if x), style=SUB)
    return Option(t, id=m["name"])


class ModelManager(Screen):
    BINDINGS = [
        ("escape", "back", "Back"),
        ("n", "new", "Download new"),
        ("d", "delete", "Delete"),
        ("c", "coding", "Coding model"),
    ]

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // MODEL MANAGER", classes="titlebar")
        with Center():
            yield Static("", id="picker-hint")
        with Center():
            yield Input(
                placeholder="model name, e.g. llama3.2:3b or hf.co/user/repo:Q4_K_M   (enter to download, esc to cancel)",
                id="pull-name",
            )
        with Center(id="models-wrap"):
            yield OptionList(id="models")
        yield Footer()

    def on_mount(self) -> None:
        self.pending_delete = None
        self.reload()
        self.query_one("#models").focus()

    def on_screen_resume(self) -> None:
        self.reload()

    def reload(self) -> None:
        picker = self.query_one("#models", OptionList)
        keep = picker.highlighted or 0
        self.models = installed_models()
        picker.clear_options()
        total = sum(m["size"] for m in self.models)
        self.query_one("#picker-hint", Static).update(
            f"{len(self.models)} installed | {total:.1f} GB | enter use | n download | d delete | c coding model | esc back"
        )
        if not self.models:
            picker.add_option(Option("\n  no models installed. Press n to download one.\n", disabled=True))
            return
        for m in self.models:
            picker.add_option(describe_model(m, m["name"] == self.app.model, m["name"] == self.app.prefs.get("coding_model")))
        picker.highlighted = min(keep, len(self.models) - 1)
        target = self.app.just_pulled
        if target:
            self.app.just_pulled = None
            for i, m in enumerate(self.models):
                if m["name"] in (target, f"{target}:latest"):
                    picker.highlighted = i

    def current(self):
        i = self.query_one("#models", OptionList).highlighted
        return self.models[i] if self.models and i is not None else None

    def on_option_list_option_highlighted(self, event) -> None:
        self.pending_delete = None

    def on_option_list_option_selected(self, event: OptionList.OptionSelected) -> None:
        name = self.models[event.option_index]["name"]
        self.app.model = name
        save_model(name)
        self.notify(f"Now using {name}.")
        self.reload()

    def action_coding(self) -> None:
        m = self.current()
        if m:
            self.app.prefs["coding_model"] = m["name"]
            save_prefs(self.app.prefs)
            self.notify(f"{m['name']} is now your coding model. Coding mode switches to it.")
            self.reload()

    def action_new(self) -> None:
        box = self.query_one("#pull-name", Input)
        box.add_class("open")
        box.focus()

    def action_back(self) -> None:
        box = self.query_one("#pull-name", Input)
        if box.has_class("open"):
            box.remove_class("open")
            box.value = ""
            self.query_one("#models").focus()
        else:
            self.app.pop_screen()

    def on_input_submitted(self, event: Input.Submitted) -> None:
        name = event.value.strip()
        if not name:
            return
        if " " in name:
            self.notify("Model names can't contain spaces.", severity="error")
            return
        self.action_back()
        self.app.push_screen(Downloader(name))

    def action_delete(self) -> None:
        m = self.current()
        if not m:
            return
        if self.pending_delete != m["name"]:
            self.pending_delete = m["name"]
            self.notify(f"Press d again to delete {m['name']} ({m['size']:.1f} GB).", severity="warning")
            return
        try:
            ollama.delete(m["name"])
        except Exception as e:
            self.notify(f"Could not delete: {e}", severity="error")
            return
        self.pending_delete = None
        note = ""
        if m["name"] == self.app.model:
            left = [x["name"] for x in installed_models()]
            self.app.model = left[0] if left else DEFAULT_MODEL
            note = f" Switched to {self.app.model}."
        self.notify(f"Deleted {m['name']}.{note}")
        self.reload()


class Downloader(Screen):
    BINDINGS = [("escape", "cancel", "Cancel")]

    def __init__(self, name: str) -> None:
        super().__init__()
        self.model_name = name
        self.cancelled = False
        self.done = False

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // DOWNLOADING", classes="titlebar")
        with Center():
            yield Static(Text(self.model_name, style=f"bold {AURORA}"), id="dl-name")
        with Center():
            yield ProgressBar(total=None, id="dl-bar")
        with Center():
            yield Static("connecting to Ollama...", id="dl-status")
        yield Footer()

    def on_mount(self) -> None:
        self.run_pull()

    @work(thread=True, exclusive=True)
    def run_pull(self) -> None:
        last_t, last_done, last_total, speed = time.monotonic(), 0, None, None
        try:
            for p in ollama.pull(self.model_name, stream=True):
                if self.cancelled:
                    return
                status, total, done = p.get("status") or "", p.get("total"), p.get("completed") or 0
                now = time.monotonic()
                if total != last_total:
                    last_t, last_done, last_total, speed = now, done, total, None
                elif now - last_t >= 0.5:
                    inst = (done - last_done) / (now - last_t)
                    speed = inst if speed is None else 0.7 * speed + 0.3 * inst
                    last_t, last_done = now, done
                self.app.call_from_thread(self.show_progress, status, done, total, speed)
        except Exception as e:
            self.app.call_from_thread(self.fail, str(e))
            return
        if not self.cancelled:
            self.app.call_from_thread(self.finish)

    def show_progress(self, status: str, done: int, total, speed) -> None:
        if self.cancelled:
            return
        bar = self.query_one("#dl-bar", ProgressBar)
        if total:
            bar.update(total=total, progress=done)
            line = f"{status}   {done / 1e9:.2f} / {total / 1e9:.2f} GB"
            if speed:
                line += f"   {speed / 1e6:.1f} MB/s"
        else:
            bar.update(total=None)
            line = status
        self.query_one("#dl-status", Static).update(line)

    def fail(self, message: str) -> None:
        self.done = True
        self.query_one("#dl-status", Static).update(Text(f"failed: {message}\n\npress esc to go back", style="#ff9f9f"))

    def finish(self) -> None:
        self.done = True
        self.app.just_pulled = self.model_name
        self.notify(f"Downloaded {self.model_name}. Press enter on it to use it.")
        self.app.pop_screen()

    def action_cancel(self) -> None:
        if not self.done:
            self.cancelled = True
            self.notify("Download cancelled. It picks up where it stopped if you start it again.")
        self.app.pop_screen()


# When a text file is attached, this note is added (invisibly) to the system prompt so the
# model answers edit requests with the whole updated file in a form ALPINE can review.
EDIT_NOTE = (
    "When the user asks you to change, fix or rewrite an attached file, reply with the COMPLETE updated file "
    "inside one fenced code block, with a line 'FILE: <file name>' directly above the block. Always include "
    "the whole file, never placeholders like 'rest unchanged'. Keep any explanation short and outside the "
    "code block. If the user only asks a question about a file, just answer it and do not output the file."
)
FENCE_RE = re.compile(r"```[^\n]*\n(.*?)\n?```", re.S)
PLACEHOLDER_RE = re.compile(
    r"(?i)\b(rest of (the )?(file|code)|remaining (code|file)|unchanged|same as (before|above)|existing code)\b"
)


def extract_edits(answer: str, names: list, all_names: list = None) -> dict:
    """Find updated files in a reply. names = files that can be edited, all_names = every attached file."""
    all_names = names if all_names is None else all_names
    blocks = list(FENCE_RE.finditer(answer))
    edits = {}
    for m in blocks:
        lines = answer[:m.start()].rstrip().splitlines()
        hint = lines[-1] if lines else ""
        target = next((n for n in names if re.search(r"(?<![\w.-])" + re.escape(n) + r"(?![\w-])", hint)), None)
        if (target is None and len(all_names) == 1 and len(names) == 1 and len(blocks) == 1
                and not re.search(r"(?i)\bFILE:", hint)):
            target = names[0]  # only one file attached, one code block, no label saying otherwise
        if target:
            edits[target] = m.group(1)
    return edits


def edit_warnings(old: str, new: str, known) -> list:
    warns = []
    if known is not None and old != known:
        warns.append("This file changed on disk since you attached it. Applying will overwrite those changes.")
    ol, nl = old.splitlines(), new.splitlines()
    if len(ol) > 10 and len(nl) < 0.6 * len(ol):
        warns.append(f"The proposed file is much shorter than the original ({100 * len(nl) // len(ol)}% of its lines). "
                     "The AI may have returned only part of it.")
    seen = set(ol)
    fake = [l.strip() for l in nl if l not in seen and PLACEHOLDER_RE.search(l)]
    if fake:
        warns.append(f"Some new lines look like placeholders (for example {fake[0][:60]!r}). They would be written into your file.")
    return warns


def apply_edit(path: Path, new: str) -> Path:
    """Write the new text, keeping the file's line endings and final newline. Returns the backup's path."""
    old_bytes = path.read_bytes()
    old = old_bytes.decode("utf-8")
    BACKUP_DIR.mkdir(parents=True, exist_ok=True)
    backup = BACKUP_DIR / f"{datetime.now():%Y%m%d-%H%M%S-%f}-{path.name}"
    backup.write_bytes(old_bytes)
    nl = "\r\n" if "\r\n" in old else "\n"
    text = new.replace("\r\n", "\n")
    if old.endswith("\n") and not text.endswith("\n"):
        text += "\n"
    path.write_bytes(text.replace("\n", nl).encode("utf-8"))
    return backup


class DiffScreen(Screen):
    BINDINGS = [("y", "apply", "Apply"), ("n", "reject", "Reject"), ("escape", "reject", "Reject")]

    def __init__(self, file_name: str, info: dict, new: str) -> None:
        super().__init__()
        self.file_name, self.info, self.new = file_name, info, new
        self.path = Path(info["path"])
        self.can_apply = True

    def compose(self) -> ComposeResult:
        try:
            old = self.path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            old = None
        summary, body = Text(), Text()
        summary.append(str(self.path) + "\n", style=SUB)
        new = self.new.replace("\r\n", "\n")
        if old is None:
            self.can_apply = False
            summary.append("Can't read that file any more, so there's nothing to apply the edit to.", style="bold #ff9f9f")
        elif old.rstrip("\n") == new.rstrip("\n"):
            self.can_apply = False
            summary.append("No changes: the AI's version is identical to the file.", style=f"bold {AURORA}")
        else:
            diff = list(difflib.unified_diff(old.splitlines(), new.splitlines(),
                                             fromfile=f"{self.file_name} (now)", tofile=f"{self.file_name} (proposed)",
                                             lineterm="", n=3))
            added = sum(1 for l in diff if l.startswith("+") and not l.startswith("+++"))
            removed = sum(1 for l in diff if l.startswith("-") and not l.startswith("---"))
            summary.append(f"+{added} lines  ", style=f"bold {AURORA}")
            summary.append(f"-{removed} lines", style="bold #ff9f9f")
            summary.append("     y applies it (a backup is kept)   n rejects it", style=DIM)
            for w in edit_warnings(old, new, self.info.get("known")):
                summary.append("\n! " + w, style="bold #ffd27f")
            for line in diff:
                if line.startswith(("---", "+++")):
                    style = DIM
                elif line.startswith("+"):
                    style = AURORA
                elif line.startswith("-"):
                    style = "#ff9f9f"
                elif line.startswith("@@"):
                    style = ICE
                else:
                    style = SNOW
                body.append(line + "\n", style=style)
        yield Static(f"\u25b2 {AI_NAME} // REVIEW EDIT: {self.file_name}", classes="titlebar")
        with Center():
            yield Static(summary, id="diff-summary")
        with Center(id="diff-wrap"):
            with VerticalScroll(id="diff-box"):
                yield Static(body, id="diff-text")
        yield Footer()

    def action_apply(self) -> None:
        if not self.can_apply:
            self.notify("There's nothing to apply.", severity="warning")
            self.dismiss(None)
            return
        try:
            backup = apply_edit(self.path, self.new)
        except (OSError, UnicodeError) as e:
            self.notify(f"Could not write the file: {e}", severity="error")
            return
        self.dismiss(str(backup))

    def action_reject(self) -> None:
        self.dismiss(None)


def pretty_key(k: str) -> str:
    names = {"escape": "Esc", "slash": "/", "enter": "Enter"}
    return "+".join(names.get(p, p.capitalize() if len(p) > 2 else p.upper()) for p in k.split("+"))


def _slash_help() -> str:
    return "\n".join(v if v.startswith("/") else f"/{k}: {v}" for k, v in SLASH.items())


HELP_TIPS = {
    "Menu": "Press the number or letter next to an entry to open it.\n"
            "c turns coding mode on or off, a turns the animations on or off, v switches the menu between "
            "full and compact.\nEverything ALPINE remembers lives in ~/.config/alpine/.",
    "Chat": "Commands you can type in the message box:\n" + _slash_help() + "\n\n"
            "Esc stops a reply that is being written; Esc again goes back to the menu.\n"
            "Dropping a file onto the terminal pastes its path, and /attach then adds it.",
    "ChatList": "/ filters chats by title or content (Esc clears the filter). r renames the highlighted chat.",
    "SettingsEditor": "Ctrl+T switches between settings every model shares and settings for just the current "
                      "model. A model's own settings are used instead of the shared ones.",
    "ModelManager": "c marks the highlighted model as your coding model, used when coding mode is on.",
    "StatusScreen": "u unloads models from memory to free your VRAM.",
    "CompareScreen": "Pick two models, type one prompt and press enter. They run one after the other, "
                     "so each gets your whole graphics card.",
}


class HelpScreen(Screen):
    BINDINGS = [("escape", "close", "Close"), ("f1", "close", "Close")]

    def __init__(self, help_title: str, rows: list, tips: str) -> None:
        super().__init__()
        self.help_title, self.rows, self.tips = help_title, rows, tips

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // HELP: {self.help_title}", classes="titlebar")
        with Center(id="help-wrap"):
            with VerticalScroll(id="help-box"):
                yield Static(self.build(), id="help-text")
        yield Footer()

    def build(self) -> Text:
        t = Text()
        t.append("Shortcuts on this screen\n\n", style=f"bold {ICE}")
        width = max((len(k) for k, _ in self.rows), default=6) + 3
        for key, desc in self.rows:
            t.append(f"  {key:<{width}}", style=f"bold {AURORA}")
            t.append(desc + "\n", style=SNOW)
        if self.tips:
            t.append("\n" + self.tips + "\n", style=SNOW)
        return t

    def action_close(self) -> None:
        self.app.pop_screen()


class FileTree(DirectoryTree):
    def filter_paths(self, paths):
        return [p for p in paths if not p.name.startswith(".")]


class FilePicker(Screen):
    BINDINGS = [("escape", "cancel", "Cancel")]

    def compose(self) -> ComposeResult:
        start = Path(self.app.prefs.get("last_dir") or Path.home())
        if not start.is_dir():
            start = Path.home()
        yield Static(f"\u25b2 {AI_NAME} // ATTACH A FILE", classes="titlebar")
        with Center():
            yield Static("enter on a file attaches it   |   tab to paste a path instead   |   esc cancel", id="picker-hint")
        with Center():
            yield Input(placeholder="or paste / drop a path here and press enter", id="path-box")
        with Center(id="tree-wrap"):
            yield FileTree(start, id="tree")
        yield Footer()

    def on_mount(self) -> None:
        self.query_one("#tree").focus()

    def on_directory_tree_file_selected(self, event) -> None:
        event.stop()
        self.dismiss(str(event.path))

    def on_input_submitted(self, event: Input.Submitted) -> None:
        event.stop()
        if event.value.strip():
            self.dismiss(event.value.strip())

    def action_cancel(self) -> None:
        self.dismiss(None)


class ChatList(Screen):
    BINDINGS = [
        ("escape", "back", "Back"),
        ("slash", "search", "Search"),
        ("r", "rename", "Rename"),
        ("d", "delete", "Delete"),
        ("x", "export", "Export"),
    ]

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // SAVED CHATS", classes="titlebar")
        with Center():
            yield Static("", id="picker-hint")
        with Center():
            yield Input(placeholder="", id="pull-name")
        with Center(id="models-wrap"):
            yield OptionList(id="models")
        yield Footer()

    def on_mount(self) -> None:
        self.pending_delete = None
        self.filter = ""
        self.mode = None            # "search" or "rename" while the box above the list is open
        self.rename_target = None
        self.chats = []
        self.reload()
        self.query_one("#models").focus()

    def on_screen_resume(self) -> None:
        self.reload()

    def matches(self, chat: dict) -> bool:
        q = self.filter
        if not q:
            return True
        if q in chat.get("title", "").lower():
            return True
        return any(q in (m.get("content") or "").lower() for m in chat["messages"] if m["role"] != "system")

    def reload(self) -> None:
        picker = self.query_one("#models", OptionList)
        keep = picker.highlighted or 0
        self.chats = [c for c in list_chats() if self.matches(c)]
        picker.clear_options()
        hint = "enter open | / search | r rename | d delete | x export | esc back"
        if self.filter:
            hint = f"showing chats matching '{self.filter}' | " + hint
        self.query_one("#picker-hint", Static).update(hint)
        if not self.chats:
            msg = f"no chats match '{self.filter}'." if self.filter else "no saved chats yet. Start one from the menu."
            picker.add_option(Option(f"\n  {msg}\n", disabled=True))
            return
        for c in self.chats:
            n = sum(1 for m in c["messages"] if m["role"] != "system")
            t = Text()
            t.append("\n  ")
            t.append(c.get("title", "untitled"), style="bold")
            t.append(f"\n  {c.get('model', '?')}  |  {n} messages  |  {c.get('updated', '')[:16].replace('T', ' ')}", style=SUB)
            picker.add_option(Option(t, id=c["id"]))
        picker.highlighted = min(keep, len(self.chats) - 1)

    def current(self):
        i = self.query_one("#models", OptionList).highlighted
        return self.chats[i] if self.chats and i is not None else None

    def open_box(self, mode: str, placeholder: str, value: str) -> None:
        box = self.query_one("#pull-name", Input)
        self.mode = None            # ignore the change events from filling the box in
        box.placeholder, box.value = placeholder, value
        self.mode = mode
        box.add_class("open")
        box.focus()
        box.cursor_position = len(value)

    def close_box(self) -> None:
        box = self.query_one("#pull-name", Input)
        self.mode = None
        box.remove_class("open")
        box.value = ""
        self.query_one("#models").focus()

    def action_search(self) -> None:
        self.open_box("search", "type to filter chats by title or content (enter keeps the filter, esc clears it)", self.filter)

    def action_rename(self) -> None:
        c = self.current()
        if c:
            self.rename_target = c
            self.open_box("rename", "new name for this chat (enter saves, esc cancels)", c.get("title", ""))

    def action_back(self) -> None:
        if self.mode == "search":
            self.filter = ""
            self.close_box()
            self.reload()
        elif self.mode == "rename":
            self.close_box()
        elif self.filter:
            self.filter = ""
            self.reload()
        else:
            self.app.pop_screen()

    def on_input_changed(self, event: Input.Changed) -> None:
        if self.mode == "search":
            self.filter = event.value.strip().lower()
            self.reload()

    def on_input_submitted(self, event: Input.Submitted) -> None:
        if self.mode == "rename":
            title = event.value.strip()[:80]
            if not title or not self.rename_target:
                self.notify("A chat needs a name.", severity="error")
                return
            self.rename_target["title"] = title
            try:
                write_chat(self.rename_target)
            except OSError as e:
                self.notify(f"Could not rename: {e}", severity="error")
                return
            self.close_box()
            self.reload()
            self.notify(f"Renamed to '{title}'.")
        elif self.mode == "search":
            self.mode = None
            self.query_one("#pull-name", Input).remove_class("open")
            self.query_one("#models").focus()

    def on_option_list_option_highlighted(self, event) -> None:
        self.pending_delete = None

    def on_option_list_option_selected(self, event: OptionList.OptionSelected) -> None:
        data = self.chats[event.option_index]
        installed = [m["name"] for m in installed_models()]
        if not installed or data.get("model") in installed:
            self.app.model = data.get("model", self.app.model)
        else:
            self.notify(f"{data.get('model')} isn't installed. Using {self.app.model}.", severity="warning")
        self.app.push_screen(Chat(data))

    def action_delete(self) -> None:
        c = self.current()
        if not c:
            return
        if self.pending_delete != c["id"]:
            self.pending_delete = c["id"]
            self.notify(f"Press d again to delete '{c['title']}'.", severity="warning")
            return
        delete_chat(c["id"])
        self.pending_delete = None
        self.notify("Chat deleted.")
        self.reload()

    def action_export(self) -> None:
        c = self.current()
        if c:
            try:
                self.notify(f"Exported to {export_chat(c)}")
            except OSError as e:
                self.notify(f"Could not export: {e}", severity="error")


class SettingsEditor(Screen):
    BINDINGS = [
        ("ctrl+s", "save", "Save"),
        ("ctrl+t", "scope", "All models / this model"),
        ("ctrl+r", "reset", "Reset"),
        ("escape", "back", "Back"),
    ]

    def __init__(self) -> None:
        super().__init__()
        self.scope = None  # None = the settings every model shares, or a model name = just that model

    def base(self) -> dict:
        if self.scope is None:
            return dict(self.app.settings)
        return {**self.app.settings, **self.app.model_settings.get(self.scope, {})}

    def compose(self) -> ComposeResult:
        yield Static(f"\u25b2 {AI_NAME} // MODEL SETTINGS", classes="titlebar")
        with Center():
            yield Static("", id="settings-status")
        with Center(id="settings-wrap"):
            with VerticalScroll(id="settings-box"):
                for key, label, hint, kind in SETTING_FIELDS:
                    yield Static(Text.assemble((label, f"bold {ICE}"), (f"\n{hint}", SUB)), classes="setting-label")
                    yield Input(str(self.base()[key]), type=kind, id=f"set-{key}")
        yield Footer()

    def values(self) -> dict:
        return {k: self.query_one(f"#set-{k}", Input).value.strip() for k, *_ in SETTING_FIELDS}

    def on_mount(self) -> None:
        self.saved = self.values()
        self.confirm_discard = False
        self.query_one(Input).focus()
        self.refresh_status()

    def dirty(self) -> bool:
        return self.values() != self.saved

    def refresh_status(self) -> None:
        if not hasattr(self, "saved"):
            return
        who = "ALL MODELS" if self.scope is None else f"ONLY {self.scope}"
        if self.dirty():
            msg = Text(f"\u25cf unsaved changes (ctrl+s to save)   |   editing: {who}", style="bold #ffd27f")
        else:
            other = self.app.model if self.scope is None else "all models"
            msg = Text(f"\u25cf saved   |   editing: {who}   |   ctrl+t switches to {other}", style=f"bold {AURORA}")
        self.query_one("#settings-status", Static).update(msg)

    def on_input_changed(self, event: Input.Changed) -> None:
        self.confirm_discard = False
        self.refresh_status()

    def set_values(self, settings: dict) -> None:
        shown = {k: str(v) for k, v in settings.items()}
        self.saved = shown
        for k, v in shown.items():
            self.query_one(f"#set-{k}", Input).value = v
        self.refresh_status()

    def action_scope(self) -> None:
        if self.dirty():
            self.notify("Save (ctrl+s) or discard your changes before switching.", severity="warning")
            return
        self.scope = self.app.model if self.scope is None else None
        self.set_values(self.base())
        self.notify("Now editing the settings for every model." if self.scope is None
                    else f"Now editing settings for {self.scope} only. It ignores the shared ones.")

    def action_save(self) -> None:
        parsed, error = parse_settings(self.values())
        if parsed is None:
            self.notify(error, severity="error")
            return
        if self.scope is None:
            try:
                save_settings(parsed)
            except OSError as e:
                self.notify(f"Could not save: {e}", severity="error")
                return
            self.app.settings = parsed
            self.notify("Settings saved for all models. They apply from your next message.")
        else:
            self.app.model_settings[self.scope] = parsed
            save_model_settings(self.app.model_settings)
            self.notify(f"Settings saved for {self.scope} only. They apply from your next message.")
        self.set_values(parsed)

    def action_reset(self) -> None:
        if self.scope is None:
            try:
                reset_settings()
            except OSError as e:
                self.notify(f"Could not reset: {e}", severity="error")
                return
            self.app.settings = dict(DEFAULT_SETTINGS)
            self.set_values(self.base())
            self.notify("Reset to the default settings.")
        else:
            self.app.model_settings.pop(self.scope, None)
            save_model_settings(self.app.model_settings)
            self.set_values(self.base())
            self.notify(f"{self.scope} now follows the shared settings again.")

    def action_back(self) -> None:
        if self.dirty() and not self.confirm_discard:
            self.confirm_discard = True
            self.notify("Unsaved changes. Press esc again to discard, or ctrl+s to save.", severity="warning")
            return
        self.app.pop_screen()


class CompareScreen(Screen):
    BINDINGS = [
        Binding("escape", "escape", "Stop / Back"),
        Binding("ctrl+r", "rerun", "Run again"),
        Binding("f6", "swap", "Swap sides"),
    ]

    def __init__(self, prompt: str = "") -> None:
        super().__init__()
        self.initial = prompt
        self.names = [m["name"] for m in installed_models()]
        self.running = False
        self.run_id = 0
        self.stop_event = None
        self.last_prompt = ""
        self.started = set()  # sides whose turn has begun
        self.waiting = {}   # side -> when its turn started, while no text has arrived yet
        self.finished = {}  # side -> speed line, for the summary
        self.timer = None

    def compose(self) -> ComposeResult:
        names = self.names or [self.app.model]
        a = self.app.model if self.app.model in names else names[0]
        others = [n for n in names if n != a]
        coding = self.app.prefs.get("coding_model")
        b = coding if coding in others else (others[0] if others else a)
        options = [(n, n) for n in names]
        yield Static(f"▲ {AI_NAME} // COMPARE MODELS", classes="titlebar")
        with Horizontal(id="cmp-top"):
            yield Select(options, value=a, allow_blank=False, id="cmp-sel-a")
            yield Select(options, value=b, allow_blank=False, id="cmp-sel-b")
        with Horizontal(id="cmp-prompt-row"):
            yield Input(placeholder="type one prompt for both models and press enter", id="cmp-prompt")
        with Horizontal(id="cmp-panes"):
            for side in "ab":
                with VerticalScroll(id=f"cmp-{side}", classes="cmp-pane"):
                    yield Static("", id=f"cmp-{side}-body")
        yield Footer()

    def on_mount(self) -> None:
        for side in "ab":
            self.query_one(f"#cmp-{side}").border_title = f"{side.upper()}: {self.model_of(side)}"
            self.query_one(f"#cmp-{side}-body", Static).update(
                Text("The answer will appear here. The models run one after the other, so each one "
                     "gets your whole graphics card.", style=f"italic {DIM}"))
        if len(self.names) < 2:
            self.notify("Only one model is installed, so both sides use it. Download another in Manage Models "
                        "to compare two.", severity="warning", timeout=8)
        self.query_one("#cmp-prompt", Input).focus()
        if self.initial:
            self.query_one("#cmp-prompt", Input).value = self.initial
            self.call_after_refresh(self.start, self.initial)

    def on_unmount(self) -> None:
        self.run_id += 1
        if self.stop_event:
            self.stop_event.set()

    def model_of(self, side: str) -> str:
        v = self.query_one(f"#cmp-sel-{side}", Select).value
        return v if isinstance(v, str) else self.app.model

    def on_select_changed(self, event: Select.Changed) -> None:
        side = event.select.id[-1]
        if not self.running:
            self.query_one(f"#cmp-{side}").border_title = f"{side.upper()}: {self.model_of(side)}"

    def on_input_submitted(self, event: Input.Submitted) -> None:
        text = event.value.strip()
        if not text:
            return
        if self.running:
            self.notify("Still running. Press Esc to stop it first.")
            return
        self.start(text)

    def action_rerun(self) -> None:
        if self.running:
            self.notify("Still running. Press Esc to stop it first.")
        elif self.last_prompt:
            self.start(self.last_prompt)
        else:
            self.notify("Type a prompt first.")

    def action_swap(self) -> None:
        if self.running:
            self.notify("Wait for the run to finish (or press Esc) before swapping.")
            return
        a, b = self.query_one("#cmp-sel-a", Select), self.query_one("#cmp-sel-b", Select)
        a.value, b.value = b.value, a.value

    def action_escape(self) -> None:
        if not self.running:
            self.app.pop_screen()
            return
        self.run_id += 1  # whatever the worker does from now on is ignored
        self.stop_event.set()
        for side in "ab":
            if side in self.finished:
                continue
            if side in self.waiting or side not in self.started:  # no text yet: say what happened
                note = "[stopped]" if side in self.started else "[not run]"
                self.query_one(f"#cmp-{side}-body", Static).update(Text(note, style=f"italic {DIM}"))
            else:  # partial text stays; mark the pane as cut short
                self.query_one(f"#cmp-{side}").border_subtitle = "stopped"
        self.end_run()
        self.notify("Stopped.")

    def start(self, prompt: str) -> None:
        a, b = self.model_of("a"), self.model_of("b")
        self.run_id += 1
        self.running = True
        self.stop_event = threading.Event()
        self.last_prompt = prompt
        self.waiting = {}
        self.started = set()
        self.finished = {}
        for side, m in (("a", a), ("b", b)):
            pane = self.query_one(f"#cmp-{side}")
            pane.border_title = f"{side.upper()}: {m}"
            pane.border_subtitle = ""
            pane.remove_class("running")
            self.query_one(f"#cmp-{side}-body", Static).update(
                Text("waiting for its turn…" if side == "b" else "starting…", style=f"italic {DIM}"))
        if self.timer is None:
            self.timer = self.set_interval(0.2, self.tick)
        self.run_models(prompt, a, b, self.run_id, self.stop_event)

    def tick(self) -> None:
        now = time.monotonic()
        for side, since in self.waiting.items():
            wait = now - since
            spin = SPINNER[int(wait * 5) % len(SPINNER)]
            line = f"{spin} waiting for the model… {wait:.0f}s"
            if wait >= 6:
                line += "   (loading a model into memory can take a while)"
            self.query_one(f"#cmp-{side}-body", Static).update(Text(line, style=f"italic {DIM}"))

    def end_run(self) -> None:
        self.running = False
        self.waiting = {}
        if self.timer is not None:
            self.timer.stop()
            self.timer = None
        for side in "ab":
            self.query_one(f"#cmp-{side}").remove_class("running")

    @work(thread=True, exclusive=True)
    def run_models(self, prompt: str, a: str, b: str, rid: int, stop) -> None:
        for i, (side, model) in enumerate((("a", a), ("b", b))):
            if stop.is_set() or rid != self.run_id:
                return
            self.app.call_from_thread(self.mark_running, side, rid)
            self.run_one(side, model, prompt, rid, stop)
            if i == 0 and a != b and not stop.is_set() and rid == self.run_id:
                try:  # free the first model so the second gets the whole GPU
                    ollama.generate(model=a, prompt="", keep_alive=0)
                except Exception:
                    pass
        if rid == self.run_id:
            self.app.call_from_thread(self.finish, rid)

    def mark_running(self, side: str, rid: int) -> None:
        if rid != self.run_id:
            return
        self.waiting[side] = time.monotonic()
        self.started.add(side)
        self.query_one(f"#cmp-{side}").add_class("running")

    def run_one(self, side: str, model: str, prompt: str, rid: int, stop) -> None:
        msgs = []
        system = self.app.active_prompt().strip()
        if system:
            msgs.append({"role": "system", "content": system})
        msgs.append({"role": "user", "content": prompt})
        raw, stats, error, last_ui, t0 = "", None, None, 0.0, time.monotonic()
        try:
            for chunk in ollama.chat(model=model, messages=msgs, stream=True, options=self.app.settings_for(model)):
                if stop.is_set() or rid != self.run_id:
                    return
                raw += chunk["message"].get("content") or ""
                now = time.monotonic()
                if now - last_ui >= 0.08:
                    last_ui = now
                    self.app.call_from_thread(self.show, side, split_thinking(raw)[0], None, rid, None, False)
                if chunk.get("done"):
                    stats = reply_stats(chunk)
        except Exception as e:
            error = str(e)
        stats = stats or f"{time.monotonic() - t0:.1f}s"
        self.app.call_from_thread(self.show, side, split_thinking(raw)[0], stats, rid, error, True)

    def show(self, side: str, answer: str, stats, rid: int, error, done: bool) -> None:
        if rid != self.run_id:
            return
        if answer:
            self.waiting.pop(side, None)
        parts = []
        if answer:
            if self.app.prefs.get("markdown", True):
                parts.append(Markdown(soften_breaks(answer), code_theme=CODE_THEME, style=SNOW))
            else:
                parts.append(Text(answer, style=SNOW))
        elif done and not error:
            parts.append(Text("[no answer text. If the model ran out of tokens while thinking, raise "
                              "Max reply length in Model Settings.]", style=f"italic {DIM}"))
        if error:
            parts.append(Text(f"[error: {error}]", style="bold #ff9f9f"))
        if done:
            self.waiting.pop(side, None)
            self.finished[side] = stats
            self.query_one(f"#cmp-{side}").border_subtitle = stats or ""
            self.query_one(f"#cmp-{side}").remove_class("running")
        if parts:
            self.query_one(f"#cmp-{side}-body", Static).update(Group(*parts))

    def finish(self, rid: int) -> None:
        if rid != self.run_id:
            return
        self.end_run()
        speeds = [f"{s.upper()}: {(self.finished.get(s) or '').split('|')[0].strip() or 'no reply'}" for s in "ab"]
        self.notify("Done.   " + "   ".join(speeds))
        self.query_one("#cmp-prompt", Input).focus()


class Chat(Screen):
    BINDINGS = [
        Binding("escape", "escape", "Menu / Stop"),
        Binding("ctrl+l", "clear", "New chat"),
        Binding("ctrl+r", "regen", "Regenerate"),
        Binding("ctrl+o", "models", "Models"),
        Binding("f5", "attach", "Attach"),
        Binding("f7", "coding", "Code mode"),
        Binding("f8", "review", "Edit"),
        Binding("f2", "export", "Export", show=False),
        Binding("f3", "copy", "Copy reply", show=False),
        Binding("f4", "thinking", "Show or hide thinking", show=False),
        Binding("f6", "unattach", "Clear attachments", show=False),
        Binding("f9", "undo_edit", "Undo an applied edit", show=False),
    ]

    def __init__(self, data: dict = None) -> None:
        super().__init__()
        data = data or {}
        self.resumed = bool(data)
        self.chat_id = data.get("id")
        self.created = data.get("created")
        self.title = data.get("title")
        self.history = list(data.get("messages", []))
        self.attachments = []
        self.files = {}          # attached text files this chat may edit: name -> path, known text, editable
        self.pending_edits = {}  # AI-proposed new versions waiting for your review (F8)
        self.applied = []        # edits written to disk this session, for undo (F9)
        for m in self.history:
            for f in m.get("files", []):
                self.files[f["name"]] = {"path": f["path"], "known": None, "editable": not f.get("truncated")}
        self.rows = []           # (role, widget) for everything shown in the log
        self.generating = False
        self.gen_id = 0          # bumped for every reply, so a stopped reply's leftovers are ignored
        self.stop_event = None
        self.gen_widget = None
        self.gen_start = 0.0
        self.gen_thought = ""
        self.answer_started = False
        self.partial_answer = self.partial_thought = ""
        self.gen_timer = None
        self.ctx_reported = 0
        self.ctx_warned = False

    def compose(self) -> ComposeResult:
        yield Static(self.title_text(), classes="titlebar", id="chat-title")
        yield VerticalScroll(id="log")
        yield Static("", id="attach-bar")
        yield Input(placeholder="\u203a type a message and press enter   (f5 attaches a file, f1 shows every shortcut)", id="prompt")
        yield Footer()

    def on_mount(self) -> None:
        if self.resumed:
            widgets = []
            for m in self.history:
                if m["role"] == "user":
                    w = Static(self.render_user(m), classes="msg")
                elif m["role"] == "assistant":
                    w = Static(self.render_reply(m["content"], "", None, True), classes="msg")
                else:
                    continue
                self.rows.append((m["role"], w))
                widgets.append(w)
            log = self.query_one("#log", VerticalScroll)
            if widgets:
                log.mount(*widgets)
                self.call_after_refresh(log.scroll_end, animate=False)
        else:
            self.history = self.fresh_history()
        self.query_one("#prompt", Input).focus()
        self.refresh_title()

    def on_screen_resume(self) -> None:
        self.refresh_title()  # e.g. after switching model with ctrl+o

    # ---------- title bar and context meter ----------
    def ctx_numbers(self) -> tuple:
        limit = self.app.active_settings()["num_ctx"]
        return max(estimate_tokens(self.history), self.ctx_reported), limit

    def title_text(self) -> Text:
        t = Text(f"\u25b2 {AI_NAME} // {self.app.model}")
        if self.app.coding_mode:
            t.append("   (coding mode)")
        used, limit = self.ctx_numbers()
        pct = used / limit if limit else 0
        style = "#ff9f9f" if pct >= 0.95 else "#ffd27f" if pct >= 0.8 else SUB
        t.append(f"   ctx {used:,} / {limit:,}", style=style)
        return t

    def refresh_title(self) -> None:
        try:
            self.query_one("#chat-title", Static).update(self.title_text())
        except Exception:
            pass

    def check_context(self) -> None:
        used, limit = self.ctx_numbers()
        if limit and used >= 0.85 * limit and not self.ctx_warned:
            self.ctx_warned = True
            self.notify("This chat is nearly out of context, so Ollama will start forgetting your earliest messages. "
                        "Start a new chat (ctrl+l) or raise it with /ctx 8k.", severity="warning", timeout=10)

    # ---------- small actions ----------
    def action_coding(self) -> None:
        msg = self.app.toggle_coding_mode()
        # swap the system message so the rest of this chat follows the new mode
        self.history = self.fresh_history() + [m for m in self.history if m["role"] != "system"]
        self.refresh_title()
        self.notify(msg)

    def fresh_history(self) -> list:
        prompt = self.app.active_prompt().strip()
        return [{"role": "system", "content": prompt}] if prompt else []

    def action_clear(self) -> None:
        if self.generating:
            self.action_stop()
        self.query_one("#log").remove_children()
        self.rows = []
        self.history = self.fresh_history()
        self.chat_id = self.created = self.title = None
        self.files, self.pending_edits = {}, {}
        self.ctx_reported, self.ctx_warned = 0, False
        self.attachments = []
        self.refresh_attachments()
        self.refresh_title()

    def action_escape(self) -> None:
        if self.generating:
            self.action_stop()
        else:
            self.app.pop_screen()

    def action_models(self) -> None:
        self.app.push_screen(ModelPicker())

    def snapshot(self):
        msgs = [m for m in self.history if m["role"] != "system"]
        if not msgs:
            return None
        now = datetime.now().isoformat(timespec="seconds")
        if not self.chat_id:
            self.chat_id = datetime.now().strftime("%Y%m%d-%H%M%S")
            self.created = now
        if not self.title:
            um = next((m for m in msgs if m["role"] == "user"), {})
            typed, names = parse_attachments(um.get("content", ""))
            first = typed or (f"file: {names[0]}" if names else ("image" if um.get("images") else "chat"))
            first = first.splitlines()[0]
            self.title = first if len(first) <= 50 else first[:49] + "\u2026"
        return {"id": self.chat_id, "title": self.title, "model": self.app.model,
                "created": self.created, "updated": now, "messages": self.history}

    def save_chat(self) -> None:
        data = self.snapshot()
        if data:
            try:
                write_chat(data)
            except OSError:
                pass

    def action_export(self) -> None:
        data = self.snapshot()
        if not data:
            self.notify("Nothing to export yet.")
            return
        try:
            write_chat(data)
            self.notify(f"Exported to {export_chat(data)}")
        except OSError as e:
            self.notify(f"Could not export: {e}", severity="error")

    # ---------- rendering ----------
    def render_reply(self, answer: str, thought: str, stats, done: bool, note=None, wait=None) -> Group:
        parts = [Text(f"{AI_NAME.lower()} \u203a", style=f"bold {AURORA}")]
        if thought and self.app.show_thinking:
            parts.append(Text(thought, style=f"italic {DIM}"))
        if answer:
            if self.app.prefs.get("markdown", True):
                parts.append(Markdown(soften_breaks(answer), code_theme=CODE_THEME, style=SNOW))
            else:
                parts.append(Text(answer, style=SNOW))
        elif not done:
            if wait is None:
                parts.append(Text("\u2026", style=f"italic {DIM}"))
            else:
                spin = SPINNER[int(wait * 10) % len(SPINNER)]
                what = "thinking" if thought else "waiting for the model"
                line = f"{spin} {what}\u2026 {wait:.0f}s"
                if wait >= 6 and not thought:
                    line += "   (loading a model into memory can take a while)"
                parts.append(Text(line, style=f"italic {DIM}"))
        if stats:
            parts.append(Text(stats, style=DIM))
        if note:
            parts.append(Text(note, style=f"bold {AURORA}"))
        return Group(*parts)

    def render_user(self, m: dict) -> Text:
        typed, names = parse_attachments(m["content"])
        t = Text()
        t.append("you \u203a ", style=f"bold {ICE}")
        t.append(typed, style=SNOW)
        for n in names:
            t.append(f"\n[+] {n}", style=SUB)
        for p in m.get("images", []):
            t.append(f"\n[+] {Path(p).name} (image)", style=SUB)
        return t

    def action_copy(self) -> None:
        last = next((m["content"] for m in reversed(self.history) if m["role"] == "assistant"), None)
        if not last:
            self.notify("There's no reply to copy yet.")
            return
        how = copy_text(self.app, last)
        if how == "terminal":
            self.notify("Copied through your terminal. If pasting doesn't work, install wl-clipboard (sudo pacman -S wl-clipboard).")
        else:
            self.notify("Copied the last reply.")

    def action_thinking(self) -> None:
        self.app.show_thinking = not self.app.show_thinking
        self.app.prefs["show_thinking"] = self.app.show_thinking
        save_prefs(self.app.prefs)
        self.notify("Thinking will be shown from the next reply." if self.app.show_thinking
                    else "Thinking is hidden. You'll just see the answers.")

    # ---------- attachments ----------
    def refresh_attachments(self) -> None:
        bar = self.query_one("#attach-bar", Static)
        if not self.attachments:
            bar.remove_class("has")
            bar.update("")
            return
        parts = [f"{a['name']} ({'image' if a['kind'] == 'image' else format_size(a['size'])})" for a in self.attachments]
        bar.update(Text.assemble(("[+] attached: ", f"bold {AURORA}"), (",  ".join(parts), SUB), ("   (f6 clears)", DIM)))
        bar.add_class("has")

    def action_attach(self) -> None:
        self.app.push_screen(FilePicker(), self.on_picked)

    def on_picked(self, path) -> None:
        if path:
            p = clean_path(path)
            if p.exists():
                self.app.prefs["last_dir"] = str(p if p.is_dir() else p.parent)
                save_prefs(self.app.prefs)
            self.attach(path)
        self.query_one("#prompt", Input).focus()

    def action_unattach(self) -> None:
        if self.attachments:
            self.attachments = []
            self.refresh_attachments()
            self.notify("Attachments cleared.")

    def attach(self, raw: str) -> bool:
        p = clean_path(raw)
        if not p.is_file():
            self.notify(f"Couldn't find a file at {p}", severity="error")
            return False
        try:
            size = p.stat().st_size
        except OSError as e:
            self.notify(f"Could not read that file: {e}", severity="error")
            return False
        if p.suffix.lower() in IMAGE_EXTS:
            if size > MAX_IMAGE_BYTES:
                self.notify("That image is over 20 MB. Please use a smaller one.", severity="error")
                return False
            if not self.app.model_has_vision():
                self.notify(f"{self.app.model} can't read images. Switch to a vision model first "
                            "(for example Qwen2.5-VL, Gemma 3 or LLaVA).", severity="warning")
                return False
            self.attachments.append({"kind": "image", "name": p.name, "path": str(p), "size": size})
        else:
            if size > MAX_TEXT_BYTES:
                self.notify("That file is over 1 MB, which is too big to paste into a chat.", severity="error")
                return False
            try:
                text = p.read_text(encoding="utf-8")
            except (UnicodeDecodeError, OSError):
                text = "\x00"
            if "\x00" in text:
                self.notify("That doesn't look like a text file. PDFs and Office files need converting to text first.", severity="error")
                return False
            limit = int(self.app.active_settings()["num_ctx"] * 3)  # about 75% of the context window, in characters
            trunc = len(text) > limit
            if trunc:
                text = text[:limit]
                self.notify(f"Attached the first {limit:,} characters, which is what fits in your context length. "
                            "Raise it in Model Settings to include more. Trimmed files can't be edited.", severity="warning")
            self.attachments.append({"kind": "file", "name": p.name, "path": str(p), "text": text, "size": size, "truncated": trunc})
        self.refresh_attachments()
        return True

    def messages_for_model(self) -> list:
        """The history as Ollama should see it: images dropped if the model can't read them,
        ALPINE's own bookkeeping removed, and the edit instructions added if files are attached."""
        vision = self.app.model_has_vision() if any("images" in m for m in self.history) else False
        out = []
        for m in self.history:
            m = {k: v for k, v in m.items() if k != "files"}
            if "images" in m:
                keep = [p for p in m["images"] if vision and Path(p).exists()]
                m.pop("images")
                if keep:
                    m["images"] = keep
            out.append(m)
        if any(f["editable"] for f in self.files.values()):
            if out and out[0]["role"] == "system":
                out[0] = {**out[0], "content": out[0]["content"] + "\n\n" + EDIT_NOTE}
            else:
                out.insert(0, {"role": "system", "content": EDIT_NOTE})
        return out

    # ---------- reviewing AI edits to attached files ----------
    def action_review(self) -> None:
        if not self.pending_edits:
            self.notify("No edits are waiting. Attach a text file and ask the AI to change it.")
            return
        self.review_next()

    def review_next(self) -> None:
        if not self.pending_edits:
            self.query_one("#prompt", Input).focus()
            return
        name = next(iter(self.pending_edits))
        new = self.pending_edits.pop(name)
        self.app.push_screen(DiffScreen(name, self.files[name], new), lambda result, n=name: self.after_review(result, n))

    def after_review(self, backup, name: str) -> None:
        if backup:
            info = self.files[name]
            try:
                info["known"] = Path(info["path"]).read_text(encoding="utf-8")
            except (OSError, UnicodeError):
                info["known"] = None
            self.applied.append({"name": name, "path": info["path"], "backup": backup})
            self.notify(f"Edited {name}. Backup: {backup}. F9 undoes it.")
        else:
            self.notify(f"Discarded the edit to {name}.")
        self.review_next()

    def action_undo_edit(self) -> None:
        if not self.applied:
            self.notify("There's no edit from this session to undo.")
            return
        a = self.applied.pop()
        try:
            Path(a["path"]).write_bytes(Path(a["backup"]).read_bytes())
        except OSError as e:
            self.applied.append(a)
            self.notify(f"Could not restore {a['name']}: {e}", severity="error")
            return
        try:
            self.files[a["name"]]["known"] = Path(a["path"]).read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            self.files[a["name"]]["known"] = None
        self.notify(f"Restored {a['name']} from its backup.")

    # ---------- sending, streaming, stopping ----------
    async def on_input_submitted(self, event: Input.Submitted) -> None:
        text = event.value.strip()
        m = re.match(r"^/([a-z]+)(?:\s+(.*))?$", text, re.S)
        if m:  # a path like /home/me/x doesn't match, so it is sent as a normal message
            if m.group(1) in SLASH:
                event.input.value = ""
                self.run_command(m.group(1), (m.group(2) or "").strip())
                return
            self.notify(f"Unknown command /{m.group(1)}. Press F1 to see the list.", severity="warning")
            return
        if self.generating:
            self.notify("Still replying. Press Esc to stop it first.")
            return
        if not text and not self.attachments:
            return
        event.input.value = ""
        files = [a for a in self.attachments if a["kind"] == "file"]
        images = [a["path"] for a in self.attachments if a["kind"] == "image"]
        blocks = "".join(f"--- attached file: {a['name']} ---\n{a['text']}\n--- end of {a['name']} ---\n\n" for a in files)
        msg = {"role": "user", "content": blocks + (text or "Take a look at what I attached.")}
        if images:
            msg["images"] = images
        if files:
            msg["files"] = [{"name": a["name"], "path": a["path"], "truncated": a["truncated"]} for a in files]
            for a in files:
                self.files[a["name"]] = {"path": a["path"], "known": None if a["truncated"] else a["text"],
                                         "editable": not a["truncated"]}
        self.attachments = []
        self.refresh_attachments()
        log = self.query_one("#log", VerticalScroll)
        user_w = Static(self.render_user(msg), classes="msg")
        reply = Static(self.render_reply("", "", None, False, wait=0.0), classes="msg")
        self.history.append(msg)
        self.rows += [("user", user_w), ("assistant", reply)]
        await log.mount(user_w, reply)
        log.scroll_end(animate=False)
        self.begin_reply(reply)

    def begin_reply(self, widget: Static) -> None:
        self.gen_id += 1
        self.generating = True
        self.stop_event = threading.Event()
        self.gen_widget, self.gen_start = widget, time.monotonic()
        self.gen_thought, self.answer_started = "", False
        self.partial_answer = self.partial_thought = ""
        self.gen_timer = self.set_interval(0.1, self.tick)
        self.refresh_title()
        self.stream_reply(widget, self.gen_id)

    def end_generation(self) -> None:
        self.generating = False
        if self.gen_timer:
            self.gen_timer.stop()
            self.gen_timer = None
        self.gen_widget = None
        self.refresh_title()

    def tick(self) -> None:
        """Animates the 'waiting' line until the first words of the answer arrive."""
        if self.generating and not self.answer_started and self.gen_widget is not None:
            wait = time.monotonic() - self.gen_start
            self.gen_widget.update(self.render_reply("", self.gen_thought, None, False, wait=wait))

    def action_stop(self) -> None:
        if not self.generating:
            return
        self.gen_id += 1  # anything the worker does from now on is ignored
        self.stop_event.set()
        answer, thought, widget = self.partial_answer, self.partial_thought, self.gen_widget
        if answer:
            self.history.append({"role": "assistant", "content": answer})
            self.save_chat()
        if widget is not None:
            widget.update(self.render_reply(answer, thought, None, True, note="[stopped]"))
        self.end_generation()

    @work(thread=True, exclusive=True)
    def stream_reply(self, widget: Static, gid: int) -> None:
        raw = thought = ""
        stats = error = None
        reported = 0
        last_ui = 0.0
        try:
            for chunk in ollama.chat(model=self.app.model, messages=self.messages_for_model(),
                                     stream=True, options=self.app.active_settings()):
                if gid != self.gen_id:
                    return  # stopped: this reply is no longer wanted
                msg = chunk["message"]
                raw += msg.get("content") or ""
                thought += msg.get("thinking") or ""
                now = time.monotonic()
                if now - last_ui >= 0.06:  # about 16 redraws a second is plenty
                    last_ui = now
                    answer, inline = split_thinking(raw)
                    self.app.call_from_thread(self.show_reply, widget, answer, (thought + "\n" + inline).strip(), gid)
                if chunk.get("done"):
                    stats = reply_stats(chunk)
                    reported = (chunk.get("prompt_eval_count") or 0) + (chunk.get("eval_count") or 0)
        except Exception as e:
            error = str(e)
        if gid == self.gen_id:
            self.app.call_from_thread(self.finish_reply, gid, widget, raw, thought, stats, error, reported)

    def show_reply(self, widget: Static, answer: str, thought: str, gid: int) -> None:
        if gid != self.gen_id:
            return
        self.partial_answer, self.partial_thought, self.gen_thought = answer, thought, thought
        self.answer_started = bool(answer)
        widget.update(self.render_reply(answer, thought, None, False))
        self.query_one("#log").scroll_end(animate=False)

    def finish_reply(self, gid: int, widget: Static, raw: str, thought: str, stats, error, reported: int) -> None:
        if gid != self.gen_id:
            return
        answer, inline = split_thinking(raw)
        thinking = (thought + "\n" + inline).strip()
        if error and not answer:
            # nothing came back: take the exchange off the screen and give you your message back
            failed = self.history.pop() if self.history and self.history[-1]["role"] == "user" else None
            for _ in range(2):
                if self.rows:
                    self.rows.pop()[1].remove()
            self.end_generation()
            self.notify(f"No reply: {error}", severity="error", timeout=10)
            if failed:
                self.restore_message(failed)
            return
        shown = answer + (f"\n\n[error: {error}]" if error else "")
        if not answer:
            shown = "[no answer. If the model ran out of tokens while thinking, raise Max reply length in Model Settings.]"
        note = None
        edits = extract_edits(answer, [n for n, f in self.files.items() if f["editable"]], list(self.files)) if answer else {}
        if edits:
            self.pending_edits.update(edits)
            note = "[+] edit ready for " + ", ".join(edits) + "   (f8 to review)"
        widget.update(self.render_reply(shown, thinking, stats, True, note))
        if answer:
            self.history.append({"role": "assistant", "content": answer})  # reasoning is not kept in the history
            self.save_chat()
        self.ctx_reported = reported
        self.end_generation()
        self.check_context()
        self.query_one("#log").scroll_end(animate=False)

    # ---------- regenerate, edit last message ----------
    def restore_message(self, msg: dict) -> None:
        """Put a sent message (text and attachments) back in the box so it can be changed and resent."""
        typed, _ = parse_attachments(msg["content"])
        box = self.query_one("#prompt", Input)
        box.value = typed
        box.cursor_position = len(typed)
        box.focus()
        self.attachments = []
        for f in msg.get("files", []):
            if Path(f["path"]).exists():
                self.attach(f["path"])
        for p in msg.get("images", []):
            if Path(p).exists():
                self.attach(p)
        self.refresh_attachments()

    def action_regen(self) -> None:
        if self.generating:
            self.notify("Still replying. Press Esc to stop it first.")
            return
        while self.rows and self.rows[-1][0] == "assistant":
            self.rows.pop()[1].remove()
        if self.history and self.history[-1]["role"] == "assistant":
            self.history.pop()
        if not self.history or self.history[-1]["role"] != "user":
            self.notify("Nothing to regenerate yet.")
            return
        self.pending_edits.clear()
        self.ctx_reported = 0
        reply = Static(self.render_reply("", "", None, False, wait=0.0), classes="msg")
        self.rows.append(("assistant", reply))
        log = self.query_one("#log", VerticalScroll)
        log.mount(reply)
        self.call_after_refresh(log.scroll_end, animate=False)
        self.begin_reply(reply)

    def action_edit_last(self) -> None:
        if self.generating:
            self.notify("Still replying. Press Esc to stop it first.")
            return
        idx = next((i for i in range(len(self.history) - 1, -1, -1) if self.history[i]["role"] == "user"), None)
        if idx is None:
            self.notify("There's no message to edit yet.")
            return
        msg = self.history[idx]
        self.history = self.history[:idx]
        k = max((i for i, (role, _) in enumerate(self.rows) if role == "user"), default=None)
        if k is not None:
            for _, w in self.rows[k:]:
                w.remove()
            self.rows = self.rows[:k]
        self.pending_edits.clear()
        self.ctx_reported = 0
        self.restore_message(msg)
        self.refresh_title()
        self.notify("Edit your message and press enter to send it again.")

    # ---------- slash commands ----------
    def run_command(self, name: str, arg: str) -> None:
        if self.generating and name not in {"help", "stop", "copy", "think", "md", "rename"}:
            self.notify("Still replying. Press Esc to stop it first.")
            return
        getattr(self, f"cmd_{name}")(arg)

    def cmd_help(self, arg: str) -> None:
        self.app.action_help()

    def cmd_stop(self, arg: str) -> None:
        self.action_stop()

    def cmd_clear(self, arg: str) -> None:
        self.action_clear()

    def cmd_regen(self, arg: str) -> None:
        self.action_regen()

    def cmd_edit(self, arg: str) -> None:
        self.action_edit_last()

    def cmd_copy(self, arg: str) -> None:
        self.action_copy()

    def cmd_export(self, arg: str) -> None:
        self.action_export()

    def cmd_think(self, arg: str) -> None:
        self.action_thinking()

    def cmd_code(self, arg: str) -> None:
        self.action_coding()

    def cmd_attach(self, arg: str) -> None:
        if arg:
            self.attach(arg)
        else:
            self.action_attach()

    def cmd_compare(self, arg: str) -> None:
        self.app.push_screen(CompareScreen(arg))

    def cmd_rename(self, arg: str) -> None:
        if not arg:
            self.notify("Give it a name, like: /rename Fixing my script")
            return
        self.title = arg[:80]
        self.save_chat()
        self.notify(f"Renamed to '{self.title}'.")

    def cmd_md(self, arg: str) -> None:
        self.app.prefs["markdown"] = not self.app.prefs.get("markdown", True)
        save_prefs(self.app.prefs)
        self.notify("Markdown formatting is on for new replies." if self.app.prefs["markdown"]
                    else "Markdown formatting is off for new replies.")

    def switch_model(self, name: str) -> None:
        self.app.model = name
        save_model(name)
        self.refresh_title()
        self.notify(f"Now using {name}.")

    def cmd_model(self, arg: str) -> None:
        if not arg:
            self.action_models()
            return
        names = [m["name"] for m in installed_models()]
        hits = [n for n in names if n.lower() == arg.lower()] or [n for n in names if arg.lower() in n.lower()]
        if len(hits) == 1:
            self.switch_model(hits[0])
        elif not hits:
            self.notify(f"No installed model matches '{arg}'.", severity="warning")
        else:
            self.notify("That matches several: " + ", ".join(hits[:4]) + ". Be more specific.", severity="warning")

    def set_model_setting(self, key: str, value) -> None:
        """Save a setting for the current model only (other models keep theirs)."""
        base = {**self.app.settings, **self.app.model_settings.get(self.app.model, {})}
        base[key] = value
        parsed, error = parse_settings({k: str(v) for k, v in base.items()})
        if parsed is None:
            self.notify(error, severity="error")
            return
        self.app.model_settings[self.app.model] = parsed
        save_model_settings(self.app.model_settings)
        self.refresh_title()
        self.notify(f"{key} is now {parsed[key]} for {self.app.model}.")

    def cmd_temp(self, arg: str) -> None:
        try:
            self.set_model_setting("temperature", float(arg))
        except ValueError:
            self.notify("Try something like: /temp 0.3")

    def cmd_ctx(self, arg: str) -> None:
        a = arg.lower().strip()
        try:
            value = int(a[:-1]) * 1024 if a.endswith("k") else int(a)
        except ValueError:
            self.notify("Try something like: /ctx 8192   or   /ctx 8k")
            return
        self.set_model_setting("num_ctx", value)

    def cmd_max(self, arg: str) -> None:
        try:
            self.set_model_setting("num_predict", int(arg))
        except ValueError:
            self.notify("Try something like: /max 512   (or /max -1 for no limit)")

    def cmd_prompt(self, arg: str) -> None:
        names = list_presets()
        if not arg:
            listing = ", ".join(n + ("*" if n == self.app.prompt_name else "") for n in names)
            self.notify(f"Prompts: {listing}   (* is active). Switch with /prompt name.")
            return
        hits = [n for n in names if n == arg] or [n for n in names if n.startswith(arg.lower())]
        if len(hits) != 1:
            self.notify(f"No single prompt matches '{arg}'.", severity="warning")
            return
        self.app.prompt_name, self.app.system_prompt = hits[0], set_active_prompt(hits[0])
        self.history = self.fresh_history() + [m for m in self.history if m["role"] != "system"]
        self.refresh_title()
        self.notify(f"Now using the '{hits[0]}' prompt.")


class AlpineApp(App):
    TITLE = AI_NAME
    ENABLE_COMMAND_PALETTE = False
    BINDINGS = [Binding("f1", "help", "Help")]
    CSS = """
    Screen { background: $a-bg; color: $a-snow; align: center top; }
    Center { width: 100%; height: auto; }
    OptionList { background: $a-panel; border: heavy $a-ice; padding: 0 1; }
    OptionList > .option-list--option-highlighted { background: $a-hi; color: $a-snow; }
    OptionList:focus > .option-list--option-highlighted { background: $a-hi; color: $a-snow; text-style: bold; }
    #menu { width: 100%; height: auto; max-height: 34; padding: 1 1; }
    #status-body { width: 80%; max-width: 100; height: auto; margin-top: 2; padding: 1 3; background: $a-panel; border: heavy $a-ice; }
    FooterKey .footer-key--key { color: $a-aurora; background: $a-panel; }
    FooterKey .footer-key--description { color: $a-sub; background: $a-panel; }
    #models-wrap { height: 1fr; }
    #models { width: 80%; max-width: 110; height: auto; max-height: 100%; margin-top: 1; }
    #editor-wrap { height: 1fr; }
    #editor { width: 90%; max-width: 120; height: 100%; margin-bottom: 1; background: $a-panel; color: $a-snow; border: heavy $a-ice; }
    #editor:focus { border: heavy $a-aurora; }
    #editor > .text-area--cursor-line { background: $a-deep; }
    #editor-status { width: auto; margin-top: 1; }
    #settings-wrap { height: 1fr; }
    #settings-box { width: 80%; max-width: 100; height: 100%; margin-bottom: 1; background: $a-panel; border: heavy $a-ice; padding: 0 2; }
    #settings-box Input { background: $a-bg; }
    .setting-label { margin-top: 1; }
    #settings-status { width: auto; margin-top: 1; }
    #pull-name { display: none; width: 80%; max-width: 110; margin-top: 1; }
    #pull-name.open { display: block; }
    #dl-name { width: auto; margin-top: 3; }
    #dl-bar { width: 80%; max-width: 90; margin-top: 2; }
    #dl-bar Bar { width: 1fr; }
    Bar > .bar--bar { color: $a-ice; background: $a-deep; }
    Bar > .bar--complete { color: $a-aurora; }
    Bar > .bar--indeterminate { color: $a-aurora; background: $a-deep; }
    #dl-status { width: auto; color: $a-sub; margin-top: 1; }
    #attach-bar { display: none; width: 100%; height: auto; padding: 0 2; color: $a-sub; }
    #attach-bar.has { display: block; }
    #path-box { width: 80%; max-width: 110; margin-top: 1; }
    #tree-wrap { height: 1fr; }
    #tree { width: 80%; max-width: 110; height: 100%; margin-top: 1; margin-bottom: 1; background: $a-panel; border: heavy $a-ice; padding: 0 1; }
    #tree > .tree--cursor { background: $a-hi; color: $a-snow; }
    #tree > .directory-tree--folder { color: $a-ice; text-style: bold; }
    #tree > .directory-tree--file { color: $a-snow; }
    #diff-summary { width: 90%; max-width: 140; margin-top: 1; }
    #diff-wrap { height: 1fr; }
    #diff-box { width: 90%; max-width: 140; height: 100%; margin: 1 0; background: $a-panel; border: heavy $a-ice; padding: 0 1; }
    #help-wrap { height: 1fr; }
    #help-box { width: 90%; max-width: 120; height: 100%; margin: 1 0; background: $a-panel; border: heavy $a-ice; padding: 1 2; }
    #header { width: 100%; height: 13; }
    #mid { width: 100%; height: 1fr; }
    #snow-left, #snow-right { width: 1fr; height: 100%; }
    #mid-col { width: 70; height: 100%; }
    #bed { width: 100%; height: 1fr; }
    Menu.compact #mid-col { width: 78; }
    Menu.compact #menu { padding: 0 1; }
    #cmp-top { width: 100%; height: auto; padding: 1 2 0 2; }
    #cmp-top Select { width: 1fr; margin-right: 1; }
    SelectCurrent { background: $a-panel; border: tall $a-deep; color: $a-snow; }
    Select:focus > SelectCurrent { border: tall $a-ice; }
    SelectOverlay { background: $a-panel; border: round $a-ice; padding: 0; max-height: 14; }
    #cmp-prompt-row { width: 100%; height: auto; padding: 0 2; }
    #cmp-prompt { width: 1fr; }
    #cmp-panes { width: 100%; height: 1fr; padding: 1 2; }
    .cmp-pane { width: 1fr; height: 100%; border: heavy $a-ice; background: $a-panel; padding: 0 1; margin-right: 1; border-title-color: $a-aurora; border-title-style: bold; border-subtitle-color: $a-sub; }
    .cmp-pane.running { border: heavy $a-aurora; }
    #picker-hint { width: auto; color: $a-sub; margin-top: 1; }
    .titlebar { background: $a-deep; color: $a-ice; text-style: bold; padding: 0 1; height: 1; width: 100%; dock: top; }
    #log { width: 100%; padding: 1 2; }
    .msg { margin-bottom: 1; width: 100%; }
    Input { width: 100%; background: $a-panel; border: tall $a-deep; color: $a-snow; }
    Input:focus { border: tall $a-ice; }
    Footer { background: $a-panel; }
    """

    def __init__(self) -> None:
        super().__init__()
        self.prefs = load_prefs()
        self.alpine_theme = apply_theme(self.prefs["theme"])
        self.show_thinking = bool(self.prefs["show_thinking"])
        ensure_presets()
        self.prompt_name, self.system_prompt = load_active_prompt()
        self.model = pick_default_model()
        self.settings = load_settings()
        self.model_settings = load_model_settings()
        self.just_pulled = None
        self.vision_cache = {}
        self.coding_mode = False   # always starts off
        self.coding_swap = None    # (model before, coding model) when mode switched the model

    def get_css_variables(self) -> dict:
        v = super().get_css_variables()
        t = THEMES[getattr(self, "alpine_theme", "glacier")]
        v.update({f"a-{k}": t[k] for k in ("bg", "panel", "deep", "hi", "ice", "snow", "aurora", "dim", "sub")})
        return v

    def active_prompt(self) -> str:
        if self.coding_mode:
            return read_preset(CODING_PROMPT) or BUILTIN_PROMPTS[CODING_PROMPT]
        return self.system_prompt

    def settings_for(self, model: str) -> dict:
        """Global settings, then that model's own overrides, then coding mode on top."""
        s = {**self.settings, **self.model_settings.get(model, {})}
        if self.coding_mode:
            s["temperature"] = min(s["temperature"], CODING_TEMPERATURE)
            s["num_ctx"] = max(s["num_ctx"], CODING_CONTEXT)
        return s

    def active_settings(self) -> dict:
        return self.settings_for(self.model)

    def find_coding_model(self):
        """Your chosen coding model if it's installed, else the first installed model with 'coder' in its name."""
        names = [m["name"] for m in installed_models()]
        if self.prefs.get("coding_model") in names:
            return self.prefs["coding_model"]
        return next((n for n in names if "coder" in n.lower()), None)

    def toggle_coding_mode(self) -> str:
        """Flip coding mode. Returns a message describing what changed."""
        self.coding_mode = not self.coding_mode
        if self.coding_mode:
            t, ctx = self.active_settings()["temperature"], self.active_settings()["num_ctx"]
            msg = f"Coding mode ON: '{CODING_PROMPT}' prompt, temperature {t:g}, context {ctx}."
            target = self.find_coding_model()
            if target and target != self.model:
                self.coding_swap = (self.model, target)
                self.model = target
                msg += f" Using {target}."
            elif not target:
                msg += " No coder model is installed, so your current model stays. Try yi-coder:9b in Manage Models."
            return msg
        msg = "Coding mode OFF: back to your normal prompt and settings."
        if self.coding_swap and self.model == self.coding_swap[1]:
            self.model = self.coding_swap[0]
            msg += f" Back on {self.model}."
        self.coding_swap = None
        return msg

    def action_help(self) -> None:
        if isinstance(self.screen, HelpScreen):
            self.pop_screen()
            return
        src, groups = self.screen, {}
        for key, ab in src.active_bindings.items():
            desc = ab.binding.description
            if (ab.node is not src and ab.node is not self) or not desc or key in ("tab", "shift+tab"):
                continue
            groups.setdefault(desc, []).append(pretty_key(key))
        rows = [(" / ".join(keys), desc) for desc, keys in groups.items()]
        name = type(src).__name__
        self.push_screen(HelpScreen(name, rows, HELP_TIPS.get(name, "")))

    def model_has_vision(self, model: str = None) -> bool:
        """True if the model can read images. If Ollama can't say, assume yes and let the model decide."""
        model = model or self.model
        if model not in self.vision_cache:
            try:
                caps = ollama.show(model).get("capabilities")
            except Exception:
                return True
            self.vision_cache[model] = True if caps is None else "vision" in caps
        return self.vision_cache[model]

    def set_theme(self, name: str) -> None:
        self.alpine_theme = apply_theme(name)
        self.prefs["theme"] = self.alpine_theme
        save_prefs(self.prefs)
        self.refresh_css(animate=False)

    def on_mount(self) -> None:
        self.push_screen(Menu())


if __name__ == "__main__":
    AlpineApp().run()
