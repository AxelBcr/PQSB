"""Drawing helpers shared by the key_*.py figure scripts of favilla-key.tex.

A Canvas is a figure whose single axes spans it and whose data coordinates are inches (x to the right, y up), so every
layout is written in inches and text sizes are real PDF points. Statuses follow style.py: proved in Lean (green, circle),
read from source (blue, square), tested (sky blue, diamond), setting (grey, triangle), open hypothesis (orange, X);
vermillion marks a refusal or a superseded statement.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import matplotlib

matplotlib.use("Agg")
import matplotlib as mpl
import matplotlib.pyplot as plt
from matplotlib.colors import to_rgb
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Polygon, Rectangle
from matplotlib.text import Text

from style import C, HATCH, MARK, apply, save  # noqa: F401  (re-exported)

W = 6.69          # text width of the note in inches (A4, margins 2 cm)
MIN_FS = 8.0      # no text smaller than this, in the PDF
MONO = "DejaVu Sans Mono"
INK = C["ink"]
# darker shades of the status colours for small text on white (contrast >= 5:1); fills keep the palette colours
TXT = {"accent": "#9C3F74", "warn": "#B04800", "proved": "#0B5D45", "source": "#00578A", "ink": INK}
NAME = {"proved": "proved in Lean", "source": "read from source", "tested": "tested", "setting": "setting",
        "hyp": "open hypothesis", "warn": "refused"}


def tint(color, k=0.86):
    r, g, b = to_rgb(color)
    return (r + (1 - r) * k, g + (1 - g) * k, b + (1 - b) * k)


def setup():
    apply()
    mpl.rcParams["mathtext.fontset"] = "dejavuserif"
    mpl.rcParams["hatch.linewidth"] = 0.6
    mpl.rcParams["savefig.pad_inches"] = 0.0     # the saved figure is exactly the tight box: 6.69 in wide at most


def p2(exp, sign="-"):
    """2 to a power as mathtext, e.g. p2(89.07) -> $2^{-89.07}$."""
    return rf"$2^{{{sign}{exp}}}$"


class Canvas:
    def __init__(self, h, w=W, pad=0.0):
        setup()
        self.pad = pad
        self.w, self.h = w, h
        self.fig = plt.figure(figsize=(w, h))
        self.ax = self.fig.add_axes([0, 0, 1, 1])
        self.ax.set_xlim(0, w)
        self.ax.set_ylim(0, h)
        self.ax.axis("off")

    # -- text ---------------------------------------------------------------------------------------------------
    def text(self, x, y, s, fs=8.5, ha="left", va="center", color=INK, mono=False, weight="normal", style="normal",
             z=6, **kw):
        if fs < MIN_FS:
            raise ValueError(f"font size {fs} below {MIN_FS}: {s!r}")
        if mono:
            kw["family"] = MONO
        return self.ax.text(x, y, s, fontsize=fs, ha=ha, va=va, color=color, weight=weight, style=style, zorder=z, **kw)

    def width_of(self, s, fs=8.5, mono=False, weight="normal"):
        kw = {"family": MONO} if mono else {}
        t = self.ax.text(0, 0, s, fontsize=fs, weight=weight, **kw)
        bb = t.get_window_extent(self.fig.canvas.get_renderer())
        t.remove()
        return bb.width / self.fig.dpi

    def wrap(self, s, fs, width, mono=False, weight="normal"):
        """Greedy word wrap of s into lines no wider than width inches (measured, not guessed)."""
        lines, cur = [], ""
        for word in s.split(" "):
            trial = word if not cur else cur + " " + word
            if cur and self.width_of(trial, fs, mono, weight) > width:
                lines.append(cur)
                cur = word
            else:
                cur = trial
        lines.append(cur)
        return lines

    def para(self, x, y, s, fs=8.5, width=3.0, lead=0.145, color=INK, mono=False, ha="left", va="top"):
        """Wrapped paragraph whose first line sits at y (top); returns the y below its last line."""
        for k, line in enumerate(self.wrap(s, fs, width, mono)):
            self.text(x, y - k * lead - lead / 2, line, fs=fs, color=color, mono=mono, ha=ha)
        return y - len(self.wrap(s, fs, width, mono)) * lead

    # -- shapes -------------------------------------------------------------------------------------------------
    def box(self, x, y, w, h, fc="white", ec=INK, lw=0.8, r=0.05, hatch=None, z=1, ls="-", alpha=1.0):
        p = FancyBboxPatch((x, y), w, h, boxstyle=f"round,pad=0,rounding_size={r}", fc=fc, ec=ec, lw=lw, hatch=hatch,
                           zorder=z, ls=ls, alpha=alpha)
        self.ax.add_patch(p)
        return p

    def rect(self, x, y, w, h, fc="white", ec=INK, lw=0.8, hatch=None, z=1, ls="-", alpha=1.0):
        p = Rectangle((x, y), w, h, fc=fc, ec=ec, lw=lw, hatch=hatch, zorder=z, ls=ls, alpha=alpha)
        self.ax.add_patch(p)
        return p

    def line(self, xs, ys, color=INK, lw=0.8, ls="-", z=2, **kw):
        return self.ax.plot(xs, ys, color=color, lw=lw, ls=ls, zorder=z, solid_capstyle="butt", **kw)[0]

    def arrow(self, p0, p1, color=INK, lw=1.0, style="-|>", ms=8, ls="-", rad=0.0, z=4, shrink=0):
        a = FancyArrowPatch(p0, p1, arrowstyle=style, mutation_scale=ms, lw=lw, color=color, ls=ls,
                            connectionstyle=f"arc3,rad={rad}", zorder=z, shrinkA=shrink, shrinkB=shrink)
        self.ax.add_patch(a)
        return a

    def brace(self, x0, x1, y, up=True, d=0.07, color=INK, lw=0.8):
        """Square bracket spanning x0..x1 at height y; the open side points down if up."""
        s = -d if up else d
        self.line([x0, x0, x1, x1], [y + s, y, y, y + s], color=color, lw=lw)

    def marker(self, x, y, status, size=5.0, z=7):
        self.ax.plot([x], [y], marker=MARK[status], ms=size, mfc=C[status], mec=INK, mew=0.5, ls="none", zorder=z)

    def tick(self, x, y, size=0.06, color=C["proved"], lw=1.6, z=8):
        self.line([x - size, x - size * 0.25, x + size], [y, y - size * 0.8, y + size * 0.9], color=color, lw=lw, z=z)

    def cross(self, x, y, size=0.05, color=C["warn"], lw=1.6, z=8):
        self.line([x - size, x + size], [y - size, y + size], color=color, lw=lw, z=z)
        self.line([x - size, x + size], [y + size, y - size], color=color, lw=lw, z=z)

    def chip(self, x, y, status, s, fs=8.0, mono=False, h=0.2, align="left", pad=0.04):
        """Status chip: tinted rounded box, status colour edge, marker shape, then text. Returns its right edge."""
        tw = self.width_of(s, fs, mono)
        w = 0.18 + tw + pad
        x0 = x if align == "left" else x - w
        self.box(x0, y - h / 2, w, h, fc=tint(C[status], 0.86), ec=C[status], lw=0.9, r=0.04, z=2)
        self.marker(x0 + 0.09, y, status, size=4.6)
        self.text(x0 + 0.17, y, s, fs=fs, mono=mono)
        return x0 + w

    def legend(self, x, y, statuses=("proved", "source", "tested", "setting", "hyp"), fs=8.0, gap=0.16):
        for st in statuses:
            self.marker(x + 0.05, y, st, size=5.0)
            self.text(x + 0.14, y, NAME[st], fs=fs)
            x += 0.14 + self.width_of(NAME[st], fs) + gap
        return x

    def axes(self, x0, y0, w, h):
        """A real matplotlib Axes placed by inches (lower-left corner x0, y0; size w x h) over the canvas."""
        a = self.fig.add_axes([x0 / self.w, y0 / self.h, w / self.w, h / self.h])
        a.patch.set_alpha(0)
        a.tick_params(labelsize=8.0, length=3, width=0.7, pad=2)
        return a

    # -- output -------------------------------------------------------------------------------------------------
    def finish(self, name, max_w=W + 0.005):
        fig = self.fig
        r = fig.canvas.get_renderer()
        bb = fig.get_tightbbox(r)
        small = sorted({t.get_text() for t in fig.findobj(Text)
                        if t.get_visible() and t.get_text().strip() and t.get_fontsize() < MIN_FS - 1e-6})
        sizes = [t.get_fontsize() for t in fig.findobj(Text) if t.get_visible() and t.get_text().strip()]
        width = bb.width + 2 * self.pad
        msg = (f"{name}: {width:.3f} x {bb.height + 2 * self.pad:.3f} in, scale in note {max(W / width, 1):.3f}, "
               f"min font {min(sizes):.1f} pt, effective {min(sizes) * max(W / width, 1):.1f} pt")
        print(msg)
        mpl.rcParams["savefig.pad_inches"] = self.pad
        save(fig, name)          # saved first so an overflow can be looked at
        if small:
            raise ValueError(f"{name}: text below {MIN_FS} pt: {small}")
        if width > max_w:
            for a in self.ax.get_children():
                try:
                    e = a.get_window_extent(r)
                except Exception:
                    continue
                if e.x1 / fig.dpi > self.w + 0.003 or e.x0 / fig.dpi < -0.003:
                    print("  overflow:", type(a).__name__, round(e.x0 / fig.dpi, 3), round(e.x1 / fig.dpi, 3),
                          getattr(a, "get_text", lambda: "")())
            raise ValueError(f"{name}: wider than the text ({bb.width:.3f} in): something overflows")
