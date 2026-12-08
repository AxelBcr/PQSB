"""Helpers shared by the results_*.py figure scripts (status glyphs, fonts)."""
import matplotlib as mpl

from style import C, MARK, apply

# status -> (face colour, light tint for cell fills, label)
TINT = {
    "proved": "#D9F0E8",
    "source": "#D6E6F2",
    "tested": "#DDEFFA",
    "setting": "#E8E8E8",
    "hyp": "#FBE8C2",
}
LABEL = {
    "proved": "proved in Lean",
    "source": "read from source",
    "tested": "tested",
    "setting": "setting",
    "hyp": "open hypothesis",
}


def setup():
    apply()
    mpl.rcParams["mathtext.fontset"] = "dejavuserif"
    mpl.rcParams["axes.grid"] = False


def glyph(ax, kind, x, y, size=7, **kw):
    """Draw the status marker of `kind` at data coordinates (x, y)."""
    ec = "white" if kind != "hyp" else "white"
    ax.plot([x], [y], linestyle="none", marker=MARK[kind], markersize=size,
            markerfacecolor=C[kind], markeredgecolor=ec, markeredgewidth=0.6,
            clip_on=False, **kw)
