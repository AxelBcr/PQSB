"""Shared look of the note figures: Okabe-Ito colours, markers and hatches so no fact is in colour alone.

Use: from style import C, MARK, HATCH, apply, save; apply(); ...; save(fig, "key/bits_vs_q").
save writes fig/<name>.pdf (for LaTeX) and fig/<name>.png (200 dpi, white background, for GitHub).
"""
from pathlib import Path

import matplotlib as mpl
import matplotlib.pyplot as plt

FIG = Path(__file__).resolve().parent.parent

# Okabe-Ito palette, colourblind-safe.
C = {
    "proved": "#009E73",    # bluish green: proved in Lean
    "source": "#0072B2",    # blue: read from source (code, Core)
    "tested": "#56B4E9",    # sky blue: tested (conformance, script bytes)
    "setting": "#999999",   # grey: setting of the model
    "hyp": "#E69F00",       # orange: open hypothesis
    "warn": "#D55E00",      # vermillion: refused, error, superseded
    "accent": "#CC79A7",    # reddish purple
    "ink": "#222222",
}
# Second channel for every status colour.
MARK = {"proved": "o", "source": "s", "tested": "D", "setting": "^", "hyp": "X", "warn": "v"}
HATCH = {"proved": "", "source": "//", "tested": "..", "setting": "xx", "hyp": "\\\\", "warn": "--"}


def apply():
    mpl.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "legend.fontsize": 9,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.3,
        "figure.facecolor": "white",
        "savefig.facecolor": "white",
        "savefig.bbox": "tight",
        "pdf.fonttype": 42,
    })


def save(fig, name):
    out = FIG / name
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out.with_suffix(".pdf"))
    fig.savefig(out.with_suffix(".png"), dpi=200)
    plt.close(fig)
