from pathlib import Path
import json
import math

import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

ROOT = Path(__file__).resolve().parent
FIGURES = ROOT / "figures"
FIGURES.mkdir(exist_ok=True)
RESULTS = json.loads((ROOT / "pte_m11_bounded_results.json").read_text(encoding="utf-8"))

INK = "#172A3A"
MUTED = "#5C6B73"
BLUE = "#34699A"
TEAL = "#2A9D8F"
PURPLE = "#7561A8"
CORAL = "#D95D4E"
GOLD = "#D9A62E"
BG = "#F7F8F5"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "axes.titlesize": 20,
    "axes.labelsize": 12,
    "xtick.labelsize": 11,
    "ytick.labelsize": 11,
    "figure.facecolor": BG,
    "axes.facecolor": BG,
    "svg.fonttype": "none",
    "text.color": INK,
    "axes.labelcolor": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
})

# Figure 1: exact observed survivor counts.
survivors = RESULTS["enumeration"]["survivors_through_each_odd_moment"]
counts = [
    RESULTS["enumeration"]["tested"],
    survivors["1"],
    survivors["3"],
    survivors["5"],
]
stages = ["All candidates", "Moment 1", "Moments 1, 3", "Moments 1, 3, 5"]
heights = [math.log10(count + 1) for count in counts]
colors = [BLUE, TEAL, GOLD, CORAL]

fig, ax = plt.subplots(figsize=(12, 7))
bars = ax.bar(stages, heights, color=colors, width=0.62)
for bar, count in zip(bars, counts):
    ax.text(
        bar.get_x() + bar.get_width() / 2,
        bar.get_height() + 0.12,
        f"{count:,}",
        ha="center",
        va="bottom",
        fontsize=15,
        fontweight="bold",
        color=INK,
    )
ax.set_ylim(0, 7.15)
ax.set_ylabel("log10(1 + surviving candidates)")
ax.set_title("The bounded symmetric search collapses by moment 5", loc="left", fontweight="bold", pad=48)
ax.text(
    0,
    1.015,
    "Observed arithmetic only: distinct nonzero entries, height ≤ 12, size 11, B = −A",
    transform=ax.transAxes,
    fontsize=11,
    color=MUTED,
)
ax.grid(axis="y", color="#DDE2E0", linewidth=0.8)
ax.set_axisbelow(True)
for spine in ("top", "right", "left"):
    ax.spines[spine].set_visible(False)
ax.spines["bottom"].set_color("#C7CFCC")
ax.tick_params(axis="x", length=0, pad=10)
ax.tick_params(axis="y", length=0)
ax.text(
    0.995,
    0.96,
    "Moments 7 and 9 also have zero survivors.\nNo inference about asymmetric or higher-height solutions.",
    transform=ax.transAxes,
    ha="right",
    va="top",
    fontsize=10,
    color=MUTED,
)
fig.savefig(FIGURES / "pte_m11_survivor_funnel.png", dpi=180, bbox_inches="tight")
fig.savefig(FIGURES / "pte_m11_survivor_funnel.svg", bbox_inches="tight")
plt.close(fig)

# Figure 2: conceptual evidence map; boxes are deliberately scope-labelled.
fig, ax = plt.subplots(figsize=(14, 9))
ax.set_xlim(0, 14)
ax.set_ylim(0, 9)
ax.axis("off")


def box(x, y, w, h, title, body, color):
    patch = FancyBboxPatch(
        (x, y), w, h,
        boxstyle="round,pad=0.035,rounding_size=0.13",
        linewidth=1.5,
        edgecolor=color,
        facecolor="white",
    )
    ax.add_patch(patch)
    ax.text(x + 0.25, y + h - 0.35, title, fontsize=11.5, fontweight="bold", color=color, va="top")
    ax.text(x + 0.25, y + h - 0.85, body, fontsize=10.5, color=INK, va="top", linespacing=1.45)
    return patch


def arrow(start, end, color=MUTED):
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle="-|>", mutation_scale=13, linewidth=1.2, color=color, alpha=0.75))


ax.text(0.2, 8.65, "Size-11 PTE: evidence has boundaries", fontsize=23, fontweight="bold", color=INK)
ax.text(0.2, 8.2, "Each result answers a different question; none may be silently promoted to universal nonexistence.", fontsize=11.5, color=MUTED)

box(4.55, 5.95, 4.9, 1.55, "OPEN FRONTIER", "No ideal integer solution of size 11 is known.\nExistence remains unresolved.", CORAL)
box(0.35, 3.45, 4.0, 1.75, "LITERATURE · SYMMETRIC", "No symmetric integer solution\nwith height ≤ 3500.\nDoes not cover asymmetric solutions.", BLUE)
box(5.0, 3.45, 4.0, 1.75, "FORMAL IMPLICATION", "31 | C′₁₁ and C₁₁(A,−A)=−2∏a.\nTherefore symmetric height ≥ 31,\neven with repeated entries.", PURPLE)
box(9.65, 3.45, 4.0, 1.75, "OBSERVED · TINY SEARCH", "2,496,144 candidates checked.\nZero survive moments 1, 3, 5.\nDistinct entries, height ≤ 12 only.", TEAL)
box(0.35, 0.45, 4.0, 1.75, "OBSERVED · LOCAL CONTROLS", "Modulo 23 and 29, both published\ncontrols match all moments 1–10.\nThese are finite-field solutions.", TEAL)
box(5.0, 0.45, 4.0, 1.75, "OBSERVED · QUADRATIC", "Two published real-quadratic witnesses\nverify exactly through order 10.\nThey are not integer solutions.", TEAL)
box(9.65, 0.45, 4.0, 1.75, "RELATED INTEGER WITNESSES", "Two size-10 witnesses and one size-12\nwitness independently verify exactly.\nThey do not settle size 11.", BLUE)

arrow((2.35, 5.2), (5.45, 6.15))
arrow((7.0, 5.2), (7.0, 5.95))
arrow((11.65, 5.2), (8.55, 6.15))
ax.text(0.25, 2.85, "Positive and negative evidence coexist in different domains and scopes.", fontsize=11, color=MUTED, style="italic")

fig.savefig(FIGURES / "pte_m11_evidence_map.png", dpi=180, bbox_inches="tight")
fig.savefig(FIGURES / "pte_m11_evidence_map.svg", bbox_inches="tight")
plt.close(fig)

print(FIGURES / "pte_m11_survivor_funnel.png")
print(FIGURES / "pte_m11_evidence_map.png")
