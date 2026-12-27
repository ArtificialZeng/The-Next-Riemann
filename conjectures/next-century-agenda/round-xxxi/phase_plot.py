#!/usr/bin/env python3
"""Schematic 3-axis atlas, not a proof or a classified phase diagram."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from mpl_toolkits.mplot3d.art3d import Poly3DCollection
from pathlib import Path
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":10,"svg.hashsalt":"cfda-round-xxxi","svg.fonttype":"none"})
fig=plt.figure(figsize=(13,7.3),facecolor="white",layout="constrained")
gs=fig.add_gridspec(2,2,width_ratios=[1.32,1],height_ratios=[1,1])
ax=fig.add_subplot(gs[:,0],projection="3d")
for i in (0,1):
    for j in (0,1):
        ax.plot([0,1],[i,i],[j,j],color="#64748b",lw=.8)
        ax.plot([i,i],[0,1],[j,j],color="#64748b",lw=.8)
        ax.plot([i,i],[j,j],[0,1],color="#64748b",lw=.8)
faces=[[(1,0,0),(1,1,0),(1,1,1),(1,0,1)],
       [(0,1,0),(1,1,0),(1,1,1),(0,1,1)],
       [(0,0,1),(1,0,1),(1,1,1),(0,1,1)]]
for face in faces:
    ax.add_collection3d(Poly3DCollection([face],alpha=.14,facecolor="#dc2626",edgecolor="#ef4444",linewidth=.9))
# schematic restricted-class boundary, not a full-circuit surface
ax.add_collection3d(Poly3DCollection([[(0,0,1),(1,0,0),(1,1,0),(0,1,1)]],
    facecolor="#16a34a",edgecolor="#16a34a",linewidth=.9,alpha=.065,linestyle="--"))
ax.scatter([.5],[2/3],[.25],s=86,color="#2563eb",edgecolors="white",linewidth=1.5,depthshade=False)
ax.text(.51,.68,.29,"CFDA\n(open)",color="#1d4ed8",fontsize=10)
ax.set(xlim=(0,1),ylim=(0,1),zlim=(0,1),xlabel=r"$\alpha$  output exponent",ylabel=r"$\beta$  gate exponent",zlabel=r"$\gamma$  precision exponent")
ax.set_xticks([0,.5,1]);ax.set_yticks([0,.5,1]);ax.set_zticks([0,.5,1])
ax.view_init(elev=23,azim=-59)
ax.set_title("Unrestricted-circuit phase cube\nRed: failure walls; green: restricted-test boundary\n(unit coefficients; interior open)",fontsize=13,pad=14)
p=fig.add_subplot(gs[0,1])
p.add_patch(Polygon([(0,0),(1,0),(0,1)],closed=True,facecolor="#dcfce7",edgecolor="none"))
p.plot([0,1],[1,0],ls="--",color="#16a34a",lw=2)
p.scatter([.5],[.25],color="#2563eb",s=60,zorder=3)
p.text(.52,.27,"CFDA location")
p.text(.05,.12,"Proved for affine read-once DNF/CNF\nand rare-clause-count predicates",fontsize=10)
p.text(.58,.79,"Not classified",color="#64748b")
p.set(xlim=(0,1),ylim=(0,1),xlabel=r"$\alpha$",ylabel=r"$\gamma$",title="Restricted nonlinear classes (any gate axis)")
p.grid(alpha=.14)
p=fig.add_subplot(gs[1,1])
p.text(.035,.91,"Linear-axis failure walls",fontsize=13,weight="bold",transform=p.transAxes)
rows=[
("precision c = 1/2", "actual moment floor (six sites suffice at unit prefactor)"),
("precision c > 1−a", "deletion bias at N ≈ 2^(ad)"),
("quantum b > 1/2", "counted Grover, k = d+O(1) coordinates"),
("α = β = 1, a,b ≥ 1/2", "native deterministic subfield parity"),
("relaxed source only", "non-simple coboundary / repeated poles, small budgets"),
]
for j,(left,right) in enumerate(rows):
    y=.79-j*.15
    p.text(.035,y,left,weight="bold",color="#991b1b",transform=p.transAxes)
    p.text(.035,y-.063,right,color="#334155",transform=p.transAxes,fontsize=9)
p.set_axis_off()
fig.suptitle("CFDA: known positive regions and proven counterexample walls",weight="bold",fontsize=16)
out=Path(__file__).with_name("phase-diagram.svg")
fig.savefig(out,format="svg",metadata={"Date":None,"Creator":"CFDA phase atlas"})
print(out.name)
