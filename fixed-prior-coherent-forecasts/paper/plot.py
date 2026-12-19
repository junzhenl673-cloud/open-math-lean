"""Vector illustration of the proved formula; neither the plot nor a numerical LP is a proof."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from pathlib import Path
plt.rcParams.update({"font.family":"DejaVu Sans","font.size":9,"pdf.fonttype":42})
t,d=0.6,0.4
M=2*d/(1+d)
l=np.linspace(0,d,501)
P=lambda x:2*x*(t+x)/(t+2*x)
D=lambda x:2*x/(t+2*x)
u=d-np.sqrt(max(2-3*t,0)/2)
a,b=P(u),min(M,1-M)
p=np.linspace(0,1,2001);q=np.minimum(p,1-p)
F=lambda q:(t+q-np.sqrt(t*t+q*q))/t
s=t/(t*t+2*t*u+2*u*u)
v=np.where(q<=a,F(q),np.where(q<b,2*u*u/(t*t+2*t*u+2*u*u)+s*q,M))
fig,ax=plt.subplots(figsize=(6.6,2.55))
ax.plot(P(l),D(l),"--",lw=1.5,color="#69969d",label="one extremal family")
ax.plot(1-P(l),D(l),":",lw=1.8,color="#9c7584",label="reflected family")
ax.plot(p,v,lw=2.15,color="#202b45",label="exact maximum")
for xx,yy,label,offset in [(a,F(a),r"$(a,F(a))$",(0,8)),(b,M,r"$(b,M)$",(-36,7))]:
    ax.scatter([xx],[yy],marker="o",s=22,color="#202b45",zorder=5)
    ax.annotate(label,(xx,yy),xytext=offset,textcoords="offset points",fontsize=8)
ax.set(xlim=(0,1),ylim=(0,.67),xlabel="Event prior  $p$",ylabel="Disagreement probability")
ax.set_xticks([0,.25,.5,.75,1]);ax.set_yticks([0,.2,.4,.6])
ax.spines[["top","right"]].set_visible(False);ax.grid(axis="y",alpha=.18)
ax.legend(loc="lower center",bbox_to_anchor=(.5,.02),ncol=3,fontsize=7,frameon=False,columnspacing=1.1,handlelength=2)
fig.tight_layout(pad=.5)
fig.savefig(Path(__file__).parent/"fixed-prior-envelope.pdf",bbox_inches="tight")
