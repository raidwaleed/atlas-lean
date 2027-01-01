# Trapping box for HANDY-type trajectories

Let $B,C,E:\mathbb{R}\to\mathbb{R}$ be functions that are positive and differentiable at every $t\ge0$, and let $B_4$ and $C_5$ be real numbers such that, for every $t\ge0$:

- **H$_4$** if $B(t)\ge B_4$, then $B'(t)<0$;
- **H$_5$** if $B(t)\le B_4$ and $C(t)+E(t)\ge C_5$, then $C'(t)\le0$ and $E'(t)\le0$.

If $(B(0),C(0),E(0))$ lies in the box $[0,B_4]\times[0,C_5]^2$, then $(B(t),C(t),E(t))$ lies in this box for every $t\ge0$. In particular, $B$, $C$ and $E$ are bounded on $[0,\infty)$.

The derivative at $t=0$ is the two-sided one.

See [H$^*$ trajectories in HANDY-type models](h-star-trajectories-in-handy-type-models.md) for the meaning of the letters and for the use of boundedness as a hypothesis.

## Remarks

If $B(t_0)\le B_4$ at some time $t_0\ge0$, then $B$, $C$ and $E$ are bounded on $[0,\infty)$ wherever the trajectory starts: the statement above, from $t_0$ on and with $\max\{C_5,C(t_0),E(t_0)\}$ in place of $C_5$, bounds them after $t_0$, and they are continuous before. If $B(t)>B_4$ for every $t\ge0$, then $B$ decreases and is bounded, but $C$ and $E$ can be unbounded: take $B_4>0$, any $C_5$, $B(t)=B_4+e^{-t}$ and $C(t)=E(t)=1+t$. This is derived here and is not part of the formal statement.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Section 2 (H model, hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), <https://doi.org/10.48550/arXiv.1908.02870>.
