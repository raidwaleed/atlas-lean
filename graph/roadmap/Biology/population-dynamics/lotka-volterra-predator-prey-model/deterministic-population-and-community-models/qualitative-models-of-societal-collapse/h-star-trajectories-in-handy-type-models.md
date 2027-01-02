# H$^*$ trajectories in HANDY-type models

Let $t\mapsto(B(t),C(t),E(t))$ be a function from $\mathbb{R}$ to $\mathbb{R}^3$, where $B$ stands for the total food resources, $C$ for the Commoners and $E$ for the Elites. It is called an *H$^*$ trajectory* if $B(t),C(t),E(t)>0$ for all $t\ge0$ and the following conditions hold:

- **H$^*_1$** (regularity) $B,C,E$ are differentiable at every $t\ge0$, their derivatives are bounded on $[0,\infty)$, and the per capita rates $B'/B$, $C'/C$, $E'/E$ are uniformly continuous on $[0,\infty)$;
- **H$^*_2$** there are $\varepsilon,\delta>0$ such that, for every $t\ge0$, $|C'(t)/C(t)|\le\delta$ implies $E'(t)/E(t)-C'(t)/C(t)>\varepsilon$;
- **H$_3$** (Elite domination) $E'(t)/E(t)\ge C'(t)/C(t)$ for all $t\ge0$;
- **H$_B$** there is a number $K$ with $B(t),C(t),E(t)\le K$ for all $t\ge0$;
- **H$_Z$** (dependence) if $C(t)\to0$ as $t\to\infty$, then $E(t)\to0$ as $t\to\infty$.

The derivative at $t=0$ is the two-sided one.

See [H trajectories of HANDY-type systems](h-trajectories-of-handy-type-systems.md) for the version with a differential equation, and [Trapping box for HANDY-type trajectories](trapping-box-for-handy-type-trajectories.md) for conditions that give H$_B$.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Section 2 (H model, hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), <https://doi.org/10.48550/arXiv.1908.02870>.
