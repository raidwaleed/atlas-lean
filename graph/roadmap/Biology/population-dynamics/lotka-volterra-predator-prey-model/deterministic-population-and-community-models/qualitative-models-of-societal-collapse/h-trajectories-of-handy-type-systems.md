# H trajectories of HANDY-type systems

A state $(B,C,E)\in\mathbb{R}^3$ lists the total food resources $B$, the Commoners $C$ and the Elites $E$. Let $R_B,R_C,R_E:\mathbb{R}^3\to\mathbb{R}$ be functions of the state, called the per capita rates. The generic HANDY-type system with these rates is

$$
B'=B\,R_B(B,C,E),\qquad C'=C\,R_C(B,C,E),\qquad E'=E\,R_E(B,C,E).
$$

A function $t\mapsto(B(t),C(t),E(t))$ from $\mathbb{R}$ to $\mathbb{R}^3$ is called an *H trajectory* of this system if $B(t),C(t),E(t)>0$ for all $t\ge0$ and the following conditions hold:

- **H$_1$** the rates $R_B,R_C,R_E$ are $C^1$ on $\mathbb{R}^3$, and $(B,C,E)$ is differentiable and satisfies the three equations at every $t\ge0$;
- **H$_2$** (mild shortage) $R_E>0$ at every state with nonnegative coordinates where $R_C=0$;
- **H$_3$** (Elite domination) $E'(t)/E(t)\ge C'(t)/C(t)$ for all $t\ge0$;
- **H$_B$** there is a number $K$ with $B(t),C(t),E(t)\le K$ for all $t\ge0$;
- **H$_Z$** (dependence) if $C(t)\to0$ as $t\to\infty$, then $E(t)\to0$ as $t\to\infty$.

The derivative at $t=0$ is the two-sided one.

See [H$^*$ trajectories in HANDY-type models](h-star-trajectories-in-handy-type-models.md) for the version without a differential equation, and [H trajectories are H$^*$ trajectories](h-trajectories-are-h-star-trajectories.md) for the relation between the two.

## Remarks

The source's claims beyond the statement above. The analysis replaces the explicit equations of the [Elite-dominated HANDY model](elite-dominated-handy-model.md) by this generic system.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Section 2 (H model, hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), <https://doi.org/10.48550/arXiv.1908.02870>.
