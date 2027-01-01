# Elite-dominated HANDY model

The parameters of the model are constants $\sigma>0$ and $\xi_1<0<\xi_2$, and functions $\lambda,\gamma,\varepsilon,\rho,\nu,\kappa:\mathbb{R}\to\mathbb{R}$ of the time $t$. These functions are $C^1$ and bounded, with bounded derivatives, and

$$
\inf\lambda,\ \inf\gamma,\ \inf\varepsilon,\ \inf\rho,\ \inf\nu>0,\qquad \inf\kappa>1.
$$

A state $(B_{\mathrm{Env}},B_{\mathrm{Stor}},C,E)\in\mathbb{R}^4$ lists wild food, stored food, Commoners and Elites. The *Elite-dominated HANDY model* with these parameters is the system

$$
\begin{aligned}
B_{\mathrm{Env}}'&=\gamma B_{\mathrm{Env}}\Big(1-\frac{B_{\mathrm{Env}}}{\lambda}\Big)-\nu B_{\mathrm{Env}}C,\\
B_{\mathrm{Stor}}'&=\nu B_{\mathrm{Env}}C-\sigma(C+\kappa E)\min\{1,Z\}-\varepsilon B_{\mathrm{Stor}},\\
C'&=G(Z)\,C,\\
E'&=G(\kappa Z)\,E,
\end{aligned}
$$

where

$$
Z=\frac{B_{\mathrm{Stor}}/\rho}{C+\kappa E},\qquad G(z)=\xi_1+(\xi_2-\xi_1)\min\{1,z\},
$$

and $\lambda,\gamma,\varepsilon,\rho,\nu,\kappa$ are evaluated at $t$. By convention $Z=0$ when $C+\kappa E=0$. Constant parameters $\lambda,\gamma,\varepsilon,\rho,\nu>0$ and $\kappa>1$ are the special case of constant functions.

See [Population collapse along positive trajectories of the Elite-dominated HANDY model](population-collapse-along-positive-trajectories-of-the-elite-dominated-handy-model.md) for the long-time behaviour of its solutions.

## Remarks

The source's claims beyond the statement above. The HANDY model of Motesharrei, Rivas and Kalnay couples a human population, split into Commoners, who produce wealth, and Elites, who consume it at a higher rate, to natural resources and accumulated wealth. The model above is the source's Elite-dominated variant of HANDY. It adds a decay rate for stored food. Both per capita change rates, $G(Z)$ for the Commoners and $G(\kappa Z)$ for the Elites, have the same maximum $\xi_2$, and for $Z\ge0$ also the same minimum $\xi_1$. The source calls the model with time-dependent parameters HANDY$^*$.

## Sources

- Naghmeh Akhavan, James A. Yorke, "Population collapse in Elite-dominated societies: A differential equations model without differential equations", arXiv:1908.02870 (2019), Section 2 (H model, hypotheses H$_1$–H$_3$, H$_B$, H$_Z$, H$^*_1$–H$^*_2$, H$_4$–H$_5$), Proposition 1, Theorems 2–3, Propositions 4–5, Theorem 6 and Proposition 8, <https://doi.org/10.48550/arXiv.1908.02870>.
