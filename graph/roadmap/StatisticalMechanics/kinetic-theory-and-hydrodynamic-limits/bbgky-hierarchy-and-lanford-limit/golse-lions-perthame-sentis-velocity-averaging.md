# Golse–Lions–Perthame–Sentis velocity-averaging compactness

Fix an integer $d\ge1$ and a real $\theta>0$, and write $T=\partial_t+v\cdot\nabla_x$, a derivative in the sense of distributions. All functions are complex-valued. Let $(g_n)$ be relatively weakly compact in

$$
L^1\big((0,\theta)\times\mathbb{R}^d_x\times\mathbb{R}^d_v\big),
$$

and suppose that $(Tg_n)$ is relatively weakly compact in the corresponding local $L^1$ space: each $Tg_n$ is a locally integrable function on $(0,\theta)\times\mathbb{R}^d_x\times\mathbb{R}^d_v$, and for every open set $U$ whose closure is a compact subset of this set, the restrictions of the $Tg_n$ to $U$ are relatively weakly compact in $L^1(U)$. If $(\psi_n)$ is bounded in

$$
L^\infty\big((0,\theta)\times\mathbb{R}^d_x\times\mathbb{R}^d_v\big)
$$

and converges almost everywhere to $\psi$, then the velocity averages

$$
\left(\int_{\mathbb{R}^d} g_n(t,x,v)\psi_n(t,x,v)\,dv\right)_n
$$

are relatively compact in $L^1((0,\theta)\times\mathbb{R}^d_x)$ for the norm topology.

Moreover, if $g_n\rightharpoonup g$ weakly in $L^1$, then

$$
\left\|
\int g_n\psi_n\,dv - \int g\psi\,dv
\right\|_{L^1((0,\theta)\times\mathbb{R}^d_x)}
\longrightarrow 0.
$$

## Proof sketch

The Dunford–Pettis criterion gives localization and uniform integrability of the weakly compact sequences. On a set of finite measure, Egorov's theorem replaces almost-everywhere convergence by uniform convergence off a set of arbitrarily small measure.

The proof uses [Dunford–Pettis weak compactness criterion](../../../Analysis/banach-spaces/duality-and-weak-topologies/dunford-pettis-compactness.md) and [Egorov's theorem on a finite-measure set](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/egorov-s-theorem/tendsto-uniformly-on-of-ae-tendsto.md).

## Sources

- P. Gérard, "Solutions globales du problème de Cauchy pour l'équation de Boltzmann (d'après R. J. DiPerna et P.-L. Lions)", *Séminaire Bourbaki* 1987–1988, Exp. 699, Astérisque 161–162 (1988), 257–281, §§6.1–6.2, Proposition 5 and Corollary 2, pp. 270–272, [Numdam](https://www.numdam.org/item/SB_1987-1988__30__257_0.pdf).
