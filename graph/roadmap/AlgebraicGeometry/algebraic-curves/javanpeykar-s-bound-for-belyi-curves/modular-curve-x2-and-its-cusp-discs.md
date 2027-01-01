# The modular curve $X(2)$ and its cusp discs

Let $\mathbb H$ be the complex upper half-plane, with $\mathrm{SL}_2(\mathbb R)$, and so its subgroup $\mathrm{SL}_2(\mathbb Z)$, acting by Möbius transformations, and let

$$
\Gamma(2)=\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):a\equiv d\equiv1,\ b\equiv c\equiv0\bmod2\right\}.
$$

Let $Y(2)=\Gamma(2)\backslash\mathbb H$. For each of the three *cusps* $\kappa\in\{0,1,\infty\}$ fix $\gamma_\kappa\in\mathrm{SL}_2(\mathbb Z)$ with $\gamma_\kappa(\infty)=\kappa$, for example

$$
\gamma_\infty=\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad
\gamma_0=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
\gamma_1=\begin{pmatrix}1&-1\\1&0\end{pmatrix}.
$$

Let $\dot S_\infty=\{x+iy:-1\le x<1,\ y>\tfrac12\}$, and let $\dot B_\kappa$ be the image of $\dot S_\infty$ in $Y(2)$ under $\tau\mapsto\Gamma(2)\gamma_\kappa\tau$.

1. The group $\Gamma(2)/\{\pm1\}$ acts on $\mathbb H$ by a covering space action. So $Y(2)$ is a connected Riemann surface, and $\mathbb H\to Y(2)$ is a holomorphic covering.
2. The map $\dot S_\infty\to\dot B_\kappa$ is bijective, $\dot B_\kappa$ is open in $Y(2)$, and

    $$
    z_\kappa(\Gamma(2)\gamma_\kappa\tau)=\exp\bigl(\pi i\tau+\tfrac\pi2\bigr)\qquad(\tau\in\dot S_\infty)
    $$

    defines a biholomorphic map $z_\kappa$ from $\dot B_\kappa$ to the punctured unit disc.
3. Let $X(2)=Y(2)\cup\{0,1,\infty\}$ and $B_\kappa=\dot B_\kappa\cup\{\kappa\}$, and put $z_\kappa(\kappa)=0$. There is exactly one structure of a Riemann surface on $X(2)$ for which $Y(2)$ is an open subset with its given structure and the three maps $z_\kappa:B_\kappa\to B(0,1)$ onto the open unit disc are charts on open sets. With this structure $X(2)$ is compact and connected.
4. Every point of $X(2)$ lies in one of the sets $\{x\in B_\kappa:|z_\kappa(x)|<\tfrac13\}$. In particular the charts $(B_\kappa,z_\kappa)$ form an atlas of $X(2)$.

## Depends on

- [Principal congruence subgroups of SL₂(ℤ)](../../../GroupTheory/profinite-and-topological-groups/congruence-kernel-of-sl-2-z/principal-congruence-subgroup.md)
- [Covering space action](../../../Topology/algebraic-topology/deck-transformation-groups/covering-space-action.md)

## Proof depends on

- [Fundamental domain of the modular group](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/exists-smul-mem-half-open-and-eq.md), for items 3 and 4
- [A covering space action gives a normal covering of the orbit space](../../../Topology/algebraic-topology/deck-transformation-groups/orbit-projection-normal-covering.md), for item 1

## Expansion

- Source check: compare the choice of the matrices $\gamma_\kappa$ and the constant in the charts with the source below.
- A good expansion gives a page to items 1 and 2 and one to the gluing in item 3.

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §3.2, pp. 105–106, for the discs and their charts. The four items and their proof are derived here.
  The source asks for $\gamma_\kappa(\kappa) = \infty$, but its strips and
  charts need $\gamma_\kappa(\infty) = \kappa$: for $\kappa = 0$ the matrix
  $\begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}$ sends $0$ to $\infty$ and moves the strip near $1$.
