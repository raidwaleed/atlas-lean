# The Kudla homomorphism

Let $F$, $\psi$, $D$, $\epsilon$, the $\epsilon$-Hermitian right $D$-vector spaces $U$ and the groups $\bar G(U)$ and $\bar J_U(V)$ be as on the page of [enhanced oscillator representations](enhanced-oscillator-representations.md), with $F$ non-archimedean, and let $W_U$ be the [group of Witt towers](anisotropic-representatives-and-inverses-in-enhanced-witt-towers.md) in $\widehat W^+_U$.

Let $U\ne0$ be split: $U=X\oplus Y$ with totally isotropic subspaces $X$ and $Y$. For $a\in\mathrm{GL}_D(X)$ let $m(a)\in G(U)$ be the isometry that preserves $Y$ and is $a$ on $X$, and let $|a|_X>0$ be the factor by which $a$ changes a Haar measure of $X$. Let $\bar M_X\subseteq\bar G(U)$ be the inverse image of $\{m(a)\}\cong\mathrm{GL}_D(X)$; it is $\mathrm{GL}_D(X)$ itself unless $U$ is symplectic. Write $|\bar m|_X=|a|_X$ if $\bar m\in\bar M_X$ lies over $m(a)$.

1. Let $\sigma=(V,\omega)\in\widehat W^+_U$. The continuous linear functionals $\lambda$ on $\omega$ with $\lambda(\omega(x,0)v)=\lambda(v)$ for all $x\in X\otimes_DV$ form a line. The group $\bar M_X$ acts on it by a continuous character $\kappa_\sigma$:

    $$
    \lambda(\omega(\bar m)v)=\kappa_\sigma(\bar m)\,\lambda(v)\qquad(\bar m\in\bar M_X).
    $$

2. The characters $\xi_{U,X}(\sigma)=\kappa_\sigma\,|\cdot|_X^{-\frac12\dim_DV}$ satisfy $\xi_{U,X}(\sigma_1+\sigma_2)=\xi_{U,X}(\sigma_1)\,\xi_{U,X}(\sigma_2)$ and $\xi_{U,X}(H_U)=1$. So they define a homomorphism $\xi_{U,X}$ from $W_U$ to the group of continuous characters $\bar M_X\to\mathbb C^\times$.
3. Let $U=U_1\oplus U_2$ be an orthogonal sum of split spaces, $U_1\ne0$, with $X=X_1\oplus X_2$ and $Y=Y_1\oplus Y_2$ for $X_i,Y_i\subseteq U_i$. For $t\in W_U$ the restriction of $\xi_{U,X}(t)$ to $\bar M_{X_1}$ is $\xi_{U_1,X_1}(r_{U_1,U}(t))$, for the [restriction homomorphism](restriction-of-witt-towers.md) $r_{U_1,U}$.

Now let $P$ be the $\epsilon$-Hermitian hyperbolic plane, with an isotropic vector $x_1$ and $X_1=x_1D$, so that $\bar M_{X_1}$ is $D^\times$ or, if $\epsilon=-1$ and $D=F$, the inverse image $\bar{D^\times}$ of $D^\times$ in $\bar G(P)$. The **Kudla homomorphism** is the homomorphism

$$
\xi_\infty(t)=\xi_{P,X_1}(t_P)\qquad(t=(t_U)_U\in W_\infty)
$$

from the [inverse limit](inverse-limit-of-the-groups-of-witt-towers.md) $W_\infty$ to the group of continuous characters of $\bar M_{X_1}$. It does not depend on the choice of $x_1$ and of a complement of $X_1$, up to the identification of the groups $\bar M_{X_1}$ by an isometry. Its kernel consists of the $t\in W_\infty$ for which $\xi_{U,X}(t_U)=1$ for every split $U\ne0$ and every $X$.

## Depends on

- [Enhanced oscillator representations](enhanced-oscillator-representations.md)
- [Witt towers of enhanced oscillator representations](witt-towers-of-enhanced-oscillator-representations.md)
- [Anisotropic representatives and inverses in enhanced Witt towers](anisotropic-representatives-and-inverses-in-enhanced-witt-towers.md), for the group of Witt towers
- [Restriction of Witt towers to a smaller Hermitian space](restriction-of-witt-towers.md)
- [The inverse limit of the groups of Witt towers](inverse-limit-of-the-groups-of-witt-towers.md)

## Proof depends on

- [Stone–von Neumann theorem for Heisenberg groups over local fields](../stone-von-neumann-theorem.md), for the irreducible smooth representation and its Schrödinger model

## Expansion

What is left is the comparison with the cited paper, where the Kudla homomorphism takes its values in the character group of a compact abelian group $K$ attached to $(F,D,\epsilon)$: that the characters $\xi_\infty(t)$ are unitary and are pulled back from such a group.

The page does not cover archimedean $F$. That case needs the inverse limit for archimedean $F$ and the smooth form of the Stone–von Neumann theorem with its Schrödinger model.

## Sources

- B. Sun and C.-B. Zhu, Conservation relations for local theta correspondence, arXiv:1204.2969v3 (2014), <https://arxiv.org/abs/1204.2969v3>: §4, pp. 21–29 (not read; unverified), for the Kudla homomorphism.
- The definition in this form and the proofs are given here.
