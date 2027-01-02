# Equivariant odd bracket with two alternating flavor tensors

For an integer $\mathcal N\ge 1$, take $\mathcal N$ copies of each Weyl spinor in the
[four-dimensional $\mathcal N=1$ super-Poincaré algebra](super-poincare-lie-superalgebra.md).
Use the metric $\eta=\operatorname{diag}(1,-1,-1,-1)$ and the matrices
$\sigma^0,\sigma^1,\sigma^2,\sigma^3$ given by the identity and the three unscaled Pauli matrices.
Write $T$ for the translation ideal with basis $P_0,\ldots,P_3$ in the complexified Poincaré algebra $\mathfrak p_{\mathbb C}$.

Let $\mathfrak z$ be the complex vector space with basis consisting of the two independent families
$Z^{IJ}$ and $\bar Z_{IJ}$ for $1\le I\lt J\le\mathcal N$. Extend each family by antisymmetry in the flavor
indices $I,J$ and put $Z^{II}=\bar Z_{II}=0$. Set

$$
\mathfrak g=\mathfrak p_{\mathbb C}\oplus\mathfrak z,\qquad
V=\bigoplus_{I=1}^{\mathcal N}(S^I\oplus\bar S_I).
$$

Here $\mathfrak z$ is central in $\mathfrak g$. On the complex module $V$, the Lorentz algebra acts by the
left and right Weyl representations on $S^I$ and $\bar S_I$, respectively, and $T\oplus\mathfrak z$ acts by zero.
Write $Q^I_\alpha$ and $\bar Q_{I\dot\alpha}$ for the corresponding basis vectors. Spinor indices $\alpha,\beta$
range over $1,2$ and dotted indices over $\dot1,\dot2$.
Use alternating forms with $\varepsilon_{12}=\varepsilon_{\dot1\dot2}=1$.

There is a unique symmetric complex bilinear map $B:V\times V\to T\oplus\mathfrak z$ with

$$
\begin{aligned}
B(Q^I_\alpha,\bar Q_{J\dot\beta})&=2\delta^I_J\sum_{\mu=0}^3\sigma^\mu_{\alpha\dot\beta}P_\mu,\\
B(Q^I_\alpha,Q^J_\beta)&=\varepsilon_{\alpha\beta}Z^{IJ},\\
B(\bar Q_{I\dot\alpha},\bar Q_{J\dot\beta})&=\varepsilon_{\dot\alpha\dot\beta}\bar Z_{IJ}.
\end{aligned}
$$

Here $\delta^I_J$ is the Kronecker delta. The map is $\mathfrak g$-equivariant: for $X\in\mathfrak g$ and $u,v\in V$,

$$
[X,B(u,v)]=B(X\cdot u,v)+B(u,X\cdot v).
$$

## Depends on

- [Module over a semiring](../../../../Algebra/modules/module.md), for the underlying complex vector spaces
- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md), for the Poincaré algebra and the two Weyl actions
- [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md)

## Proof depends on

- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md), for equivariance of the mixed bracket

## Sources

- A. Bilal, "Introduction to Supersymmetry", LPTENS-01/04 lecture notes ([arXiv:hep-th/0101055v1](https://arxiv.org/abs/hep-th/0101055v1)) (2001), §3.1, equations (3.1)–(3.3) (not read; unverified), for the conventions on the extended algebra and its antisymmetric central charges.
- The symmetry and equivariance of the pairing are derived here.
