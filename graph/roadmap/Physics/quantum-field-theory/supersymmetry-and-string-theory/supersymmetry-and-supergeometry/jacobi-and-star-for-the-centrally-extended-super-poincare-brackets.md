# Jacobi identity and adjoint for the centrally extended super-Poincaré algebra

Let $\mathcal N\ge 1$ be an integer. Use the complex even algebra $\mathfrak g=\mathfrak p_{\mathbb C}\oplus\mathfrak z$,
its odd module $V$, and the [equivariant pairing $B$](equivariant-odd-bracket-with-two-alternating-flavor-tensors.md).
On $\mathfrak s_{\mathcal N}=\mathfrak g\oplus V$ take the complex bilinear bracket given by the Lie bracket on
$\mathfrak g$ and by

$$
[X,u]=-[u,X]=X\cdot u,\qquad [u,v]=\{u,v\}=B(u,v)
\quad(X\in\mathfrak g,\ u,v\in V).
$$

In particular the odd bracket is an anticommutator and the charges in $\mathfrak z$ commute with every generator.

This makes $\mathfrak s_{\mathcal N}$ a complex Lie superalgebra, the four-dimensional
$\mathcal N$-extended super-Poincaré algebra with central charges. For homogeneous elements $x,y,z$ of parities
$|x|,|y|,|z|\in\{0,1\}$ the super-Jacobi identity reads

$$
[x,[y,z]]=[[x,y],z]+(-1)^{|x||y|}[y,[x,z]].
$$

The adjoint for unitary representations fixes the translation generators $P_\mu$ and sends each real infinitesimal
Lorentz transformation $L$ to $-L$. It exchanges the two members of each pair

$$
Q^I_\alpha\longleftrightarrow\bar Q_{I\dot\alpha},\qquad
Z^{IJ}\longleftrightarrow\bar Z_{IJ}.
$$

These rules extend conjugate-linearly to a parity-preserving involution satisfying $[x,y]^*=[y^*,x^*]$
for all $x,y\in\mathfrak s_{\mathcal N}$. For $\mathcal N=1$, the charge space vanishes and the bracket and adjoint
are those of the [$\mathcal N=1$ super-Poincaré algebra](super-poincare-lie-superalgebra.md).

## Depends on

- [Equivariant odd bracket with two alternating flavor tensors](equivariant-odd-bracket-with-two-alternating-flavor-tensors.md), for the even algebra, its action, and the three odd brackets
- [Four-dimensional N = 1 super-Poincaré Lie superalgebra](super-poincare-lie-superalgebra.md), for the adjoint convention and the one-flavor specialization

## Proof depends on

- [Equivariant odd bracket with two alternating flavor tensors](equivariant-odd-bracket-with-two-alternating-flavor-tensors.md), for symmetry and equivariance
- [Pauli Matrix4](../../../relativity-and-mathematical-physics/lorentz-spinors-and-celestial-sphere/pauli-matrix4.md), for the Hermitian matrices in the mixed anticommutator

## Sources

- A. Bilal, "Introduction to Supersymmetry", LPTENS-01/04 lecture notes ([arXiv:hep-th/0101055v1](https://arxiv.org/abs/hep-th/0101055v1)) (2001), §3.1, equations (3.1)–(3.3) (not read; unverified), for the conventions on the extended algebra and its antisymmetric central charges.
- The super-Jacobi identity and the adjoint law are derived here from the one-flavor algebra and the equivariant pairing.
