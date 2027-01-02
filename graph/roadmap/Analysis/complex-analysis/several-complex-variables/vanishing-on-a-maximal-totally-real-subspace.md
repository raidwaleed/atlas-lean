# A holomorphic function on a connected open subset of $\mathbb C^n$ that vanishes on a nonempty open piece of a maximal totally real subspace is zero

Let $n\ge1$, and let $M\subseteq\mathbb C^n$ be a maximal totally real subspace: a real linear subspace of real dimension $n$ with $M\cap iM=\{0\}$. Let $\Omega\subseteq\mathbb C^n$ be open and connected, and let $E\subseteq M\cap\Omega$ be nonempty and open in the relative topology of $M$. If $f:\Omega\to\mathbb C$ is holomorphic and $f(z)=0$ for every $z\in E$, then $f(z)=0$ for every $z\in\Omega$.

## Remarks

On $\mathbb C^2$ the function $f(z)=z_2$ is not zero, but it vanishes on $\mathbb R\times\{0\}$, which is totally real of real dimension $1$, and on $\mathbb C\times\{0\}$, which has real dimension $2$ and is not totally real. This is not part of the statement.

## Expansion

*Reduction to $\mathbb R^n$.* Let $v_1,\ldots,v_n$ be a basis of $M$ over $\mathbb R$. These vectors are linearly independent over $\mathbb C$: if $\sum_j(a_j+ib_j)v_j=0$ with real $a_j,b_j$, then $x=\sum_ja_jv_j$ and $y=\sum_jb_jv_j$ are in $M$ and $x=-iy$, so $x\in M\cap iM$, hence $x=y=0$ and all $a_j$ and $b_j$ are $0$. So $T(w)=\sum_jw_jv_j$ is a complex linear isomorphism of $\mathbb C^n$ with $T(\mathbb R^n)=M$. The function $g=f\circ T$ is holomorphic on the connected open set $\Omega'=T^{-1}(\Omega)$ and vanishes on $E'=T^{-1}(E)$, a nonempty open subset of $\mathbb R^n$.

*Vanishing near a point.* Fix $p\in E'$ and choose $\rho>0$ such that $\Omega'$ contains the ball $B=\{z\in\mathbb C^n:\|z-p\|<\rho\}$ for the Euclidean norm, and $E'$ contains $B\cap\mathbb R^n$. Let $z=p+x+iy\in B$ with $x,y\in\mathbb R^n$. The set $D=\{t\in\mathbb C:\|x+ty\|<\rho\}$ is open and convex. It contains $i$, because $z\in B$, and it contains $0$, because $\|x\|\le\|x+iy\|$. The function $\varphi(t)=g(p+x+ty)$ is holomorphic on $D$. For real $t\in D$ the point $p+x+ty$ is in $B\cap\mathbb R^n$, so $\varphi(t)=0$. By the identity theorem in one variable $\varphi$ vanishes on $D$, and $g(z)=\varphi(i)=0$. So $g$ vanishes on $B$.

*Conclusion.* By the identity theorem on the connected open set $\Omega'$, the function $g$ is zero there, and $f=g\circ T^{-1}$ is zero on $\Omega$. This is the proof, and it is not part of the statement.

- Source-check: look in Lebl's notes for uniqueness from the real coordinate slice, which is the case $M=\mathbb R^n$, and in the book of Baouendi, Ebenfelt and Rothschild for maximal totally real subspaces or submanifolds; compare the statement with them and give the places.

## Depends on

- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic on $\Omega$ means complex differentiable at every point of $\Omega$.
- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Identity theorem for a sequence of zeros](../cauchy-theory/isolated-singularities-laurent-series-and-residues/local-normal-form-of-holomorphic-functions/identity-theorem-for-a-sequence-of-zeros.md)
- [Holomorphic maps on a connected manifold that agree on a nonempty open set are equal](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-eq-on-of-is-open.md)
- [Fréchet derivative of a composition](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=104), v4.5 (December 9, 2026), §3.1, Lemma 3.1.2, p. 104, for uniqueness from the real coordinate slice (not read; unverified).
- M. S. Baouendi, P. Ebenfelt and L. P. Rothschild, *Real Submanifolds in Complex Space and Their Mappings*, Princeton Mathematical Series 47, Princeton University Press, 1999 (not read; unverified).
