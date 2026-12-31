# Stability of operator K-theory under tensoring with the compact operators

Let $A$ be a complex C-star algebra, possibly zero or without unit, and let $\mathcal K$ be the C-star algebra of the compact operators on $\ell^2(\mathbb N)$. Let $A\otimes\mathcal K$ be the [spatial tensor product](cstar-tensor-products.md), and let $p\in\mathcal K$ be an orthogonal projection of rank one. Then the star homomorphism

$$
\kappa_p\colon A\longrightarrow A\otimes\mathcal K,\qquad a\longmapsto a\otimes p,
$$

induces isomorphisms

$$
K_0(A)\longrightarrow K_0(A\otimes\mathcal K),\qquad K_1(A)\longrightarrow K_1(A\otimes\mathcal K)
$$

between the groups defined in [Relative operator K0](relative-operator-k-zero.md) and in [Stable invertible homotopy and operator K1](stable-invertible-homotopy-k1.md), and these isomorphisms do not depend on $p$.

## Expansion

Write $S=A\otimes\mathcal K$, let $e_{ij}\in\mathcal K$ be the matrix units of the standard basis, numbered from $1$, and for $n\ge1$ let $j_n\colon M_n(A)\to S$ be the injective star homomorphism $(a_{ij})\mapsto\sum a_{ij}\otimes e_{ij}$. The images $S_n$ of the $j_n$ increase and their union is dense in $S$. Let $c_n\colon A\to M_n(A)$ send $a$ to the matrix with the entry $a$ at the place $(1,1)$ and the other entries $0$, so that $j_nc_n=\kappa_{e_{11}}$. A superscript $+$ denotes the forced unitization, and a projection over a C-star algebra is a self-adjoint idempotent square matrix with entries in it.

1. *Homotopy.* Point-norm homotopic star homomorphisms induce the same map on $K_1$, and also on $K_0$: an element of $K_0(A)$ is a difference $[E]-[F]$ of classes of projections over $A^+$, a homotopy carries each of them to a norm-continuous path of projections, and the end points of such a path are Murray–von Neumann equivalent. Two projections of rank one in $\mathcal K$ are joined by a norm-continuous path of such projections, since unit vectors are joined by a path of unit vectors. Such a path $p_t$ gives a point-norm homotopy, because $\|a\otimes p_s-a\otimes p_t\|=\|a\|\,\|p_s-p_t\|$. So $\kappa_p$ induces the same maps for all $p$, and one may take $p=e_{11}$.
2. *Matrices, for $K_0$.* The unital inclusion of $M_n(A)^+$ in $M_n(A^+)$ lets one read a matrix over $M_n(A)^+$ as a larger matrix over $A^+$. A scalar part $\lambda$ becomes $n$ diagonal copies of $\lambda$, so this induces a homomorphism $\theta_A\colon K_0(M_n(A))\to K_0(A)$, natural in $A$. If $E$ is an idempotent over $A^+$ with scalar part $\lambda$, then $c_n^+(E)$ is read as the block sum of $E$ and $n-1$ copies of $\lambda$, up to a permutation of the basis. In a difference $[E]-[F]$ in $K_0(A)$ the scalar parts of $E$ and $F$ have the same class, so $\theta_A(c_n)_*$ is the identity. By naturality $(c_n)_*\theta_A=\theta_{M_n(A)}\gamma_*$, where $\gamma\colon M_n(A)\to M_n(M_n(A))$ applies $c_n$ to each entry. The corner embedding of the algebra $M_n(A)$ into $M_n(M_n(A))$ is $\gamma$ followed by conjugation with the unitary permutation matrix in $M_{n^2}(\mathbb C)$ that exchanges the two indices. This unitary is joined to $1$ by a path of unitary matrices, so the two homomorphisms are homotopic. Hence $(c_n)_*\theta_A$ is the identity by the first computation, applied to the algebra $M_n(A)$, and $(c_n)_*$ is an isomorphism on $K_0$. On $K_1$ it is one by the matrix stability of $K_1$.
3. *Finite stages, for $K_0$.* Two projections are algebraically equivalent exactly when they are Murray–von Neumann equivalent, so one may speak of equivalent projections. A class in $K_0(S)$ is a difference of classes of two projections of one size over $S^+$. Each of the two is at distance less than $1$ from a projection over some $S_n^+$, with one $n$ for the two, and is therefore equivalent to it over $S^+$, with equivalent scalar parts; so the class comes from $K_0(S_n)$. Suppose that $[E]-[F]$ in $K_0(S_n)$, with projections $E$ and $F$ of one size, becomes $0$ in $K_0(S)$. Then there is a projection $G$ over $S^+$ such that $E\oplus G$ and $F\oplus G$ are equivalent. Add $1-G$, whose block sum with $G$ is equivalent to an identity matrix $1_r$: then $E\oplus1_r$ and $F\oplus1_r$ are equivalent over $S^+$. The equivalence already holds over $S_k^+$ for some $k\ge n$, and $[E]-[F]$ becomes $0$ in $K_0(S_k)$.
4. *Finite stages, for $K_1$.* A class in $K_1(S)$ is given by an invertible matrix $1+x$ with $x$ over $S$. A matrix $x'$ over some $S_n$ that is close enough to $x$ gives an invertible $1+x'$, joined to $1+x$ by the segment between them; its inverse has the form $1+y$ with $y$ over $S_n$, since a C-star subalgebra with the same unit contains the inverses of its elements that are invertible in the larger algebra. So the class comes from $K_1(S_n)$. If $1+x$ with $x$ over $S_n$ has the class $0$ in $K_1(S)$, then after an enlargement of the matrices there is a path of invertible matrices $1+x_t$, with $x_t$ over $S$, from $1+x$ to $1$. Replace finitely many intermediate points of the path by nearby points over one $S_k$ with $k\ge n$, keep the end points, and join neighbours by segments. With points close enough together this is a path of matrices over $S_k^+$ with scalar part $1$ that are invertible, with inverses over $S_k^+$ as before, so the class of $1+x$ is $0$ in $K_1(S_k)$.
5. *Conclusion.* Let $K_*$ be $K_0$ or $K_1$, and $\kappa=\kappa_{e_{11}}$. A class in $K_*(S)$ is $(j_n)_*y$ for some $n$ and $y$, and $y=(c_n)_*z$ by step 2, so it is $\kappa_*z$. Here $\kappa=j_1$. So if $\kappa_*z=0$, then step 3 or step 4, applied to the first stage, gives a $k$ for which $z$ becomes $0$ at the stage $k$, that is, $(c_k)_*z=0$, and $z=0$ by step 2.

This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Blackadar's book for the stability of $K_0$ and of $K_1$ under tensoring with the compact operators, compare the statement with it and give the place.

## Depends on

- [Spatial and maximal C-star tensor products](cstar-tensor-products.md)
- [Relative operator K0](relative-operator-k-zero.md)
- [The induced map on relative operator K0](map-on-relative-operator-k-zero.md)
- [Stable invertible homotopy and operator K1](stable-invertible-homotopy-k1.md)
- [Functoriality and homotopy invariance of operator K1](functoriality-and-homotopy-invariance-of-operator-k1.md)

## Proof depends on

- [Matrix stability of operator K1](matrix-stability-of-operator-k1.md)
- [Unitization preserves point-norm homotopy](../homotopy/unitization.md)
- [Operator K1 from invertible matrices with scalar part one](operator-k1-from-matrices-with-scalar-part-one.md)
- [Idempotents are conjugate to projections](../idempotent/exists-is-star-projection-is-conj.md)
- [Comparing stable idempotents and projections](comparison-of-stable-idempotents-and-projections.md), for the equality of algebraic and Murray–von Neumann equivalence on projections
- [Murray Von Neumann Equivalent of path](../homotopy/murray-von-neumann-equivalent-of-path.md)
- [Murray Von Neumann Equivalent of norm sub lt one](../homotopy/murray-von-neumann-equivalent-of-norm-su.md)
- [Projection approximation in a dense directed family](../exists-stage-projection-near.md)
- [Projection equivalence occurs at a later stage](../exists-later-stage-murray-von-neumann-eq.md)
- [Spectral permanence for closed unital star-subalgebras of a C*-algebra](../../banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-spectral-permanence.md)

## Sources

- B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press, 1998 (not read; unverified).
