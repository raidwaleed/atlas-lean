# Distance to a finite-dimensional subspace by Gram determinants

Let $V$ be an inner product space over $\mathbb K=\mathbb R$ or $\mathbb C$, complete or not, with the inner product linear in its second argument and with the norm $\|v\|=\sqrt{\langle v,v\rangle}$. For $v_1,\dots,v_m\in V$ let $\Gamma(v_1,\dots,v_m)$ be the determinant of the $m\times m$ [Gram matrix](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/recording-pairwise-inner-products.md) with entries $\langle v_i,v_j\rangle$; for $m=0$ this determinant is $1$.

Let $n\ge0$, let $u_1,\dots,u_n\in V$ be linearly independent over $\mathbb K$, let $U$ be their linear span, and let $x\in V$. Then $\Gamma(u_1,\dots,u_n)\ne0$, and the distance $\operatorname{dist}(x,U)=\inf_{u\in U}\|x-u\|$ satisfies

$$
\operatorname{dist}(x,U)^2=\frac{\Gamma(u_1,\dots,u_n,x)}{\Gamma(u_1,\dots,u_n)}.
$$

## Expansion

Let $G$ be the Gram matrix of $u_1,\dots,u_n$. It is positive definite, because these vectors are linearly independent. So $Gc=0$ for a column $c\in\mathbb K^n$ implies $c^*Gc=0$ and $c=0$. Hence $G$ is invertible and $\Gamma(u_1,\dots,u_n)=\det G\ne0$.

The subspace $U$ is finite-dimensional, so it is complete and has an orthogonal projection. Let $p=\sum_{i=1}^nc_iu_i$ be the projection of $x$ onto $U$, and let $z=x-p$. Then $z$ is orthogonal to $U$, and $\operatorname{dist}(x,U)=\|z\|$.

Let $S$ be the $(n+1)\times(n+1)$ matrix that agrees with the identity matrix except in its last column, which is $(c_1,\dots,c_n,1)^{\mathsf T}$. Put $w_i=u_i$ for $i\le n$ and $w_{n+1}=z$. The $j$-th vector of the list $u_1,\dots,u_n,x$ is $\sum_kS_{kj}w_k$, since $x=\sum_ic_iu_i+z$. So the Gram matrix of $u_1,\dots,u_n,x$ is $S^*WS$, where $W$ is the Gram matrix of $u_1,\dots,u_n,z$. The top left $n\times n$ block of $S$ is the identity matrix, the entries below it are $0$ and the last diagonal entry is $1$, so the formula for the determinant of a block matrix gives $\det S=\det S^*=1$. Hence $\Gamma(u_1,\dots,u_n,x)=\det W$. Since $z$ is orthogonal to every $u_i$,

$$
W=\begin{pmatrix}G&0\\0&\|z\|^2\end{pmatrix},\qquad \det W=\det(G)\,\|z\|^2=\Gamma(u_1,\dots,u_n)\,\operatorname{dist}(x,U)^2 .
$$

Division by $\Gamma(u_1,\dots,u_n)\ne0$ gives the formula. For $n=0$ it says that $\operatorname{dist}(x,\{0\})^2=\langle x,x\rangle$. This proof is not part of the statement.

- Source-check: look in Davis's book for the distance to a finite-dimensional subspace as a quotient of Gram determinants, compare the statement with it and give the place.

## Depends on

- [Positive-definite real or complex inner product](../inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Recording pairwise inner products](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/recording-pairwise-inner-products.md): the Gram matrix
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Positive definiteness of a Gram matrix and linear independence](../../../LinearAlgebra/positive-definite-matrices/gram-matrices/positive-definiteness-of-a-gram-matrix-and-linear-independence.md)
- [Finite-dimensional subspaces are complete](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [A complete subspace has an orthogonal projection](../of-complete-space.md)
- [Distance to a subspace as the norm of the projection residual](../derivatives-of-the-norm/inf-dist-eq-norm-sub-star-projection.md)
- [Determinant of a matrix product](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/det-mul.md)
- [Determinant with an invertible top left block](../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/schur-complements/determinant-with-an-invertible-top-left-block.md): for the determinants of $S$ and $S^*$, with one off-diagonal block $0$, and of $W$, with both off-diagonal blocks $0$

## Sources

- P. J. Davis, *Interpolation and Approximation*, Blaisdell, 1963 (not read; unverified).
