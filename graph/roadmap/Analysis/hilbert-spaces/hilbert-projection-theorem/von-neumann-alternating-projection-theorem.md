# Von Neumann's alternating projection theorem for two closed subspaces of a Hilbert space

Let $H$ be a real or complex Hilbert space, let $M$ and $N$ be closed linear subspaces of $H$, and let $P$, $Q$ and $E$ be the orthogonal projections of $H$ onto $M$, onto $N$ and onto the closed subspace $M\cap N$. Then, for every $x\in H$,

$$
\lim_{n\to\infty}\|(PQ)^n x-Ex\|=0.
$$

## Remarks

The convergence is stated for each vector $x$, not in the operator norm. See [Sharp decay for alternating projections onto two parity subspaces](sharp-decay-for-two-parity-projections.md) for two closed subspaces of $L^2(\mathbb R;\mathbb C)$ for which $(PQ)^nx$ tends to $0$ for every $x$, while $(PQ)^n$ has operator norm $1$ for every $n\ge1$.

## Expansion

Put $P_j=Q$ for odd $j$ and $P_j=P$ for even $j$. Let $A_0$ be the identity and $A_j=P_jP_{j-1}\cdots P_1$ for $j\ge1$. Fix $x\in H$ and put $x_j=A_jx$. Then $x_0=x$, $x_j=P_jx_{j-1}$ for $j\ge1$, and $x_{2n}=(PQ)^nx$.

*Norms.* A vector $v$ is the sum of the orthogonal vectors $P_jv$ and $v-P_jv$, so $\|P_jv\|\le\|v\|$. So the numbers $\|x_j\|$ do not increase with $j$, and $\|x_j\|^2$ converges to a real number $s$.

*Inner products.* Let $j,k\ge1$. Since $P$ and $Q$ are symmetric, $\langle x_j,x_k\rangle=\langle x,P_1\cdots P_jP_k\cdots P_1x\rangle$. If $j+k$ is even, then $P_j=P_k$ and $P_jP_k=P_k$, so the product $P_1\cdots P_jP_k\cdots P_1$ is an alternating product of $j+k-1$ factors $P$ and $Q$. If $j+k$ is odd, then one of $P_j$ and $P_k$ is $P$ and the other is $Q$, and the product is an alternating product of $j+k$ factors. In both cases the number of factors is odd and the rightmost factor is $P_1=Q$, so the product is $A_{2m-1}$, where $m$ is the least integer with $2m\ge j+k$. For $j=k=m$ this gives $\langle x,A_{2m-1}x\rangle=\|x_m\|^2$. Hence $\langle x_j,x_k\rangle=\|x_m\|^2$, a real number, and

$$
\|x_j-x_k\|^2=\|x_j\|^2+\|x_k\|^2-2\|x_m\|^2 .
$$

When $j$ and $k$ tend to infinity, so does $m$, and the right-hand side tends to $s+s-2s=0$. So $(x_j)$ is a Cauchy sequence, and it has a limit $y\in H$.

*The limit.* For $j\ge1$ the vector $x_j$ lies in $M$ if $j$ is even and in $N$ if $j$ is odd. Both subspaces are closed, and $(x_j)$ has infinitely many terms in each, so $y\in M\cap N$. Let $z\in M\cap N$. Then $Pz=Qz=z$, so $\langle x_j,z\rangle=\langle x_{j-1},P_jz\rangle=\langle x_{j-1},z\rangle$ for $j\ge1$, and by induction, starting from $x_0=x$, $\langle x_j,z\rangle=\langle x,z\rangle$ for every $j\ge0$. By the Cauchy–Schwarz inequality the inner product with $z$ is continuous, so $\langle y,z\rangle=\langle x,z\rangle$. Thus $y\in M\cap N$ and $x-y$ is orthogonal to $M\cap N$, so $Ex=Ey+E(x-y)=y$. This proof is not part of the statement.

- Source-check: look in von Neumann's book for the theorem on the alternating product of two projections, compare the statement with it and give the place.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Closed subspaces as ranges of orthogonal projections](closed-subspaces-and-ranges-of-orthogonal-projections.md): the orthogonal projection onto a closed subspace

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](closed-subspaces-and-ranges-of-orthogonal-projections.md): $P$, $Q$ and $E$ are symmetric, and the kernel of $E$ is the orthogonal complement of $M\cap N$
- [Cauchy–Schwarz inequality in an inner product space](../inner-product-spaces-and-their-completions/cauchy-schwarz.md): continuity of the inner product with a fixed vector

## Sources

- J. von Neumann, *Functional Operators, Volume II: The Geometry of Orthogonal Spaces*, Annals of Mathematics Studies 22, Princeton University Press, 1950 (not read; unverified).
