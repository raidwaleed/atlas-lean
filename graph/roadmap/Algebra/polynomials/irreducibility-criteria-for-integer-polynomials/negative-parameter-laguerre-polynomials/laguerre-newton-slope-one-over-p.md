# A Laguerre Newton polygon edge of slope one over a prime

Let $n\ge1$ and $r\ge0$ be integers, and let $p$ be a prime satisfying $n/2<p<n-2$ and $r<p$. Write the [polynomial](../../univariate-polynomial-arithmetic/polynomial-ring.md) $P_{n,r}(x)=\sum_{j=0}^n b_jx^{n-j}$, where $b_j=\binom nj\prod_{i=1}^j(r+i)$ and the empty product is $1$. For a positive integer $b$, let $v_p(b)$ be the largest nonnegative integer $e$ such that $p^e$ divides $b$. The lower boundary of the convex hull of the points $(j,v_p(b_j))$ for $0\le j\le n$, taken from left to right, is the $p$-adic Newton polygon in the reversed-coefficient convention. It has an edge of slope $1/p$.

## Proof sketch

The factorials that occur are of numbers below $p^2$, so Legendre's formula gives, for $0\le j\le n$,

$$
v_p(b_j)=1+\Bigl\lfloor\frac{r+j}{p}\Bigr\rfloor-\Bigl\lfloor\frac jp\Bigr\rfloor-\Bigl\lfloor\frac{n-j}p\Bigr\rfloor.
$$

Put $J=\min(n-p,\,p-1-r)$. Then $v_p(b_J)=0$ and $v_p(b_{J+p})=1$, and a comparison of the cases gives $p\,v_p(b_j)-j\ge-J$ for all $0\le j\le n$. So the points with indices $J$ and $J+p$ lie on a line of slope $1/p$, and no point lies below this line.

## Sources

- Ankita Jindal, Shanta Laishram and Ritumoni Sarma, "Irreducibility and Galois groups of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$", Journal of Number Theory 183 (2018), 388–406, doi:10.1016/j.jnt.2017.08.003; arXiv:1901.01071v1, Definition 3, p. 3, and the two Newton-polygon calculations in the proof of Lemma 3.7, pp. 8–9 (not read; unverified).
