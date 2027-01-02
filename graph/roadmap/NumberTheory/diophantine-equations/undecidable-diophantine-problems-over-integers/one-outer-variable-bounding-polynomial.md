# Computable bounding polynomial for the one-outer-variable encoding

Let $B\in\mathbb Z[b,c]$ and $W\in\mathbb Z[b,c,f]$ be polynomials with
integer coefficients. From the coefficients of $B$, one can compute a
univariate polynomial $K\in\mathbb Z[u]$ with nonnegative integer
coefficients such that $K(0)\ge 1$ and

$$
K(u)>B(b,c)
$$

for every $u\in\mathbb N=\{0,1,\ldots\}$ and all integers $b,c$ satisfying
$|b|,|c|\le (u+1)^2$. For instance, if
$B(b,c)=\sum_{i,j}c_{ij}b^ic^j$ has total degree at most $d$, one may set
$K(u)=1+\sum_{i,j}|c_{ij}|\,(u+1)^{2(i+j)}$.

With $U(u)=(u+1)K(u)-1$, one has $U\in\mathbb Z[u]$ and $U(u)\ge 0$ for all
$u\in\mathbb N$. Moreover, letting

$$
b=u-\tfrac12y(y+1),\quad c=y-b,\quad f=x-yK(u),\quad \alpha=(f+1)(K(u)-f),
$$

there exists a computable integer $e\ge 0$ such that

$$
h(u,x,y,z)=2^e\bigl(\alpha(1-(b+1)(c+1))-1-z\bigr)\bigl(\alpha W(b,c,f)-1-z\bigr)
$$

belongs to $\mathbb Z[u,x,y,z]$.

## Depends on

- [Bounded-universal Diophantine inputs over the natural numbers](bounded-universal-diophantine-inputs.md)

## Proof depends on

None.

## Sources

- Derived here to isolate the computable construction of $K$, $U$, and $h$ for
  the one-outer-variable bounded-positivity reduction.
