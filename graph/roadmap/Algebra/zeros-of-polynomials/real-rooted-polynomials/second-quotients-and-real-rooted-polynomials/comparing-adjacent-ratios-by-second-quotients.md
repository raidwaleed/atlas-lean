# Comparing adjacent ratios by second quotients

Let $A(z)=\sum_{i=0}^m a_i z^i$ and $B(z)=\sum_{i=0}^m b_i z^i$ have degree $m\ge2$ over $\mathbb C$, with all displayed coefficients nonzero. Put $r_i(A)=a_i/a_{i-1}$ and $r_i(B)=b_i/b_{i-1}$ for $1\le i\le m$. For $1\le s\le k\le m$,

$$
\frac{r_k(B)}{r_k(A)}
=\frac{r_s(B)}{r_s(A)}\prod_{j=s+1}^{k}\frac{q_j(A)}{q_j(B)}.
$$

In particular, $A$ and $B$ have identical second quotients at every index if and only if there is a unique pair of nonzero complex numbers $c,d$ with $B(z)=cA(dz)$. In that case $c=b_0/a_0$ and $d=r_1(B)/r_1(A)$.

## Depends on

- [Second quotients of nonzero polynomial coefficients](second-quotients.md)
- A finite product over an empty index set is one.

## Proof depends on

- In a product of consecutive ratios of nonzero numbers all interior factors cancel.
- Two polynomials agree if and only if their coefficients agree in every degree. The coefficient of $z^i$ in $cA(dz)$ is $cd^ia_i$.

## Expansion

Check the order of the three coefficients in the second quotient against the source. Express each second quotient as the preceding adjacent ratio divided by the next one. If the two lists of second quotients agree, show by induction that $b_i/a_i$ is a geometric progression.

## Sources

- K. Bielenova, H. Nazarenko and A. Vishnyakova, *A sufficient condition for a complex polynomial to have only simple zeros and an analog of Hutchinson’s theorem for real polynomials*, arXiv:2207.08108v1 (not read; unverified), for the second quotients. The two-polynomial comparison follows by cancellation.
