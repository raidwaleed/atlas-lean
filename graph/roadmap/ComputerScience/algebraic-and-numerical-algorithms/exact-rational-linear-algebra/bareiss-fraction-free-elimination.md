# Fraction-free (Bareiss-Jordan) elimination

For a finite integer matrix $M$, **Bareiss-Jordan elimination** is a fraction-free form of Gauss-Jordan elimination. Start with $A=M$ and $p_0=1$. Scan the columns from left to right. To choose pivot number $k$, skip any column that is zero in rows $k$ and below. In the first remaining column $c_k$ with a nonzero entry in these rows, exchange rows among them to put such an entry in row $k$. Stop when no such column or no unused row remains.

Write $p_k=a_{k c_k}$ after the exchange. Leave row $k$ unchanged and set $a_{i c_k}$ to zero for $i\ne k$. For every $i\ne k$ and $j\ne c_k$, including previously used rows, use the entries from before this simultaneous update to set

$$
a_{ij}\leftarrow \frac{p_k a_{ij}-a_{i c_k}a_{kj}}{p_{k-1}}.
$$

After $k$ pivots, the entries in positions $(i,c_h)$ with $1 \le h \le k$ and $i \ne h$ are zero. All divisions are exact over $\mathbb{Z}$, and by Sylvester's determinant identity every intermediate entry outside these positions equals (up to sign) a minor of $M$ of order at most $k + 1$, even when that minor vanishes. This bound on the order concerns stored entries after division, not the numerators before division.

## Depends on

- [Existence of the reduced row echelon form](../../../LinearAlgebra/matrix-decompositions/gaussian-elimination-and-row-echelon-form/exists-is-reduced-row-echelon-row-equiva.md)

## Sources

- E. H. Bareiss, "Sylvester's Identity and Multistep Integer-Preserving Gaussian Elimination", Mathematics of Computation 22(103), 1968.
- A. Schrijver, "Theory of Linear and Integer Programming", John Wiley & Sons, 1986.
