# A weighted genus count for ramified ideal pairs

Let $K,D,C,p,P,m,N,n,a,A,B$ and the pairs $(\mathfrak c,\mathfrak c')$ be as in the ramified ideal pair count, with $a=m|D|-nN>0$ and $p\mid n$. For each pair use the sign pattern count at the places of the Hilbert class field with

$$y=[\mathfrak c']B^{-1},\qquad S=\{\ell:\ell\text{ prime},\ \ell\mid D,\ \ell\mid n\}.$$

Choose the square root and the prescribed signs off $S$ separately for each pair, but keep them fixed across the places for that pair. Write $m_v(\mathfrak c,\mathfrak c')$ for the resulting counts, $f$ for the order of $P$ and $\delta(n)=2^{|S|}$. Then

$$\sum_{(\mathfrak c,\mathfrak c')} f\sum_{v\mid p}m_v(\mathfrak c,\mathfrak c')=r_A(a)\,\delta(n)\,R_{\{BP\}}(n/p).$$

## Depends on

- [Removing a ramified prime from a pair of ideals](removing-a-ramified-prime-from-a-pair-of-ideals.md)
- [Sign patterns over the places of a ramified prime](sign-patterns-over-the-places-of-a-ramified-prime.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Counting a finite set by its fibers](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/card-eq-sum-card-fiberwise.md)

## Expansion

The genus condition makes $y$ a square, and $p\in S$ by ramification and divisibility of $n$. For every pair the inner count with its factor $f$ is exactly $\delta(n)$, independent of the chosen root and the prescribed signs. Counting by the pair therefore multiplies this number by the ramified ideal pair count. This is an ideal and sign count, not an identification of those signs with local congruences.

## Sources

- The argument is derived here.
