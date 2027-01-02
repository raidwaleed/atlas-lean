# Unique finite positive-digit radix fractions

Let $s\ge 1$ and $b\ge s+2$ be integers. A word over $\{1,\ldots,s\}$ is a finite
sequence of these digits, possibly empty. For a word $u=u_1\cdots u_m$ of length
$m=|u|$, define the rational number

$$
r_b(u)=\sum_{i=1}^{m}u_i b^{-i}.
$$

The first digit has weight $1/b$, and the empty word has value $0$. Neither $0$
nor $b-1$ is a digit of the alphabet.

The map $r_b$ is injective on words of all lengths: if $r_b(u)=r_b(v)$, then
$u=v$, with no assumption that the lengths agree. For any two words $u,v$ in
this alphabet, writing $uv$ for their concatenation, one has

$$
0\le r_b(u)\le 1-b^{-|u|},\qquad
r_b(uv)=r_b(u)+b^{-|u|}r_b(v).
$$

## Depends on

None.

## Proof depends on

- [Closed form of a finite geometric sum](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md), with ratio $1/b$.

## Expansion

Separate the range and concatenation identities from recovery of a word whose
length is not given.

## Sources

- The result is derived here.
