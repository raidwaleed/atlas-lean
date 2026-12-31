# Coexistence of RFIM ground states from positive magnetization

In the setting of [the infinite-volume plus and minus ground states](zero-temperature-plus-and-minus-ground-states.md), suppose in addition that $h_0$ and $-h_0$ have the same law, and let $m=\mathbb E[\sigma^+(0)]$. Then:

1. $\mathbb E[\sigma^-(0)]=-m$ and $m\ge0$.
2. If $m>0$, then $\sigma^+\ne\sigma^-$ almost surely. If $m=0$, then $\sigma^+=\sigma^-$ almost surely.
3. If $p\in[0,1]$ satisfies $\mathbb P(\sigma_\Lambda^+(0)=-1)\le p$ for every cube $\Lambda=\{-n,\dots,n\}^d$, then the same bound holds for every finite set $\Lambda\subset\mathbb Z^d$ containing $0$, and $\mathbb P(\sigma^+(0)=-1)\le p$. Hence $m\ge1-2p$, which is positive if $p<\tfrac12$.

In part 2, $\sigma^+$ and $\sigma^-$ differ as configurations. At the origin they differ with probability $m$, which can be less than $1$.

## Depends on

- [Plus and minus ground states of the RFIM in infinite volume](zero-temperature-plus-and-minus-ground-states.md)

## Proof depends on

- [Approximation in measure by a generating ring](../../../MeasureTheory/measures/measures-and-countable-additivity/symmetric-difference-distance-on-measurable-sets/approximation-in-measure-by-a-generating-ring.md): translation-invariant events of the i.i.d. field have probability $0$ or $1$

## Sources

These are standard facts. Imbrie is credited for coexistence in the three-dimensional Gaussian case.

- J. Z. Imbrie, [The Ground State of the Three-Dimensional Random-Field Ising Model](https://uva.theopenscholar.com/files/john-imbrie/files/groundstate.pdf), *Communications in Mathematical Physics* **98** (1985), 145–176, published version, §1, Theorem 1.1 and (1.3)–(1.6), pp. 145–147 (not read; unverified).
- A. Bovier, *Statistical Mechanics of Disordered Systems: A Mathematical Perspective*, Cambridge University Press, 2006, Chapter 7, Proposition 7.2.1, [doi:10.1017/CBO9780511616808](https://doi.org/10.1017/CBO9780511616808) (not read; unverified), for the positive-temperature analogue.
- M. Aizenman and J. Wehr, "Rounding effects of quenched randomness on first-order phase transitions", *Communications in Mathematical Physics* 130 (1990), 489–528, §2.2, [doi:10.1007/BF02096933](https://doi.org/10.1007/BF02096933) (not read; unverified), for the positive-temperature analogue.
