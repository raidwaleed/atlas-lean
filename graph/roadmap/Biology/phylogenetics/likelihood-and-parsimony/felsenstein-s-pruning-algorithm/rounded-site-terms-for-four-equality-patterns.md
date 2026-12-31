# Rounded site terms for four equality patterns

On the rooted binary tree $((a,b),c)$ give all four edges length $3/16$ and use the unit-rate Jukes–Cantor model with uniform root distribution. Take the rational pruning bounds with $n=8$ and the rounded log-likelihood enclosure with $N=p=12$. For one column write $h$ for the rounded midpoint and $\delta$ for its error allowance, including the rounding error.

Label the equality patterns of the three observed bases as follows: $P$ means only $a,b$ agree; $Q$ means only $a,c$ or only $b,c$ agree; $E$ means all agree; $U$ means all are different. In the order $(P,Q,E,U)$ the values and bounds are

$$
2048h=(-8252,-9556,-4294,-11976),\qquad
10^4\delta\le(254,263,128,371),
$$

where the inequality is coordinatewise.

## Depends on

- [Rooted binary trees with branch lengths](branch-length-tree.md)
- [Jukes–Cantor transition probability](../../substitution-models/jukes-cantor-model/jc-prob.md)
- [Site likelihood of a phylogenetic tree](likelihood.md)
- [Felsenstein's pruning recursion](prune.md)
- [Strict rational site likelihood bounds for positive Jukes–Cantor lengths](strict-rational-site-likelihood-bounds-for-positive-jukescantor-lengths.md)
- [Rounded log-likelihood enclosure from site intervals](rounded-log-likelihood-from-site-intervals.md)
- [Round to nearest, ties to even](../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/fl.md)
- [Nearest-integer rounding with ties to even](../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/rne.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [The site likelihood by pruning](likelihood-eq-sum-prune.md)
- [Ties to even for the nearest integer](../../../../ComputerScience/algebraic-and-numerical-algorithms/floating-point-arithmetic-and-rounding/floating-point-rounding/even-rne-of-abs-sub-eq-half.md)

## Expansion

Sum over the root base first for each fixed base of the internal child. Distinguish equal and unequal bases in this sum, and evaluate the resulting four polynomials separately at the lower and upper weights.

## Sources

- The statement and argument are derived here.
