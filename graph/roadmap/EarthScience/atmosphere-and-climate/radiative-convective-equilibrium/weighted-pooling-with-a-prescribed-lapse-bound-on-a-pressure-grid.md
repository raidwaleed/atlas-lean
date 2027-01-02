# Weighted pooling with a prescribed lapse bound on a pressure grid

Number $d\ge 1$ atmospheric layers from top to bottom. Fix interface pressures $0 < p_0 < \cdots < p_d=p_s$, where $p_s$ is surface pressure, and layer heights $z_1>\cdots>z_d$. For constant specific heat $c_p>0$ and gravity $g>0$, use the weights and norm

$$
w_i=\frac{c_p}{g}(p_i-p_{i-1}),\qquad
\|V\|_w=\left(\sum_{i=1}^d w_i V_i^2\right)^{1/2}.
$$

Fix a lapse bound $\Gamma\ge 0$. For trial temperatures $U\in\mathbb R^d$, set $x_i=U_i+\Gamma z_i$. Start with one block per layer. For a consecutive block $B$ write

$$
\mu(B)=\frac{\sum_{i\in B}w_i x_i}{\sum_{i\in B}w_i}.
$$

Repeatedly merge the first adjacent pair $A,B$ in top-to-bottom order with $\mu(A) < \mu(B)$, recomputing the mean of their union. Equality does not trigger a merge. Stop when no such pair remains. On each final block $B$, set $P(U)_i=\mu(B)-\Gamma z_i$ for $i\in B$.

This procedure makes at most $d-1$ merges. Its output is the unique minimizer of $\|T-U\|_w^2$ over the profiles $T\in\mathbb R^d$ satisfying

$$
T_{i+1}-T_i\le \Gamma(z_i-z_{i+1})\qquad(1\le i < d).
$$

Each final block separately satisfies $\sum_{i\in B}w_iP(U)_i=\sum_{i\in B}w_iU_i$. With one layer there is no constraint and the output is $U$.

## Depends on

- [Heat budget for a convective layer](convective-layer-heat-budget.md), for the pressure weights.
- [Real inner product](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md), here $\langle V,W\rangle_w=\sum_i w_iV_iW_i$.
- [Nearest-point projection onto a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

- [Summation by parts on a half-open interval](../../../NumberTheory/additive-number-theory/primitive-sets-and-multiplicative-conditions/reciprocal-sums-of-integer-sets/summation-by-parts-on-a-half-open-interval.md)
- [Nearest-point criterion on a convex set](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/nearest-point-criterion-on-a-convex-set.md)

## Expansion

Separate the prefix-mean condition maintained by a merge from the optimality test for the final profile. Distinguish the final blocks from maximal intervals of equal fitted values.

## Sources

The pooling rule and projection result are derived here for a finite column. The linked layer budget supplies the pressure convention, not a rule for choosing blocks.
