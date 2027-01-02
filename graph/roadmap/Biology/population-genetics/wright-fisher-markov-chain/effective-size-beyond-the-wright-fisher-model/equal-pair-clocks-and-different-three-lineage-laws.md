# Equal pair clocks and different three-lineage laws in two Cannings models

For each $N\ge 3$, label the children and the parents by $0,\ldots,N-1$. Use independent copies of a random parent map in successive generations. Consider these two laws:

- Under $U$, each child chooses a parent independently and uniformly.
- Under $S$, with probability $1/N$ all children have the same uniformly chosen parent. Otherwise the map is a uniformly chosen permutation.

For $b\in\{2,3\}$ start with $b$ distinct children. Let $T_b$ be the first positive generation backwards at which fewer than $b$ distinct ancestors remain, with value $\infty$ if this never happens. Write $u_N=1-1/N$ and $v_N=1-2/N$.

Both laws are Cannings models with pair-coalescence probability $c_N=1/N$. For every integer $k\ge 0$,

$$
\Pr_U(T_2>k)=\Pr_S(T_2>k)=u_N^k,\qquad
\Pr_U(T_3>k)=(u_N v_N)^k,\qquad \Pr_S(T_3>k)=u_N^k.
$$

For each fixed $t\ge 0$, as $N\to\infty$,

$$
\Pr_U(T_3>\lfloor Nt\rfloor)\longrightarrow e^{-3t},\qquad
\Pr_S(T_3>\lfloor Nt\rfloor)\longrightarrow e^{-t}.
$$

## Depends on

- [Cannings model of a haploid population](../../../coalescent-theory/multiple-merger-coalescents/cannings-models/cannings-model.md)
- [Pair-coalescence probability of a Cannings model](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/pair-coalescence.md)
- [Ancestor](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/ancestor.md)
- [Genealogy](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/genealogy.md)
- [Uniform distribution on a finite type](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Symmetric group: the group of permutations of a set](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Power series of the exponential function](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- Permutation invariance: under $U$ and under $S$, relabelling the children by a permutation $\sigma$ and the parents by a permutation $\tau$ does not change the law of the parent map $f$ (the map $\tau\circ f\circ\sigma^{-1}$ has the same law), as a product of uniform laws, a uniform choice of the common parent and a uniform permutation are invariant ([uniform distribution on a finite type](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md), [symmetric group](../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)). So the probability $p_b$ that $b$ fixed distinct children have $b$ distinct parents depends only on $b$ (plain text).
- [The probability that two distinct children share a parent](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/expect-pair.md): for an exchangeable Cannings model, the probability that two distinct children share a parent is the pair-coalescence probability $c_N$; the calculations below give this collision probability as $1/N$ under $U$ and under $S$, so both laws have $c_N=1/N$ and $p_2=1-1/N$.
- The no-merger probabilities: under $U$, three children have distinct parents with probability $(1-1/N)(1-2/N)$, as the second avoids the parent of the first and the third avoids both; under $S$, $b$ distinct children have $b$ distinct parents exactly when the map is the uniform permutation, which is injective, so $p_b=1-1/N$ for $b=2,3$ (plain text).
- Iteration: the parent map of generation $k+1$ is independent of the joint family of the first $k$ maps ([independence](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md); Mathlib, `ProbabilityTheory.iIndepFun.indepFun_finset`). The event $T_b>k$ and the set $A_k$ of the [ancestors](../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/ancestor.md) of the $b$ children in generation $k$ are determined by the first $k$ maps, and on $T_b>k$ the set $A_k$ has $b$ elements. Summing over the finitely many possible $b$-element sets $B$, $\Pr(T_b>k+1)=\sum_B\Pr(T_b>k,\,A_k=B)\Pr(\text{the next map is injective on }B)=p_b\Pr(T_b>k)$, using independence for each $B$ and permutation invariance for $\Pr(\text{injective on }B)=p_b$ (Mathlib, `ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul`); so $\Pr(T_b>k)=p_b^k$ by induction on $k$ (plain text).
- The limits: with $m=\lfloor Nt\rfloor$, the floor bounds give $0\le t-m/N<1/N$ and $0\le m/N^2\le t/N$ (Mathlib, `Nat.floor_le`, `Nat.lt_floor_add_one`). For $c=1,2$ and $N>2c$, the [two-sided bound for $\log(1-x)$](../../../../Analysis/inequalities/logarithmic-inequalities/elementary-bounds-for-exponentials-and-logarithm/log-one-sub-bounds.md) with $x=c/N$ gives $-cm/N-c^2m/N^2\le m\log(1-c/N)\le-cm/N$, and both bounds tend to $-ct$, so $m\log(1-c/N)\to-ct$ by the squeeze theorem (Mathlib, `tendsto_of_tendsto_of_tendsto_of_le_of_le`). Then $(1-c/N)^m=\exp(m\log(1-c/N))$ (Mathlib, `Real.exp_log`, `Real.exp_nat_mul`), and continuity of $\exp$ gives the limits $e^{-t}$ and $e^{-t}e^{-2t}=e^{-3t}$ (Mathlib, `Real.continuous_exp`, `Real.exp_add`).

## Expansion

- Formalize the comparison.

## Sources

- The comparison is derived here. The linked Cannings model, ancestor, genealogy and pair-coalescence definitions supply the parent-map and sampling conventions only.
