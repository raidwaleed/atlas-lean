# Halfspace oracles and lifted targets in the regret reductions

The two reductions use a halfspace oracle: one for the game of linear losses,
the other for the cone to be approached.

The compact-target construction starts from a Blackwell game $(X,Y,u,S)$
with $S$ compact. Write $\kappa=\max_{s\in S}\|s\|_2$. The lifted payoff
is $u'(x,y)=(\kappa,u(x,y))$ and the lifted target is the cone

$$
S'=\{\alpha(\kappa,s):\alpha\ge 0,\ s\in S\}.
$$

The other normalization lifts a nonempty bounded convex set $B$ in a real
Hilbert space to height one. Write
$C_1(B)=\{\alpha(1,b):\alpha\ge 0,\ b\in B\}$ and
$\rho(B)=\sup_{b\in B}\|b\|$. For the two bounds below, write $R_T^*$ and
$D_T^*$ for the suprema of regret and distance over the respective input
sequences of length $T\ge1$.

## The height-one reductions

**Height-one comparison.** For every $z$ in the Hilbert space,

$$
\operatorname{dist}((1,z),C_1(B))\le\operatorname{dist}(z,B)
\le(1+\rho(B))\operatorname{dist}((1,z),C_1(B)).
$$

Compare the preprint's Lemma 4; for the lift $C_1(B)$ the factor is $1+\rho(B)$
in place of $2$.

**From approachability to regret.** Let $K$ be a nonempty closed bounded convex
decision set in a real Hilbert space, with losses in a nonempty bounded set. A
best fixed decision exists, because $K$ is weakly compact and the total loss is
continuous and linear. The [regret](online-linear-optimization-regret.md) is
therefore defined with a minimum, as for a compact set. Any strategy for the
payoff $(\langle f,x\rangle,-f)$ with target $C_1(K)^\circ$ that chooses
$x_t\in K$ from the earlier losses is an online learner with

$$
\frac{R_T^*}{T}\le(1+\rho(K))D_T^*.
$$

**From regret to approachability.** For $d\ge 1$, let the target
$S\subseteq\{1\}\times\mathbb R^{d-1}$ be nonempty, closed, bounded and convex,
and let all payoffs $u(x,y)$ lie in the same slice. Given a valid halfspace
oracle for $\operatorname{cone}(S)=\{\alpha s:\alpha\ge0,\ s\in S\}$, the
[cone strategy](approaching-a-cone-from-regret.md) satisfies

$$
D_T^*\le(1+\rho(S))\frac{R_T^*}{T},
$$

where the distance is measured to $S$, not to the cone. For this bound, fix the
induced loss set $F=\{-u(x,y):x\in X,\ y\in Y\}$. For the strategy $A$ and its
online learner $L$ the two suprema are

$$
D_T^*=\sup_{y_{1:T}\in Y^T}D_T(A;y_{1:T}),
\qquad R_T^*=\sup_{f_{1:T}\in F^T}R_T(L;f_{1:T}).
$$

Given the respective oracles, each reduction adds a constant number of oracle
calls per round. For fixed radii, a regret guarantee $O(\sqrt T)$ gives a distance
guarantee $O(1/\sqrt T)$, and the other way round. The slice
condition is needed. For $S=\{(1,0)\}$ and the constant payoff $(2,0)$, which
lies in $\operatorname{cone}(S)$, the online losses are constant, and the learner
that always plays $0$ in the polar ball has zero regret. The average payoff still
stays at distance $1$ from $S$.

## Proof outline

For a closed convex cone $C$ in a real Hilbert space, the distance has the dual
form $\operatorname{dist}(z,C)=\max\{\langle\theta,z\rangle:\theta\in C^\circ,\ \|\theta\|\le1\}$
(see [the case of $\mathbb R^d$](distance-to-a-cone-by-polar-directions.md)). In
the first reduction, take $C=C_1(K)^\circ$, the average payoff, and the unit
vectors $(1,x)/\|(1,x)\|$ with $x\in K$, which lie in $C^\circ$. This gives the
bound on the regret. In the second reduction, take $C=\operatorname{cone}(S)$ and
let $z$ be the average payoff. The losses are the negative payoffs, so the best
fixed decision in the polar ball has total loss $-T\operatorname{dist}(z,C)$. The
halfspace oracle keeps the learner's loss nonnegative in every round. So
$\operatorname{dist}(z,C)$ is at most the average regret. The average payoff and
$S$ both lie in the slice. Applied to the slice coordinates, the height-one
comparison turns this into the distance to $S$, at the cost of the factor
$1+\rho(S)$.

## Expansion

- For every Blackwell game with compact convex action sets, show that response-satisfiability is equivalent to halfspace-satisfiability (Lemma 7).
- Construct the valid oracle of Lemma 15 for the game of linear losses: for a containing halfspace with nonzero outward normal $\alpha(\rho(K),x_H)$, $\alpha>0$, return $x_H\in K$, and for zero normal return any action.
- Establish the distance comparison in Lemma 14 for $z\notin S$, including $\kappa=0$: $\operatorname{dist}((\kappa,z),S')\le\operatorname{dist}(z,S)\le 2\operatorname{dist}((\kappa,z),S')$.
- Transfer the cone guarantee to the original target as in Corollary 18, with a valid oracle for the lifted game and the bound $D_T\le 2R_T/T$ for losses $f_t=-u'(x_t,y_t)$.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Hilbert space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Blackwell games and approachability of a target](blackwell-game-and-approachability.md)
- [Response-satisfiability and halfspace oracles](response-satisfiability-and-halfspace-oracles.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md)
- [Regret for online linear optimization on a compact convex set](online-linear-optimization-regret.md)
- [Negative polar cone](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone.md)
- [Regret from an approachability strategy](regret-from-approachability.md)
- [Approaching a convex cone by online linear optimization](approaching-a-cone-from-regret.md)

## Proof depends on

- [A saddle point for a semicontinuous payoff](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/sion-s-minimax-theorem/a-saddle-point-for-a-semicontinuous-payoff.md) for the scalar biaffine payoff in Corollary 3.
- [Strict separation of disjoint closed and compact convex sets](strict-separation-closed-compact.md) for the reverse implication of Lemma 7.
- [Distance to a closed convex cone by polar directions](distance-to-a-cone-by-polar-directions.md)
- [Bipolar theorem for closed convex cones](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone-polar-cone.md)

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §2.1, Corollary 3, p. 29, and §2.3, Lemma 7, p. 32, for the halfspace condition; §4.1, Lemma 14, p. 35, and §4.2, Algorithms 1 and 2, Lemma 15 and Corollary 18, pp. 37-39, for the oracle and the lifted target.
- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and Low-Regret Learning are Equivalent*](https://arxiv.org/pdf/1011.1936v1), arXiv:1011.1936v1 (preprint), §§2.1 to 2.3, Definitions 2 to 4 and Lemmas 3 and 4, pp. 4-6; §3, Algorithms 1 and 2 and Propositions 1 and 2, pp. 6-7; Appendix A, pp. 13-14. These are the starting points for the height-one statements, not a proof of the Hilbert-space worst-case bounds.
