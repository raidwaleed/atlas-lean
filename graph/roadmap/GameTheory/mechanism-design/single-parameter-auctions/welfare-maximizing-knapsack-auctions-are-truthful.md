# Welfare-maximizing knapsack auctions with critical-bid payments are truthful

Let $I$ be a finite set of bidders with public weights $w_i\ge0$ and public capacity $C\ge0$. Bids and true service values are nonnegative reals. A set $S\subseteq I$ is feasible when $\sum_{j\in S}w_j\le C$. For each bid profile $b$, choose one feasible $S(b)$ maximizing $\sum_{j\in S} b_j$.

Charge each winner its [critical bid](critical-bid-of-a-binary-monotone-allocation-rule.md), the infimum of its nonnegative winning bids with the other bids fixed, and each loser zero. The resulting auction is [DSIC](../myerson-s-lemma-and-revenue-equivalence/dsic.md), individually rational and normalized: at every profile of nonnegative bids, no bidder pays more than its bid if it wins or more than zero if it loses, and a bid of zero pays zero. On this real bid domain the charges agree with normalized [Myerson payments](../myerson-s-lemma-and-revenue-equivalence/myerson-payment.md).

The same holds for real weights and a real capacity of any sign, for every choice rule $S$ that picks at each profile of nonnegative bids a feasible set with the largest total bid.

## Remarks

The source's claims beyond the statement above. For nonnegative weights and capacity the maximum of $\sum_{j\in S} b_j$ over the feasible sets is attained: the feasible family is finite and contains the empty set. So there is such a choice rule.

Derived here: for weights and a capacity of any sign there is such a choice rule exactly when some set is feasible. If no set is feasible, the statement says nothing.

Every such choice rule is monotone in each bidder’s own bid. With other bids fixed, a winner at $z$ remains a winner at every $z'>z$, even if a different optimal set is chosen. This is not part of the formal statement, but it follows from incentive compatibility: see [Monotonicity of incentive-compatible allocations](../myerson-s-lemma-and-revenue-equivalence/allocation-monotone-on.md).

## Proof sketch

Fix $i$ and $b_{-i}$. If no feasible set contains $i$ (for nonnegative weights and capacity: if $w_i>C$), no bid serves it and its payment is zero. If every feasible set contains $i$, which can happen only if some weight or the capacity is negative, then $i$ wins at every bid and its cutoff is $0$. Otherwise let $A$ be the maximum total bid over feasible sets omitting $i$, and $B$ the maximum total **other** bid over feasible sets containing $i$. If the weights and the capacity are nonnegative, removing $i$ preserves feasibility, so $0\le B\le A$.

The best welfare with $i$ is $z+B$; without $i$ it is $A$. Below $A-B$ every maximizer excludes $i$, above $A-B$ every maximizer includes it, and at equality either choice can be optimal. This compares the winning allocation to **all** feasible allocations without $i$, not just to the previously selected one. If weights may be negative, $B>A$ can happen; then $i$ wins at every bid, and its cutoff is $0$. Apply the [binary critical-payment theorem](critical-bid-mechanisms-are-truthful-and-coincide-with-myerson-payments.md) on each slice.

The cutoff is a real infimum, not necessarily a least winning integer. For capacity one and two unit-weight bidders, if a rival bids $8$ and wins the tie, the other bidder wins at real bids strictly greater than $8$. Its real cutoff is $8$; on a nonnegative integer grid its first winning bid is $9$.

## Sources

- T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford, Fall 2013, [Lecture 4](https://timroughgarden.org/f13/l/l4.pdf), §§1.1–1.4 (feasible sets, exact optimization and critical bids); Lecture 3, Theorem 4.3.
