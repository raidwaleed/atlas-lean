# Deferred acceptance

Let $n$ be a nonnegative integer. Number the $n$ proposers and the $n$ receivers
separately by $I = \{0,\ldots,n-1\}$, empty if $n=0$. Each proposer $m$ ranks the receivers
by a permutation $\sigma_m$ of $I$, and each receiver $w$ ranks the proposers by a
permutation $\tau_w$ of $I$. Each permutation sends a rank to a choice, so its inverse
gives the rank of a choice. Smaller ranks are better, with $0$ best when $n > 0$;
distinct choices never tie.

Deferred acceptance returns the state obtained as follows. Start each proposer's
proposal count at zero and let each receiver hold nobody. A proposer is free when
no receiver holds that proposer. Repeat the following step until the budget of
$n^2$ proposals runs out or no proposer can be chosen:

1. Choose the lowest-numbered free proposer with count less than $n$. If there is
   none, stop.
2. The chosen proposer $m$, with count $p$, proposes to $w = \sigma_m(p)$.
   Increase the count of $m$ to $p+1$ whether or not $w$ accepts.
3. If $w$ holds nobody, $w$ now holds $m$. If $w$ holds $a$, replace $a$ by $m$
   when $\tau_w^{-1}(m) < \tau_w^{-1}(a)$ and keep $a$ otherwise. Leave all other
   counts and holdings unchanged.

For $n=0$, return the empty state without taking a step.

See [Final state of deferred acceptance](gale-shapley-spec.md).
