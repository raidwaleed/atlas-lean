# Final state of deferred acceptance

Let $n$ be a nonnegative integer and index each side, $n$ proposers and $n$ receivers,
by $I = \{0,\ldots,n-1\}$, empty if $n=0$. Give each proposer $m$ a permutation $\sigma_m$
of $I$ listing the receivers and each receiver $w$ a permutation $\tau_w$ of $I$
listing the proposers. The lists run from best to worst, starting at rank $0$ when
nonempty, with no ties. Thus $\sigma_m(k)$ is the receiver of rank $k$ for $m$,
and $\tau_w^{-1}(m)$ is the rank of $m$ for $w$.

Run [deferred acceptance](gale-shapley.md) from zero counts and empty holdings
with a budget of $n^2$ steps. At each step choose the lowest-numbered free proposer
with fewer than $n$ proposals, stopping if there is none. A proposer is free when
held by no receiver. Write $p_m$ for the final proposal count of $m$.

The budget suffices: in the final state the [chooser](chooser.md) returns no proposer.
That is, there is no free proposer $m$ with $p_m < n$.

The final state also satisfies the [invariant of deferred acceptance](inv.md):

1. Every proposer $m$ has $p_m \le n$.
2. If receiver $w$ holds proposer $m$, then for some rank $k \in I$ we have
   $p_m = k+1$ and $\sigma_m(k) = w$: the latest proposal from $m$ went to $w$.
3. No two distinct receivers hold the same proposer.
4. For every proposer $m$ and rank $k \in I$ with $k < p_m$, the receiver
   $w = \sigma_m(k)$ holds some proposer $a$ ranked at least as highly as $m$,
   that is, $\tau_w^{-1}(a) \le \tau_w^{-1}(m)$.
5. For every proposer $m$ and rank $k \in I$ with $k < p_m$, if $w = \sigma_m(k)$
   does not hold $m$, then no stable perfect matching for these rankings pairs
   $m$ with $w$.

Here a stable perfect matching is a bijection $\nu$ from proposers to receivers
with no pair $(m,w)$ for which $m$ strictly prefers $w$ to $\nu(m)$ and $w$
strictly prefers $m$ to $\nu^{-1}(w)$.

For $n=0$ the state is empty, the chooser returns no proposer and all five
conditions are vacuous.
