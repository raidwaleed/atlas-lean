# Reachability and list membership for Landin's knot

Fix any type $B$ of base types in the simply typed lambda calculus with references.
Let $t$ be any term over $B$ and $\mu$ any store over $B$.
Use [call-by-value evaluation](step.md) with allocation at the end of the store.

If [Landin's knot](knot.md) starting with the empty store reaches the configuration
$(t, \mu)$ in [zero or more steps](steps.md), then $(t, \mu)$ belongs to the
[list of six configurations](reachable.md).

This implication asserts neither the converse nor an order of visits to the configurations.
