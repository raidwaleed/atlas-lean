# Progressive and nonprogressive contagion are equivalent

For a locally finite graph and $q \le 1$, there is a finite set contagious under the best-response dynamics $h_q$ if and only if there is a finite set contagious under the progressive dynamics $\bar h_q$.

## Proof sketch

For $0 < q \le 1$, a finite progressive contagious set yields, once all its neighbours are active after finitely many steps, a finite set $S$ (discarding isolated vertices) with $S \subseteq h_q(S)$, so that from $S$ on the two dynamics agree and the set keeps growing. For $q \le 0$ all vertices become active at once. Conversely nonprogressive contagion implies progressive contagion since $h_q(S) \subseteq \bar h_q(S)$ and the progressive dynamics are monotone.

## Sources

- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007.
- Stephen Morris, "Contagion", Review of Economic Studies, 2000.
