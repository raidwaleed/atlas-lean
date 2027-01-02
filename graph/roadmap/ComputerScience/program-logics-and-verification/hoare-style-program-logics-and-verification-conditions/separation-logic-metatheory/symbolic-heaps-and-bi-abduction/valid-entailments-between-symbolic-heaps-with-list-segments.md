# Valid entailments between symbolic heaps with list segments

Let $V$ be a set of variables and $\mathcal L$ a set of l-values. An *entailment* $\Pi \mid \Sigma \vdash \Pi' \mid \Sigma'$ between [symbolic heaps with list segments](symbolic-heaps-with-list-segments.md) over $V$ is *valid* when every state $(s, h)$ over $\mathcal L$ that [satisfies](satisfaction-of-symbolic-heaps-with-list-segments.md) $\Pi \mid \Sigma$ also satisfies $\Pi' \mid \Sigma'$. Here a state over $\mathcal L$ consists of a stack $s$, which maps $V$ to $\mathcal L \cup \{\mathit{nil}\}$ with $\mathit{nil} \notin \mathcal L$, and a heap $h$, which is a finite partial function from $\mathcal L$ to $\mathcal L \cup \{\mathit{nil}\}$.

## Sources

- J. Berdine, C. Calcagno and P. W. O'Hearn, "A decidable fragment of separation logic", *FSTTCS 2004*, LNCS 3328, Springer, 2004, pp. 97–109; extended version <https://jberdine.github.io/pub/2004_fsttcs.pdf>, Section 2 and Table 1.
