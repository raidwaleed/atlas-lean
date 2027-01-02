# Regular pair of vertex sets

Let $G$ be a simple graph. For disjoint finite sets $X, Y$ of vertices, $e(X, Y)$ is the number of edges of $G$ with one end in $X$ and the other in $Y$. The *edge density* of the pair is $d(X, Y) = e(X, Y)/(|X||Y|)$ if $X$ and $Y$ are nonempty, and $0$ otherwise.

Let $\gamma$ be a real number. A pair $(A, B)$ of nonempty disjoint finite vertex sets is *$\gamma$-regular* if every $A' \subseteq A$ and $B' \subseteq B$ with $|A'| \ge \gamma |A|$ and $|B'| \ge \gamma |B|$ satisfy $|d(A', B') - d(A, B)| \le \gamma$.

## Remarks

The source's claims beyond the statement above. The edge density is a number in $[0, 1]$, since $0 \le e(X, Y) \le |X||Y|$.

Derived here: if $\gamma > 0$, such $A'$ and $B'$ are nonempty. For $\gamma = 1$ the only choice is $A' = A$, $B' = B$, and for $\gamma > 1$ there is none, so for $\gamma \ge 1$ every pair of nonempty disjoint finite vertex sets is $\gamma$-regular.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Section 2.1, the definition of $e(A, B)$ and $d(A, B)$, and Definition 2.1 ($\gamma$-regular pair). The remarks on $\gamma > 0$ and on $\gamma \ge 1$ are derived here.
