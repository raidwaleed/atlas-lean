# Delays needed to eliminate a motif-avoidant attractor

Let a Boolean network on $N$ variables, updated asynchronously, have a motif-avoidant attractor $A$ (an attractor contained in no minimal trap space) and let $T$ be a minimal trap space contained in the smallest trap space that contains $A$. A **linear extension** (delay) of a regulatory edge $j \to i$ inserts a new variable $z$ with $f_z = x_j$ and replaces $x_j$ by $z$ in $f_i$; it doubles the state space. Let $d \le N$ be the number of variables that oscillate in $A$, and $m < d$ the minimal number of oscillating variables on which a state of $A$ disagrees with the fixed values of $T$.

1. **Upper bound.** $A$ can be eliminated (no attractor of the delay-expanded network has a state that projects to a state of $A$) by linear extensions of at most

$$(N - d)(N - 1) + \frac{m(m + 1)}{2}$$

edges. If the smallest trap space containing $A$ has $M < N$ free variables, $N$ may be replaced by $M$. For a complete interaction graph with $E_{\max} = N^2$ edges, this is strictly less than $E_{\max}$, improving on the previous bound obtained by extending all edges until the graph is L-cuttable. In the weaker sense that no attractor of the delay-expanded network projects onto $A$ exactly, the same bounds hold for every minimal trap space $T$, with $M$ the number of free variables of the smallest trap space that contains both $A$ and $T$.
2. **Single delay.** If $N = d$ (or $M = d$) and $m = 1$, one linear extension suffices, namely of the self-regulation of a variable $i$ such that some state of $A$ disagrees with the fixed values of $T$ at $i$ only.
3. **Lower bound.** For $N \ge 2$ let $f_i(x) = 1$ for every $i$ if $x$ is $00\cdots0$ or $11\cdots1$, and $f_i(x) = 0$ for every $i$ otherwise (the star-shaped family: complete interaction graph, point attractor $11\cdots1$, MAA consisting of $00\cdots0$ and the $N$ unit vectors). To eliminate the MAA, exactly $\lfloor N^2/4 \rfloor$ delays are necessary and sufficient. Hence no general bound can be below $\lfloor N^2/4 \rfloor \approx E_{\max}/4$.

## Remarks

The source's claims beyond the statement above. Empirically, almost all MAAs found in random networks, and all those obtained from reduced biological models, are eliminated by a single linear extension, in the source's sense of elimination.

## Depends on

- [Trap spaces and motif-avoidant attractors](trap-spaces-and-motif-avoidant-attractors.md)

## Proof depends on

None.

## Expansion

- Source check: compare the statement with Section 7 and Appendix A.1–A.3 of the source: the meaning of elimination, the choice of $T$ inside the smallest trap space that contains $A$, the network of item 3, the numbers of delays in items 1 to 3, and the empirical observations.

A state outside a trap space that can reach it cannot belong to an attractor, so it suffices to build, in the delay-expanded network, a path from a state over $A$ in which every new variable has the value of its source to a state over $T$. The subspace spanned by $A$ is not a minimal trap space, but it can be a trap space. The algorithm of the source aligns one variable at a time with $T$ by delaying incoming edges, so that its update function reads a stale state. Some delays fail because they create unreachable (Garden of Eden) memory states. Counting the delays into the $N - d$ non-oscillating variables, at most $(N - d)(N - 1)$, and into the $m$ disagreeing oscillating variables, at most $m(m + 1)/2$, gives the first bound of item 1, and when only one variable disagrees and all variables oscillate, delaying its self-loop already opens the path, giving item 2. In the star-shaped family, transitions inside the MAA can be reused; for $N \ge 3$ fewer delays than the general bound suffice, yet a quadratic number is still forced.

## Sources

- S. Pastva, K. H. Park, O. Huvar, J. C. Rozum, R. Albert, "An open problem: Why are motif-avoidant attractors so rare in asynchronous Boolean networks?", *Journal of Mathematical Biology* (2025), Section 7 (linear extensions, Examples 9–10, upper and lower bounds on the number of delays) and Appendix A.1–A.3, <https://doi.org/10.1007/s00285-025-02235-8> (PMC12162798), for linear extensions, the star-shaped family and the empirical observations. Items 1 to 3 are derived here.
