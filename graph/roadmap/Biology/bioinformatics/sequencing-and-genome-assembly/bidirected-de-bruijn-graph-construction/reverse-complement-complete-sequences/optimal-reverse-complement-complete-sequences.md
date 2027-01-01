# Optimal reverse-complement-complete sequences

Work over the DNA alphabet $\{A,C,G,T\}$ with complement $A \leftrightarrow T$, $C \leftrightarrow G$, and fix an integer $k \ge 1$; $\mathrm{RC}(s)$ is $s$ reversed and complemented, and $s$ is a *palindrome* if $\mathrm{RC}(s) = s$. Measure the length of a sequence by its number of $k$-mers (a sequence of length $t \ge 1$ has $t + k - 1$ letters). A sequence $s$ is *RC complete of order $k$* if for every $k$-mer $x$ at least one of $x$, $\mathrm{RC}(x)$ occurs in $s$; an RC complete sequence of order $k$ is *optimal* if no RC complete sequence of order $k$ is shorter. Let $L(k)$ be the optimal length.

1. **Lower bound.** For odd $k$ there are no palindromic $k$-mers, and for even $k$ there are exactly $4^{k/2}$. Hence

    $$L(k) \ge \begin{cases} \dfrac{4^k}{2}, & k \text{ odd}, \\[2mm] \dfrac{4^k + 4^{k/2}}{2}, & k \text{ even}. \end{cases}$$

2. **Odd $k$: characterization.** An RC complete sequence $s$ attains the bound if and only if $s$ and $\mathrm{RC}(s)$ correspond to two edge-disjoint trails (walks without repeated edges) in the de Bruijn graph of order $k-1$ that together cover all its edges.
3. **Odd $k$: construction.** An Euler-tour traversal that, whenever it appends an edge $e$ to the forward trail, prepends $\mathrm{RC}(e)$ to a reverse trail and marks both, outputs such a pair. It runs in time linear in the size of the graph, so the bound $4^k/2$ is attained.
4. **Even $k$.** For every even $k$ the following construction gives an optimal RC complete sequence. For a palindromic $k$-mer $p$ let $t(p)$ be $p$ without its last letter, and let $X$ be the set of the vertices $t(p)$ that are not of the form $\mathrm{RC}(t(q))$ for a palindromic $k$-mer $q$; it has $4^{k/2} - 4$ elements. For distinct $x, y \in X$ let $w(x, y)$ be the length of a shortest path from $\mathrm{RC}(x)$ to $y$ in the de Bruijn graph of order $k-1$, that is, $k - 1$ minus the largest overlap of the end of $\mathrm{RC}(x)$ with the beginning of $y$. Then $w(x, y) = w(y, x)$.

    - If $k \ge 4$, choose disjoint pairs in $X$ that leave out exactly two elements and have the least total weight $\mu_k$, that is, the greatest total overlap; this is a weighted matching problem, solvable in polynomial time. If $k = 2$, then $X$ is empty and $\mu_2 = 0$.
    - Augment the graph: add a second copy of every palindromic edge and, for every chosen pair $\{x, y\}$, a shortest path from $\mathrm{RC}(x)$ to $y$ together with its reverse complement, a path from $\mathrm{RC}(y)$ to $x$. The edges of the augmented graph are, with multiplicity, those of a walk and its reverse complement, and this walk is an optimal RC complete sequence. It is found in time polynomial in the size of the graph.

    Hence

    $$L(k) = \frac{4^k + 4^{k/2}}{2} + \mu_k \qquad (k \text{ even}).$$

    So the lower bound is attained for $k = 2$, where $L(2) = 10$, and it is not tight for even $k \ge 4$, where $\mu_k \ge (4^{k/2} - 6)/2 > 0$. For example, $L(4) = 141$.

As $k \to \infty$, the optimal length divided by $4^k$ tends to $1/2$.

## Remarks

Here $4^k$ is the length of a de Bruijn sequence of order $k$, which contains every $k$-mer exactly once.

## Depends on

- [De Bruijn multigraph of a string](../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)

## Expansion

For the lower bound, the non-palindromic $k$-mers fall into reverse-complement pairs, at least one member of each pair must occur, and every palindrome must occur; a palindrome of even length is fixed by its first $k/2$ letters. In the de Bruijn graph of order $k-1$ each $k$-mer is an edge, every vertex has in- and out-degree $4$, and the graph is strongly connected. For odd $k$, $e \mapsto \mathrm{RC}(e)$ is a perfect matching of the edges into distinct pairs. An optimal sequence repeats no $k$-mer, so it is a trail $F$, and $\mathrm{RC}$ of it is the reversed trail $R$ through the complementary edges. Together they use every edge once, each taking exactly half. In the construction, if the forward walk reaches a dead end then so does the reverse one, and both are closed trails. If unmarked edges remain, strong connectivity gives an unmarked edge incident to one of the two trails. Reverse complementation exchanges the two trails, and at every vertex as many unmarked edges enter as leave, so there is an unmarked edge leaving a vertex of the forward trail. A new paired traversal from that vertex closes again, and its two closed trails are spliced into the forward and the reverse trail, as in Hierholzer's algorithm. This is repeated until all edges are marked.

For even $k$ a palindromic edge $p$ is its own reverse complement and leads from $t(p)$ to $\mathrm{RC}(t(p))$, and no vertex is its own reverse complement, since $k - 1$ is odd. The set $X$ leaves out four vertices: if $t(p) = \mathrm{RC}(t(q))$ for palindromes $p$ and $q$, then $p$ alternates between a letter and its complement. Reversing and complementing paths gives $w(x, y) = w(y, x)$.

*Lower bound for even $k$.* Let $s$ be RC complete, a walk from $a$ to $b$, and let $M$ be the multiset of the edges of $s$ and of $\mathrm{RC}(s)$; it has twice as many elements as $s$ has $k$-mers. It contains every edge, and each palindromic edge an even number of times. Remove one copy of each other edge and two copies of each palindromic edge, and let $A$ be the rest. Then $|A| = 2\ell - 4^k - 4^{k/2}$, where $\ell$ is the length of $s$, and the edges of $A$ form pairs $\{e, \mathrm{RC}(e)\}$. The number of edges of $A$ that leave a vertex minus the number that enter it is $-1$ at each $x \in X$ and $+1$ at each $\mathrm{RC}(x)$, changed by $+1$ at $a$ and at $\mathrm{RC}(b)$ and by $-1$ at $b$ and at $\mathrm{RC}(a)$. Regard the unmatched ends at complementary vertices as a single labelled token: initially there is one token for each $x \in X$, with start $\mathrm{RC}(x)$ and finish $x$. Each of the two endpoint adjustments, the one at $a$ and $\mathrm{RC}(a)$ and the one at $b$ and $\mathrm{RC}(b)$, cancels one opposite token if possible; otherwise it adds one marked token, even if its label already occurs. Pair the edge copies in $A$ by a reverse-complement involution without fixed points, join at every vertex as many entering as leaving edge copies as possible, and choose the joins so that the involution preserves them. The open walks that result pair the surviving tokens: a walk from the start of one token ends at the finish of another, and its reverse complement leads from the start of the other to the finish of the first. A token cannot be paired with itself, since a walk that is its own reverse complement would have a fixed middle vertex or a fixed middle edge copy. Discard the pairs that contain a marked token. At most two of the original tokens are lost, by cancellation or in such a pair. The remaining pairs are disjoint in $X$ and leave zero or two elements of $X$ uncovered, since $|X|$ is even. If they leave none and $X$ is not empty, discard one more pair. The two walks of each pair $\{x, y\}$ that is kept have total length at least $2 w(x, y)$. Therefore $|A| \ge 2\mu_k$, and $\ell \ge (4^k + 4^{k/2})/2 + \mu_k$.

*Construction for even $k$.* For $k \ge 4$, in the augmented graph one more edge leaves than enters at the two elements $x, y$ of $X$ that were left out, one more enters than leaves at $\mathrm{RC}(x)$ and $\mathrm{RC}(y)$, and all other vertices are balanced. For $k = 2$ all vertices are balanced. Start the paired traversal at $x$, or at any vertex if $k = 2$; it marks a copy of $e$ and a copy of $\mathrm{RC}(e)$ in each step, for a palindrome two copies of $e$. By counting the unmarked edges, it can stop only at $\mathrm{RC}(y)$, and for $k = 2$ only at its start. The remaining unmarked edges are then balanced at every vertex, and they are added by paired closed traversals as for odd $k$. The resulting walk has $(4^k + 4^{k/2})/2 + \mu_k$ edges and contains $e$ or $\mathrm{RC}(e)$ for every edge $e$.

Since $w(x, y) \ge 1$, $\mu_k$ is at least the number $(4^{k/2} - 6)/2$ of the pairs when $k \ge 4$. Since $w(x, y) \le k - 1$, $\mu_k \le (k - 1)\, 4^{k/2}/2$, which gives the limit $1/2$. For $k = 4$, the palindromes $uv$ and $vu$ with two-letter words $u$ and $v = \mathrm{RC}(u) \ne u$ form six pairs of weight $1$, so $\mu_4 = 5$ and $L(4) = 136 + 5$.

## Sources

- Y. Orenstein, R. Shamir, "Design of shortest double-stranded DNA sequences covering all k-mers with applications to protein-binding microarrays and synthetic enhancers", *Bioinformatics* (2013), Section 2 (definitions), Section 3.1 (Proposition 1), Section 3.2 (Theorems 1–2, Algorithm 1, Lemmas 1–3) and Section 3.3 (Theorems 3–6, Lemmas 4–6, Proposition 2), <https://doi.org/10.1093/bioinformatics/btt230> (PMC3694677).
