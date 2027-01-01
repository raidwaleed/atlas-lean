# Plane-sweep filtering of dominated alignment segments

Let $S$ be a family of $n \ge 0$ weighted segments $s_i = ([b_i, e_i], w_i)$, $1 \le i \le n$, with integer endpoints $b_i \le e_i$ and scores $w_i$ in a linearly ordered set. Scores may be tied. Segment $i$ *covers* the integer $x$ when $b_i \le x \le e_i$. It is *redundant* when, at every position that it covers, some segment of $S$ covers that position with a strictly higher score, and it is *good* when it is not redundant.

The [counted plane-sweep filter](counted-plane-sweep-filter.md) takes $S$ and returns a tree of marked indices and one record for each of its $2n$ events, together with a cost that includes sorting the events.

**Theorem.** There is an integer $C > 0$, the same for all linearly ordered sets of scores, all $n$ and all $S$, for which the following holds with $L = C(\lfloor \log_2 n \rfloor + 1)$, where $\lfloor \log_2 0 \rfloor$ is read as $0$.

1. The indices in the returned tree are exactly the indices of the good segments.
2. The total cost is at most $nL$.
3. For each event, the insertion or deletion in the tree of active segments costs at most $L$.
4. For each event, the marking walk made after it costs at most $(m+1)L$, where $m$ is the number of indices that this walk newly marks. By definition, an event after which no walk is made has $m = 0$ and walk cost $0$.

See [Plane-sweep filter](../../sweep.md) for the same sweep on finite sets instead of trees, [The sweep marks exactly the good segments](../../sweep-marked-eq-good-set.md) for its output, and [The tree operations of the sweep](../../sweep-cost-le.md) for a cost bound that leaves out sorting.

## Remarks

These remarks are not part of the formal statement.

**One inspection for each range.** Let $x_1 < x_2 < \dots < x_k$ ($k \le 2n$) be the distinct event coordinates, that is, the distinct numbers among the $b_i$ and the $e_i + 1$. On each range $[x_j, x_{j+1})$ the set of segments covering a position does not change; call it the active set $A_j$. A segment $i$ is good if and only if [for some $j$](../../not-is-redundant-iff-exists-event-range.md) with $[x_j, x_{j+1}) \cap [b_i, e_i + 1) \ne \varnothing$ it has the maximum score in $A_j$; so evaluating the tree of active segments once per nonempty constant-active range, after all events at its left end are processed, suffices. A position covered by segment $i$ lies in exactly one range, and that range lies inside $[b_i, e_i + 1)$ because $b_i$ and $e_i + 1$ are event coordinates; so the ranges meeting $[b_i, e_i + 1)$ are those contained in it. Coincident events must be processed together. Testing only at input endpoints is not enough: with integer segments $[1, 9]$ of score $1$ and $[0, 3]$, $[7, 10]$ of score $2$, the first segment is the only one covering positions $4, \dots, 6$, so it is good, yet at every one of the endpoints $0, 1, 3, 7, 9, 10$ it is covered by a segment of score $2$ or absent. Unlike an interval tree over all segments, the sweep tree holds only the segments crossing the current line; this is meant at the time of a walk, a condition added here.

The source's claims beyond the statement above.

**Running time.** With the tie-breaking order of the [counted sweep](counted-sweep-through-events.md) and the early-stopping rule of the [counted marking walk](counted-marking-walk.md), the algorithm runs in $O(n \log n)$ time; insert and delete cost $O(\log n)$ and the marking walk costs $O(\log n)$ per newly marked segment plus $O(\log n)$ per event coordinate. These claims are meant for $n \ge 2$ and a machine that compares two scores, adds and compares two integers, and follows a reference in constant time; these conditions are added here, and so is the reason: the counted cost is then the running time up to a constant factor and $O(n)$ further steps.

**Lower bound.** In the algebraic decision-tree model, for integer endpoints and integer or real scores, [filtering requires](../../../../../../ComputerScience/computational-geometry/convex-hull-algorithms/le-height-of-decides-all-good.md) $\Omega(n \log n)$ time in the worst case, by [the bound for distinct integers](../../../../../../ComputerScience/computational-geometry/convex-hull-algorithms/exists-le-height-of-decides-integer-dist.md), so the algorithm is asymptotically optimal in that model. The order of the decision trees is fixed; this and the restriction to numbers as scores are added here.

**Related methods.** This filter is the special case $K = 1$ of the BLAST-style criterion that discards a match covered at every position by [at least $K$ higher-scoring matches](../../is-covered-by-higher.md). The design follows the Shamos–Hoey plane sweep for detecting intersecting segments.

**Use.** In homology mapping the segments are the candidate mappings of a query, on the query coordinate and weighted by alignment score. For genome-to-genome maps the filter is applied twice, once along the query and once along the reference, and the mappings that pass both are kept, while split-read mapping uses the query-side filter only.

## Proof sketch

(outline; not compared with the source's proof)

The early stop relies on a property established in the source: when the walk reaches a segment already marked good, every remaining maximum-score segment below it in the tree of active segments has also been marked already, so continuing would only repeat work; the early stop gives the $O(n \log n)$ bound, and the tie-break by start position is what makes this property hold.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy, S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics (2018), Section 2.2 ("A geometric algorithm for filtering alignments": problem formulation, Shamos–Hoey algorithm, proposed algorithm, $O(n \log n)$ upper and $\Omega(n \log n)$ lower bounds), Sections 2.3–2.4, <https://doi.org/10.1093/bioinformatics/bty597> (PMC6129286).
