# Longest Run Subsequence, decision form

Let $S$ be a string, that is, a finite sequence of symbols, and let $k \ge 0$ be an integer. The string $S$ is said to have a run subsequence of length $k$ when there is a string $R$ of length $k$ such that

- $R$ is a subsequence of $S$: it is obtained from $S$ by deleting some positions, possibly none;
- for every symbol $a$, $R$ has at most one [$a$-run](is-run-at.md), that is, at most one maximal block of consecutive positions that all carry $a$.

Such an $R$ is a [run subsequence](is-run-subseq.md) of $S$. The problem **Longest Run Subsequence (LRS)** asks, for given $S$ and $k$, whether $S$ has a run subsequence of length $k$. For $k = 0$ the empty string is such an $R$, for every $S$.

See [Longest run subsequences](is-longest-run-subseq.md) for the optimization form, [Run strings are the strings with contiguous occurrences](is-run-string-iff-occurrences-contiguous.md) for another form of the condition on $R$, [Run subsequences of length exactly k and at least k](has-run-subseq-of-length-iff-exists-le.md) for the same question with length at least $k$, [A kernel of at most k² symbols for longest run subsequence](lrs-kernel-spec.md) for a reduction to a string of at most $k^2$ symbols, and [NP-hardness and alphabet-size tractability of longest run subsequence](lrs-dec-np-hard-and-fpt.md) for the complexity of the problem.

## Remarks

The condition is on $R$, not on $S$: $R$ need not retain every occurrence of a symbol in $S$. For instance $aa$ is a run subsequence of $aba$ of length $2$. Its only $a$-run is the whole string $aa$; a single $a$ in it is not a run, since it is not maximal.

The problem can be described by intervals. The string $S$ has a run subsequence of length at least $k$ exactly when there are an integer $r \ge 0$, distinct symbols $a_1, \dots, a_r$ and disjoint intervals $I_1, \dots, I_r$ of positions of $S$, following each other from left to right, such that the numbers of occurrences of $a_j$ in $I_j$ add up to at least $k$. Given such intervals, keep exactly the occurrences of $a_j$ in $I_j$ for each $j$. Conversely, given $R$, fix positions of $S$ that spell $R$, and for each symbol $a$ of $R$ take the interval from the first to the last of these positions that carry $a$. The difficulty of the problem is that the intervals of different symbols must not overlap.

These remarks are not part of the definition.

## Sources

- R. Dondi and F. Sikora, "The longest run subsequence problem: further complexity results", CPM 2021, LIPIcs 191, 14:1–14:15, doi:10.4230/LIPIcs.CPM.2021.14 (arXiv:2011.08119v2), Section 2, Problem Definition (the problem Longest Run Subsequence).
