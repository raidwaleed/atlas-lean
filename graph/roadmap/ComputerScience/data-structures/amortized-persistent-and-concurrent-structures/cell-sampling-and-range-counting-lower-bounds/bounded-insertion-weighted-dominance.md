# Weighted dominance counting with a cap on insertions

Fix functions $b,s,w : \mathbb{N} \to \mathbb{N}$, costs $t_u,t_q : \mathbb{N} \to [0,\infty)$ and a choice of Las Vegas or Monte Carlo correctness. A structure gives distributions on initial memories and on cell-probe programs for each size $n\in\mathbb{N}$, subject to the cost and correctness conditions below.

Write $I_n=\{i\in\mathbb{N}:i < n\}$. An insertion adds a point $(u,v)\in I_n^2$ with an integer weight $0\le a < 2^{b(n)}$ to an initially empty multiset. For a query $(x,y)\in I_n^2$, the target answer is the natural number

$$
\sum_{((u,v),a)\in S,\ u\le x,\ v\le y} a,
$$

where $S$ is the multiset of insertions so far, counting each occurrence. Queries leave $S$ unchanged. In particular, an empty sum is zero, and when $b(n)=0$ the only weight is zero.

For each $n$ the system specifies a probability mass function on initial memories of $s(n)$ cells of $w(n)$ bits, and one on finite deterministic programs for each insertion input and each query input. Each operation independently draws its program for that input and runs it on the current memory. A program can read a cell and branch on its contents, write a cell, or terminate, returning a natural number for a query and no data for an insertion. Reads and writes each cost one probe. Initialization costs none, and the resulting memory, including any writes by a query, is the only state passed to the next operation. There is no restriction relating the cell count to the word width. In particular, zero cells allow no probes, and a zero-bit cell has just one possible value.

Consider any fixed finite sequence of $m_u\le n$ insertions and $m_q$ queries in any order, starting from the initial memory distribution.

- **Cost.** For every $n$, the expected total probe count, computed in $[0,\infty]$, is at most $m_u t_u(n)+m_q t_q(n)$.
- **Las Vegas.** In this mode, for every $n$ and every query appended to the sequence, every outcome of positive probability gives the target answer to that last query.
- **Monte Carlo.** In this mode there must exist a real $c>0$ and a natural number $n_0\ge 2$ such that for every $n\ge n_0$, every such sequence and every appended query, the last answer is correct with probability at least $1-n^{-c}$.

The cost and correctness requirements apply only up to $n$ insertions. In particular, at $n=0$ there are no operation inputs, so the empty sequence has cost zero and there is no query to test.

See also the [exact range-counting problem with logarithmic weight length](weighted-dominance-range-counting.md).

## Sources

- Kasper Green Larsen, "The Cell Probe Complexity of Dynamic Range Counting", STOC (2012), arXiv:1105.5933.
