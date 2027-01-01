# Van Leeuwen's two-queue Huffman construction: trees and instruction counts

Use two first-in, first-out queues: put the $n\ge 1$ leaves in the first in list
order and leave the second empty. A tree weighs the sum of its leaf weights. To
make a fork, remove the lighter front twice, comparing the current fronts at each
removal. Take the first queue's front on a tie, or the only available front if one
queue is empty. Put the first tree removed on the left and the second on the right,
then append the fork to the second queue. After $n-1$ steps return the remaining
tree. For $n=1$ this is the original leaf.

The cost $P$ of a full binary tree is its weighted path length: a leaf costs zero,
and a fork costs the sum of its children's costs plus the weight of the fork.

## Trees from sorted inputs

For every input satisfying the conditions in either case below and every number
$k$ of steps that can be completed, including $k=0$, the trees still in the second
queue after those steps have nondecreasing weights from front to back.

1. **Real weights.** For a nonempty nondecreasing list of nonnegative real weights,
   the returned tree has the input multiset of leaf weights and minimizes $P$ among
   all full binary trees with that multiset.
2. **Weighted symbols.** Let the input be a nonempty list $(a_i,v_i)_{i=1}^n$ in
   which the symbols $a_i$ are distinct elements of an alphabet $A$ with decidable
   equality and the integer weights satisfy $0\le v_1\le\cdots\le v_n$. The returned
   tree $T$ is exactly the tree returned by
   [Huffman's algorithm](../../../InformationTheory/source-coding/huffman-coding/huffman.md),
   which breaks weight ties by insertion order. For every binary code
   $c:A\to\{0,1\}^*$ that is [prefix-free](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)
   on the input symbols,

    $$
    P(T) \le \sum_{i=1}^n v_i\,|c(a_i)|.
    $$

    Here $|c(a_i)|$ counts bits. For two distinct input symbols neither codeword may
    be a prefix of the other, even by equality. There is no restriction on other
    symbols, and a sole input symbol may have the empty word.

## Word-RAM programs

For each task $j\in\{1,2\}$ below there is a fixed
[word-RAM](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)
program and a natural constant $C_j$ that work for all word widths and memory sizes
$w,S:\mathbb N\to\mathbb N$ satisfying $7m\le S(m)\le 2^{w(m)}$ for every natural
number $m$. No logarithmic upper bound on $w$ is required.

Take any alphabet and any nonempty list of $n$ pairs $(a_i,v_i)$ with integer
weights $0\le v_i < 2^{w(n+1)}$. Symbols may repeat and weights may be in any order.
The input consists of $n+1$ words: $n$ followed by the weights in list order, not
the symbols. The machine has $S(n+1)$ cells of $w(n+1)$ bits. No condition requires
sums of weights to fit in a word.

1. The first program builds the tree returned by the two queues on the list **as
   given**, in at most $C_1 n$ instructions.
2. The second program builds the tree returned by the two queues on **some
   permutation** of the list in nondecreasing order of weight, in at most
   $C_2 n(\lfloor\log_2 n\rfloor+1)$ instructions. Its leaf pairs, read left to
   right, are a permutation of the original list. It minimizes $P$ among all full
   binary trees with this property.

In both cases the input occupies cells $0$ through $n$ initially; the remaining
cells, registers and program counter start at zero. Building the tree means halting
within the stated instruction count with a root pointer in cell zero. A pointer $p$
from $1$ to $n$ denotes the leaf carrying the $p$-th pair of the **original** list,
counted from one. A fork has a pointer $p>n$ with $p+1 < S(n+1)$; cells $p$ and
$p+1$ hold pointers to its left and right subtrees, respectively.

For the order of merges including those no longer in the queue, see
[Merge weights in creation order](two-queue-huffman-merge-order.md).

## Remarks

Let $a_1,\ldots,a_n$ be distinct symbols in an alphabet $A$, with $n\ge 1$ and
real weights $v_1,\ldots,v_n$.

If the $n$ symbol weights are nonnegative and given in nondecreasing order, Huffman's algorithm can be run with two FIFO queues instead of a priority queue: one queue holds the unmerged leaves in order, the other the merged internal nodes in creation order, and each step removes the two lightest fronts among the queues and appends their merge to the second queue. The second queue stays sorted, because consecutive merged sums are nondecreasing for nonnegative weights, so the result is a valid Huffman tree, hence optimal.

The two removals are successive: since both queues are sorted, each takes a
lightest remaining tree. For $0\le v_1\le\cdots\le v_n$, let $T$ be the tree
returned in case 1 under **Trees from sorted inputs**. For every binary code
$c:A\to\{0,1\}^*$ that is prefix-free on $\{a_1,\ldots,a_n\}$,

$$
P(T) \le \sum_{i=1}^n v_i\,|c(a_i)|.
$$

In the prefix tree of just these codewords, prefix-freeness makes the $c(a_i)$
distinct leaves. Give $c(a_i)$ weight $v_i$ and suppress every vertex with one
child, including the root if necessary. The resulting full binary tree $U$ has
the input multiset of leaf weights, so case 1 gives $P(T)\le P(U)$. The leaf
for $a_i$ has depth $d_i\le |c(a_i)|$. Each fork above it counts its weight
once, so $P(U)=\sum_{i=1}^n v_i d_i$ is at most the right-hand side by
nonnegativity. For $n=1$ both trees are single leaves of cost zero, even when
the sole codeword is empty.

## Sources

- Queue method: J. van Leeuwen, *On the Construction of Huffman Trees*, ICALP 1976 (not read; unverified).
