# Kasai et al.: the LCP array from the suffix array

Let $w$ be a word of length $n\ge0$ over a linearly ordered alphabet. The algorithm of Kasai, Lee, Arimura, Arikawa and Park takes $w$ and its [suffix array](../../data-structures/tries-and-integer-dictionaries/suffix-array/suffix-array.md) and first inverts the suffix array, which gives the rank of every suffix, counted from $0$. Then it visits the suffixes in text order $i=0,1,\dots,n-1$ with a running length $h$, at first $0$:

- if the suffix at $i$ has rank $0$, it sets $h$ to $0$;
- if it has rank $r>0$, it compares the suffix at $i$ with the suffix of rank $r-1$ letter by letter from offset $h$ on, increasing $h$ until a mismatch or the end of one suffix, records $h$ as entry $r-1$ of the output, and then decreases $h$ by one if $h>0$.

The output is exactly the [LCP array](../../data-structures/tries-and-integer-dictionaries/suffix-array/lcp-array.md) of $w$, which has $n-1$ entries for $n\ge1$ and none for $n=0$. There is an absolute constant $C$ such that, on the [word RAM](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md), a fixed program for this algorithm makes at most $C\,n$ comparisons of letters, mismatches included, and halts after at most $C\,(n+1)$ instructions.

The input has $m=2n+1$ words: $n$, one word for each letter of $w$, with equal words exactly for equal letters, and the suffix array. The words have $\lfloor\log_2 m\rfloor+2$ bits and the memory has $2m$ cells.

## Remarks

**Kasai's algorithm.** It computes the LCP array exactly, using $O(n)$ character comparisons, and runs in $O(n + 1)$ word-RAM instructions. This holds for every word length $b$ with $2^b\ge4n+2$ and every memory of at least $4n+2$ cells whose addresses fit into a word, with zeros after the input. The same program does it: every number that it computes is less than $4n+2$, and the letters are only tested for equality, so its run does not depend on $b$, and it uses only the first $4n+2$ cells. This is not part of the formal statement.

## Proof sketch

(outline; not compared with the source's proof)

The height lemma shows the starting offset is already a common prefix; the running length decreases by at most one per step and never exceeds $n$, so the total number of successful comparisons is at most $2n$.

The proof uses [The height lemma for LCP arrays](lcp-height-lemma.md).

## Sources

- T. Kasai, G. Lee, H. Arimura, S. Arikawa and K. Park, "Linear-Time Longest-Common-Prefix Computation in Suffix Arrays and Its Applications", Combinatorial Pattern Matching (CPM 2001), LNCS 2089, Springer, 2001.
