# Global minimum cut in O(n^3) word-RAM time for a total weight that fits in a word

There are a deterministic [word-RAM](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md) program, that is, one finite list of instructions, and a constant $C$ with the property below. The instructions write a constant, add, subtract (with $a - b = 0$ for $a < b$), multiply, divide with quotient or remainder (with quotient $0$ and remainder $a$ for $a$ divided by $0$), compare (with the value $1$ for $a \le b$ and $0$ otherwise), load, store, jump to one of two fixed places of the list according to whether a register is zero, or halt. The machine also halts when the next place holds no instruction. Every value written to a register or to the memory is reduced modulo $2^w$ for the word size $w$.

Let $n \ge 2$, and let a weighted multigraph on the vertices $0, \dots, n-1$ be given by a symmetric $n \times n$ matrix of nonnegative integer weights. Let the word size be $w$ bits, with $n^2 \le 2^w$ and total weight less than $2^w$, where the total weight counts each unordered pair of vertices once and includes the diagonal entries.

The program starts with $n$ in register $0$, the entry $(i, j)$ of the matrix at the memory address $in + j$, and zeros elsewhere. It halts within $C (n+1)^3$ instructions. Then register $1$ holds the global minimum cut value, that is, the least total weight of the edges between $S$ and its complement over all nonempty proper subsets $S$ of the vertices. The vertices $i$ whose memory cell $i$ is not zero form a set $S$ that attains it. The program is the same for all word sizes, and no instruction returns the word size.

## Proof sketch

The proof uses [Correctness of the Stoer-Wagner minimum cut algorithm](stoer-wagner-correctness.md).

## Sources

- M. Stoer and F. Wagner, "A Simple Min-Cut Algorithm", Journal of the ACM 44(4), 1997.
