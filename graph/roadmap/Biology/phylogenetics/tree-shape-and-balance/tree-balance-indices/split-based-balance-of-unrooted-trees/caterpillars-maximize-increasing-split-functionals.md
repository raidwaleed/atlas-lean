# Extremes of split-size functionals of unrooted phylogenetic trees

**Setting.** Let $X$ be a finite set of $n$ taxa and put $m = \lfloor n/2 \rfloor$. An unrooted phylogenetic tree on $X$ is a finite tree whose leaves (the vertices of degree one) are labelled bijectively by $X$ and whose other vertices have degree at least three. It is binary if all these other vertices have degree three.

Let $\tau$ be an unrooted phylogenetic tree on $X$. Its non-trivial splits are the bipartitions $A|B$ of $X$ into the taxa on the two sides of an edge of $\tau$ for which $|A|,|B| \ge 2$. They form the set $\Sigma^*(\tau)$, and the size of a split is $\lVert A|B \rVert = \min(|A|,|B|)$. For a real function $f$ on $\{2,\ldots,m\}$ put

$$\Phi_f(\tau) = \sum_{\sigma \in \Sigma^*(\tau)} f(\lVert \sigma \rVert).$$

For binary $\tau$, the **split size sequence** $s(\tau)$ lists the sizes of the non-trivial splits in increasing order, with repetitions. For binary $\tau$ and $\tau'$ on $X$, write $\tau \prec \tau'$, and call $\tau$ more balanced than $\tau'$, if $s(\tau)$ and $s(\tau')$ have the same length and $s(\tau)_i \le s(\tau')_i$ for all $i$.

A *caterpillar* is a binary tree with two different leaves such that every vertex lies on the path between them or is adjacent to a vertex of this path.

A binary tree is **semi-regular** if the following holds for any two different vertices $u, w$, any two different neighbours $a, b$ of $u$ that are farther from $w$ than $u$ is, and any two different neighbours $a', b'$ of $w$ that are farther from $u$ than $w$ is. Let $x_1, x_2, x_3, x_4$ be the numbers of taxa on the far sides of the edges $ua$, $ub$, $wa'$, $wb'$, that is, on the sides of $a$, $b$, $a'$, $b'$. If $x_1 \le x_2$ and $x_3 \le x_4$, then $x_2 \le x_3$ or $x_4 \le x_1$.

**Theorem.** Items 1 to 4 suppose $n \ge 6$.

1. Let $f \ge 0$ on $\{2,\ldots,m\}$. If $f$ is non-decreasing, then $\Phi_f(\tau) \le \Phi_f(\tau_c)$ for every unrooted phylogenetic tree $\tau$ on $X$ and every caterpillar $\tau_c$ on $X$. If $f$ is strictly increasing and $f(2) > 0$, then every unrooted phylogenetic tree on $X$ at which $\Phi_f$ is maximal among all these trees is a caterpillar.
2. For binary trees $\tau, \tau'$ on $X$: $\tau \prec \tau'$ if and only if $\Phi_f(\tau) \le \Phi_f(\tau')$ for every $f$ that is non-negative and non-decreasing on $\{2,\ldots,m\}$.
3. There is a caterpillar on $X$. Every caterpillar $\tau_c$ on $X$ has $s(\tau_c)_i = \lfloor (i+3)/2 \rfloor$ for $i = 1,\ldots,n-3$. For every binary tree $\tau$ on $X$, the sequence $s(\tau)$ has $n-3$ terms, and $s(\tau)_i \le \lfloor (i+3)/2 \rfloor$ for all $i$.
4. Let $f$ be non-negative and strictly increasing on $\{2,\ldots,m\}$, with $f(k-1)+f(k+1) < 2f(k)$ for $3 \le k \le m-1$ and $f(3) < 2f(2)$. Then every binary tree on $X$ at which $\Phi_f$ is minimal among the binary trees on $X$ is semi-regular.
5. If $n \ge 4$, then for every binary tree $\tau$ on $X$ the sequence $s(\tau)$ is not empty, and its last term $t$ satisfies $\lceil n/3 \rceil \le t \le \lfloor n/2 \rfloor$.

See [Number of non-trivial splits of an unrooted binary phylogenetic tree](number-of-non-trivial-splits-of-an-unrooted-binary-phylogenetic-tree.md) for the number $n-3$ of terms of $s(\tau)$ for $n \ge 3$; by it the term $t$ in item 5 is $s(\tau)_{n-3}$.

## Remarks

These facts are not part of the theorem.

- Items 1 to 5 correspond, in this order, to Theorems 1 to 4 and Lemma 5 of the source, and the condition $n \ge 6$ is the source's. The source defines semi-regular trees before its Theorem 4.
- Every path $v_1,\dots,v_{k+2}$ of inner vertices of a binary tree $\tau$, $k\ge0$, gives a representation of $\tau$ in which two subtrees $X_1,X_2$ hang at $v_1$, two subtrees $X_3,X_4$ hang at $v_{k+2}$ and one subtree $Y_i$ hangs at each interior vertex $v_{i+1}$, $1\le i\le k$, because every inner vertex has degree three. For $u=v_1$ and $w=v_{k+2}$ the numbers $x_1,\ldots,x_4$ in the definition of semi-regular trees are the numbers of taxa in $X_1,\ldots,X_4$.
- The non-trivial splits of an unrooted phylogenetic tree are the splits of its inner edges, that is, of the edges of which neither end is a leaf: on the side of a leaf there is one taxon, and an end that is not a leaf has degree at least three, so that there are at least two taxa on its side.
- By item 3 the sequence of the caterpillars is the unique maximum of the split size sequences for $\prec$.
- Let $m \ge 2$. Every non-negative and non-decreasing function $f$ on $\{2,\ldots,m\}$ is the combination $f = f(2)\,f_2 + \sum_{j=3}^{m} (f(j)-f(j-1))\,f_j$, with non-negative coefficients, of the threshold functions $f_j$ with $f_j(k) = 1$ for $k \ge j$ and $f_j(k) = 0$ for $k < j$. The $f_j$ are linearly independent, so they span the extreme rays of the cone of these functions.
- If $\tau \prec \tau'$ for two binary trees on $X$, then for every $j$ at least as many non-trivial splits of $\tau$ as of $\tau'$ have size at most $j$. In this sense a more balanced tree carries at least as many small splits.
- In the second part of item 1 the source asks only for $f \ge 0$; but the condition $f(2)>0$ cannot be left out, see [Non-binary maximizers of split-size functionals](non-binary-maximizers-of-split-size-functionals.md).
- In item 4 the source asks for strict concavity on $\{1,\ldots,m\}$. At $k=2$ this is $f(1)+f(3)<2f(2)$, with a value $f(1)\ge0$ that $\Phi_f$ does not use. A non-negative function $f$ on $\{2,\ldots,m\}$ has such a value $f(1)$ exactly when $f(3)<2f(2)$, and then $f(1)=0$ will do.
- For $8$ taxa the split size sequences $(2,2,2,2,4)$ and $(2,2,2,3,3)$ are both minimal for $\prec$, and for $12$ taxa there are three minimal ones. So minimal sequences are not unique in general.
- For $f(k)=k(n-k)$ the value $\Phi_f(\tau)$ is the sum of $|A|\,|B|$ over the non-trivial splits. For $n \ge 3$, adding $n(n-1)$ gives the sum of the distances between all pairs of leaves of $\tau$, the Wiener index restricted to the leaves.
- For $f=1$ at $2$ and $0$ elsewhere and $n\ge5$, $\Phi_f$ counts the cherries of a binary tree, the pairs of leaves with a common neighbour. Caterpillars have two, the least possible number.

## Proof sketch

For item 2, use the threshold functions $f_j$ of the remarks, which are non-negative and non-decreasing. The value $\Phi_{f_j}(\tau)$ is the number of non-trivial splits of size at least $j$. Two increasing sequences of the same length compare term by term if, for every $j$, the second has at least as many terms $\ge j$ as the first. In the other direction, a term-by-term comparison passes to the sums of the values of a non-decreasing $f$.

## Sources

- Mareike Fischer and Volkmar Liebscher, "On the balance of unrooted trees", arXiv:1510.07882 (2015), Sections 3–5, Theorems 1–4, Lemma 5, Examples 2, 3, 5 and 7, <https://doi.org/10.48550/arXiv.1510.07882>. Published version: Journal of Graph Algorithms and Applications 25 (2021) 133–150, <https://doi.org/10.7155/jgaa.00553>.
