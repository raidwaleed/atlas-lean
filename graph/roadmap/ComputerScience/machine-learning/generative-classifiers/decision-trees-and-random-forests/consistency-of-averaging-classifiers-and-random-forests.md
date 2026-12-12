# Biau-Devroye-Lugosi consistency of random forests and averaging classifiers

Voting over consistent randomized classifiers is consistent; purely random forests on the unit cube and bagged nearest neighbors are consistent for every distribution under the conditions below; averaging can repair a perturbed nearest-neighbour rule and a randomized tree grown until its leaves are pure, but need not make fully grown trees consistent.

**Theorem (Biau–Devroye–Lugosi).** Let $(X,Y)\in\mathbb R^d\times\{0,1\}$, let the data be $n$ i.i.d. copies of $(X,Y)$, independent of the test pair $(X,Y)$, and let $g_n(x,Z)$ be a randomized classifier depending on the data and an independent randomization $Z$. For $m\ge1$ let $g_n^{(m)}$ be the majority vote of $m$ independent copies of $g_n(\cdot,Z)$ (ties to label $1$), and define the averaged classifier directly by

$$
\bar g_n(x)=\mathbf 1\{\mathbb P_Z(g_n(x,Z)=1)\ge 1/2\}.
$$

1. If $g_n$ is consistent, $\mathbb E\,L(g_n)\to L^*$, then $g_n^{(m)}$ is consistent for every fixed $m$, and $\bar g_n$ is consistent. The same holds if ties go to label $0$, that is, with $>$ in place of $\ge$ in $\bar g_n$: exchange the two labels.
2. Let $X$ take values in $[0,1]^d$ (on $\mathbb R^d$, first map each coordinate into $[0,1]$ by a fixed strictly increasing function). The purely random forest, in which each tree starts from the cell $[0,1]^d$, splits a uniformly chosen cell at a uniform point of a uniformly chosen coordinate $k_n$ times independently of the data, and takes the majority label in the cell of $x$, with label $0$ for a cell without data, is consistent for every such distribution if $k_n\to\infty$ and $k_n/n\to0$.
3. Retain each training pair independently with probability $q_n$, without repetitions. In each draw break distance ties by the original sample order and predict $0$ if no pair is retained. For this sampling scheme the averaged one-nearest-neighbour classifier is universally consistent if and only if $q_n\to0$ and $nq_n\to\infty$ (Theorem 7). If each draw consists instead of $b_n$ pairs, taken by independent uniform draws with repetitions (a bootstrap sample) or as a uniformly chosen subset of $b_n\le n$ of the pairs, the averaged one-nearest-neighbour classifier is universally consistent whenever $b_n\to\infty$ and $b_n/n\to0$.
4. Averaging can restore consistency for a perturbed nearest-neighbour rule (Theorem 5). It can also do so for a tree grown until every leaf is pure: the Expansion has an example in which the expected risk of the randomized tree tends to $1/6$ and that of its average $\bar g_n$ to $L^*=0$. In contrast, for some distributions with non-atomic marginals, Breiman's forest of trees grown to singleton cells is inconsistent (Proposition 8).

## Expansion

Part 1: compare excess risks rather than pointwise limits — the conditional excess risk of $\bar g_n$ (and of $g_n^{(m)}$) at $x$ is at most a constant times that of $g_n$, because the vote errs only where the randomized rule errs with conditional probability at least $1/2$ (or, for finite $m$, with probability controlled by a binomial tail); integrate. No convergence of finite votes to $\bar g_n$ is used, since at points where $\mathbb P_Z(g_n(x,Z)=1)=1/2$ the votes need not converge. Part 2: verify partition-rule conditions for the random tree. Part 3: write bagged 1-NN as a weighted nearest-neighbor rule and check Stone's conditions. For draws of fixed size $b_n$ the weights do not increase with the rank of the distance to $x$, the largest is at most $b_n/n$, and the ranks above $j$ have total weight at most $(1-j/n)^{b_n}$; breaking distance ties by the sample order changes only the constant in Stone's lemma. Part 4: explicit counterexamples.

For the pure trees in part 4 let $X=(U,V)$ be uniform on the unit square and $Y=\mathbf 1\{U>1/2\}$, so that $L^*=0$. The randomized tree splits only cells that contain both labels and predicts the label of the leaf. With probability $2/3$ it splits at $U=1/2$, and then both leaves are pure; otherwise it splits on $V$ alone until all leaves are pure. All sample labels agree with probability $2^{1-n}$. On all other samples a tree of the first kind makes no error, and a tree of the second kind errs with conditional probability $1/2$, because $V$ is independent of $Y$. So the expected risk of the randomized tree tends to $\frac13\cdot\frac12=\frac16$, while $\bar g_n$ follows the trees of the first kind and has expected risk at most $2^{1-n}$.

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)

## Sources

- G. Biau, L. Devroye and G. Lugosi, *Consistency of random forests and other averaging classifiers*, Journal of Machine Learning Research 9 (2008), Proposition 1 and the main theorems; Section 5 for draws with repetitions. [https://jmlr.org/papers/v9/biau08a.html](https://jmlr.org/papers/v9/biau08a.html)
