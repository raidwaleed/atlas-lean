# BJKS information-complexity direct-sum lower bound for disjointness

Under the product-conditioned collapsing distribution for $\mathrm{DISJ}_n$, the conditional information cost of every $\delta$-error protocol, with private or public coins, is at least the sum of the $n$ coordinate costs, yielding $I(X, Y; \Pi(X, Y) \mid D) = \Omega(n)$ for each fixed $0 \le \delta < 1/4$.

## Statement

Let $n \ge 1$ and $0 \le \delta < 1/4$, and let $\mathrm{DISJ}_n$ be the [set intersection function](../../randomized-and-distributional-communication/randomized-communication-protocols/disj-fn.md) (written $\mathrm{DIS}_n$ on that page) on $\{0,1\}^n \times \{0,1\}^n$, which is $1$ exactly when some coordinate has $x_i = y_i = 1$. Let $\zeta$ be the following distribution of $((X, Y), D)$ on $\{0,1\}^2 \times \{a, b\}$: $D$ is uniform on $\{a, b\}$; if $D = a$, then $X = 0$ and $Y$ is uniform on $\{0,1\}$; if $D = b$, then $Y = 0$ and $X$ is uniform on $\{0,1\}$. It is a mixture of product distributions, and $\zeta^n$ is the distribution of $((\mathbf X, \mathbf Y), \mathbf D)$ with independent coordinates. Then for every $\delta$-error randomized protocol $\Pi$ for $\mathrm{DISJ}_n$, in the sense of the page on [private-coin randomized protocols](private-coin-randomized-protocols.md), with $\mathrm{CIC}$ as on the page on [conditional information complexity](information-cost-and-conditional-information-complexity.md),

$$
|\Pi| \ge I\bigl(\mathbf X, \mathbf Y;\ \Pi(\mathbf X, \mathbf Y) \mid \mathbf D\bigr) \ge n \cdot \mathrm{CIC}_{\zeta, \delta}(\mathrm{AND}) \ge \frac{n}{4}\bigl(1 - 2\sqrt{\delta}\bigr),
$$

where $\mathrm{AND}$ is the and of two bits. Taking the minimum over $\Pi$ gives $R^{\mathrm{priv}}_\delta(\mathrm{DISJ}_n) \ge \frac n4 (1 - 2\sqrt\delta)$.

**Public coins.** The same bound holds when the players also share a public random string. A public-coin protocol $\Pi$ first draws a public seed $R$ with finitely many values, independent of the inputs, of $\mathbf D$ and of the private coins, and then runs a private-coin protocol $\Pi_R$. Its transcript is the pair $(R, M)$ of the seed and the messages, its cost $|\Pi|$ is the largest number of message bits, and it is a $\delta$-error protocol if on every input the output, a function of $(R, M)$, is wrong with probability at most $\delta$ over the seed and the private coins. Let $\mathrm{CIC}^{\mathrm{pub}}_{\zeta, \delta}(f)$ be the infimum of $I(X, Y; R, M \mid D)$ over the public-coin $\delta$-error protocols for $f$. Then for every public-coin $\delta$-error protocol $\Pi$ for $\mathrm{DISJ}_n$,

$$
|\Pi| \ge H(M \mid R) \ge I\bigl(\mathbf X, \mathbf Y;\ R, M \mid \mathbf D\bigr) \ge n \cdot \mathrm{CIC}^{\mathrm{pub}}_{\zeta, \delta}(\mathrm{AND}) \ge \frac{n}{4}\bigl(1 - 2\sqrt{\delta}\bigr),
$$

so the public-coin [randomized communication complexity](../../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md) satisfies $R_\delta(\mathrm{DISJ}_n) \ge \frac n4 (1 - 2\sqrt\delta)$.

## Depends on

- [Set intersection function](../../randomized-and-distributional-communication/randomized-communication-protocols/disj-fn.md)
- [Private-coin randomized protocols and their communication complexity](private-coin-randomized-protocols.md)
- [Conditional information cost and conditional information complexity](information-cost-and-conditional-information-complexity.md)
- [Randomized communication complexity](../../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity.md), for the public-coin complexity

## Proof depends on

- [Conditional information complexity bounds randomized communication](conditional-information-complexity-bounds-randomized-communication.md)
- [Direct sum theorem for conditional information complexity](direct-sum-theorem-for-conditional-information-complexity.md)
- [Mutual information with a uniform choice bounds Hellinger distance](../../../../InformationTheory/entropy-and-mutual-information/jensen-shannon-divergence/mutual-information-with-a-uniform-choice-bounds-hellinger-distance.md)
- [Cut-and-paste lemma for randomized protocols](cut-and-paste-lemma-for-randomized-protocols.md)
- [Transcripts on inputs with different answers are far apart](transcripts-on-inputs-with-different-answers-are-far-apart.md)
- [The Hellinger distance satisfies the triangle inequality](../../../../Probability/convergence-of-measures/distances-between-probability-measures/hellinger-distance/the-hellinger-distance-satisfies-the-triangle-inequality.md)

## Proof sketch

The private-coin result combines the pages above. The public-coin result follows by the same steps with the joint transcript $(R, M)$ in place of the messages alone.

- Cost: since $R$ is independent of $(\mathbf X, \mathbf Y, \mathbf D)$, $I(\mathbf X, \mathbf Y; R, M \mid \mathbf D) = I(\mathbf X, \mathbf Y; M \mid R, \mathbf D) \le H(M \mid R)$, and for each value of $R$ the messages form a prefix-free code of words of length at most $|\Pi|$.
- Direct sum: fix a coordinate $j$. For each value $d$ of the other selectors $\mathbf D_{-j} = (D_i)_{i \ne j}$, a $\delta$-error protocol for $\mathrm{DISJ}_n$ gives a $\delta$-error protocol $P_d$ for $\mathrm{AND}$: the players put their bits at coordinate $j$, sample the other coordinates with private coins, independently on the two sides given $\mathbf D_{-j} = d$, and run the protocol with the same public seed. The other coordinates never have $x_i = y_i = 1$, so $\mathrm{DISJ}_n$ of the two padded inputs is $\mathrm{AND}$ of the two bits. Averaged over $d$, the conditional information cost of $P_d$ under $\zeta$ is $I(X_j, Y_j; R, M \mid \mathbf D)$, so for some $d$ it is at most this much. Thus $\mathrm{AND}$ has a $\delta$-error protocol that costs at most what coordinate $j$ costs, although the infimum $\mathrm{CIC}^{\mathrm{pub}}_{\zeta, \delta}(\mathrm{AND})$ itself need not be attained. Without a seed the same argument turns a private-coin protocol into a private-coin protocol.
- Cut-and-paste: for inputs $(x, y)$ the probability of $(R, M) = (r, m)$ is $\Pr[R = r]$ times the probability of $m$ in the private-coin protocol $\Pi_r$, which is a product of a function of $(r, m, x)$ and a function of $(r, m, y)$. So the joint transcript laws satisfy the cut-and-paste identity.
- Error: the output is a function of $(R, M)$, so the laws of the joint transcript on two inputs with different answers are as far apart as in the private-coin case.

## Background

- [Randomized communication complexity of disjointness](../../randomized-and-distributional-communication/randomized-communication-protocols/rand-complexity-disj-fn-ge.md): Kalyanasundaram–Schnitger / Razborov linear lower bound $R_\varepsilon(\mathrm{DISJ}_n) = \Omega(n)$.

## Sources

- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, "An information statistics approach to data stream and communication complexity", *Journal of Computer and System Sciences* 68(4):702–732, 2004, [https://doi.org/10.1016/j.jcss.2003.11.006](https://doi.org/10.1016/j.jcss.2003.11.006): Sections 4–6; Theorem 6.6, with the argument of Section 6 before it (equation (1), Lemmas 6.2, 6.3 and 6.5) and the direct sum of Section 5 (Corollary 5.7).
