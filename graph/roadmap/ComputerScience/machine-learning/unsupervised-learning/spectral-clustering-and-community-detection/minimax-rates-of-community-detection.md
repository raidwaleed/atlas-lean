# Zhang-Zhou minimax rates of community detection

In stochastic block models with $K$ comparable communities, the minimax expected fraction of misclustered nodes decays exponentially in the parameter range below, as $\exp(-(1+o(1))nI/2)$ for two communities and $\exp(-(1+o(1))nI/(\beta K))$ for four or more. For three communities the constraint on their sizes gives the exponent $(1-\beta/3)nI/2$.

**Theorem (Zhang–Zhou).** Fix $\varepsilon>0$. For $n$ nodes, $K\ge2$ communities, $\varepsilon<b<a$ with $a/n<1-\varepsilon$, and a constant $\beta>1$ that does not depend on $n$, let $\Theta(n,K,a,b,\beta)$, assumed nonempty, be the set of stochastic block models whose community sizes lie in $[\frac{n}{\beta K},\frac{\beta n}{K}]$, whose within-community edge probabilities are at least $a/n$ and whose between-community edge probabilities are at most $b/n$. Let

$$
I=-2\log\Big(\sqrt{\tfrac an\cdot\tfrac bn}+\sqrt{\big(1-\tfrac an\big)\big(1-\tfrac bn\big)}\Big)
$$

be the Rényi divergence of order $1/2$ between $\operatorname{Ber}(a/n)$ and $\operatorname{Ber}(b/n)$, and let $r(\sigma,\hat\sigma)$ be the fraction of misclustered nodes after optimal relabeling. If $nI/(K\log K)\to\infty$ and $1<\beta<\sqrt{5/3}$ (the range of the cited theorem; larger $\beta$ are not claimed to fail; $\beta$ must stay away from $1$, because with exactly equal sizes, forced for instance by $K=2$ and $\beta=1+n^{-2}$, no node can change community alone), then

$$
\inf_{\hat\sigma}\sup_{\Theta(n,K,a,b,\beta)}\mathbb E\,r(\sigma,\hat\sigma)=\begin{cases}\exp\big(-(1+o(1))\,nI/2\big), & K=2,\\ \exp\big(-(1+o(1))\,(1-\beta/3)\,nI/2\big), & K=3,\\ \exp\big(-(1+o(1))\,nI/(\beta K)\big), & K\ge4.\end{cases}
$$

The case $K=3$ differs from the cited theorem, which has $nI/(\beta K)$ for all $K\ge3$. That exponent belongs to two communities that both have the least size $n/(\beta K)$. For $K=3$ and $1<\beta<2$ they cannot occur together, because the third community would have more than $\beta n/3$ nodes: any two communities have at least $(1-\beta/3)n$ nodes in total, and $(1-\beta/3)/2>1/(3\beta)$. The proof of this case is part of the Expansion.

The same three exponents hold beyond the range of the cited theorem, for fixed $K$ and for $K$ that grows with $n$, whenever $nI/(K\log K)\to\infty$: for $K=2$ and for $K\ge4$ for every fixed $\beta>1$, and for $K=3$ for every fixed $\beta$ with $1<\beta\le2$. In particular they hold for $1<\beta<5/3$ and every $K$. They have the common form $(1+o(1))\,s\,nI/2$, where $sn$ is, up to rounding, the least number of nodes that two communities can have together: $s=1$ for $K=2$, $s=1-\beta/3$ for $K=3$ and $s=2/(\beta K)$ for $K\ge4$. The proof is part of the Expansion.

If instead $nI/K$ stays bounded and $n\ge2K$, where $K\ge2$ may grow with $n$ (for fixed $K$ this means $nI=O(1)$), then a constant fraction of nodes is misclustered in the minimax sense: the minimax expected fraction of misclustered nodes stays bounded away from $0$. Here $\beta=1$ is allowed too. Some condition on $n/K$ is needed: for $K=n$ every community is a single node, and no node can be misclustered.

## Expansion

For the lower bound, reduce the global mis-match ratio to a local two-point testing problem for a single node, using exchangeability of the labels, and evaluate that test's optimal error via the Chernoff–Hellinger exponent of order $1/2$, which produces $I$. For the upper bound, analyze a penalized likelihood estimator by bounding, for each candidate labeling at a given distance from the truth, the probability that its likelihood exceeds that of the truth, then summing over labelings by a peeling argument.

For $K=3$, take the least favorable sizes that the constraint allows: about $\beta n/3$ nodes in the third community and equal sizes for the other two. The local test between these two, which have $(1-\beta/3)n$ nodes together, gives the lower bound. For the upper bound let a labeling differ from the truth in $m$ nodes after the best relabeling. A node that moves from community $u$ to community $v$ changes its status with all nodes of $u$ and $v$ that do not move, so at least $m\big((1-\beta/3)n-2m\big)$ pairs change, and each of them contributes a factor of at most $e^{-I/2}$ to the bound for the probability that this labeling has the larger likelihood. Sum over the at most $\binom nm2^m$ such labelings for $m=o(n)$; when $m$ is of order $n$, the number of changed pairs is of order $n^2$.

The same two arguments prove the general statement, with $sn$ in place of $(1-\beta/3)n$. For the upper bound take the labeling in the class that maximizes the likelihood with the edge probabilities $a/n$ and $b/n$. The factor $e^{-I/2}$ per changed pair is also a bound if the true probabilities are larger than $a/n$ within communities and smaller than $b/n$ between them, because the exponential moment behind it is monotone in the true probability. Let a labeling differ from the truth in $m$ nodes after the best relabeling, and let $\eta>0$ be small.

- If $m\le\eta n/K$, at least $m(sn-2m)$ pairs change, and there are at most $\binom nm(K-1)^m$ such labelings. By the union bound they contribute at most a constant times $K\exp\big(-(s-2\eta/K)\,nI/2\big)$ to the expected fraction of misclustered nodes. The factor $K$ does not matter, because $\log K=o(nI/K)$.
- For every $m$ at least $\frac{mn}{2\beta K}$ pairs change. Let $n_{uv}$ be the number of nodes with the true label $u$ and the new label $v$. Let $D$ be the sum of all $n_{uv}$ except, for each $u$, a largest one, and let $D'$ be the sum of all except, for each $v$, a largest one. In the community $u$ with $n_u$ nodes at least $\frac12n_u(n_u-\max_vn_{uv})$ pairs are separated. The same holds for the new communities with $u$ and $v$ exchanged, and all sizes are at least $\frac n{\beta K}$. So at least $\frac n{2\beta K}(D+D')$ pairs change. Moreover $m\le D+D'$: give each $u$ a label $v$ with the largest $n_{uv}$. If several $u$ get the same $v$, let the one with the largest $n_{uv}$ keep it and give the others free labels. The nodes missed by this relabeling are at most those counted in $D$ and, for the $u$ that had to change, the $n_{uv}$ they gave up, which are counted in $D'$.
- If $m\ge\eta n/K$, there are at most $(enK/m)^m\le(eK^2/\eta)^m$ such labelings, and each is at least as likely as the truth with probability at most $\exp\big(-\frac{mnI}{4\beta K}\big)$. Since $\log K=o(nI/K)$, and $n/K\to\infty$ because $I$ is bounded, their total probability is at most $\exp\big(-\frac{\eta n}K\cdot\frac{nI}{8\beta K}\big)$ up to a constant factor, which is negligible. Then let $\eta\to0$.

For the lower bound take two communities of nearly equal size with $(1+o(1))sn$ nodes together, chosen so that each of them can still lose or gain $o(n/K)$ nodes; for $\beta>1$ the other communities can take up the rest within the allowed range. Give $q=o(n/K)$ nodes of the two communities independent random labels, one of these two, and reveal all other labels. The test between the two communities has error $\exp(-(1+o(1))\,s\,nI/2)$ for each of these nodes. Indeed the two laws of its edges have the affinity $\exp(-(1+o(1))\,s\,nI/2)$. Under the law proportional to their geometric mean the log-likelihood ratio has mean $o(snI)$, because the two communities have nearly equal size, and variance $O(snI)$. So it is $o(snI)$ in probability, and the error is the affinity up to a factor $e^{-o(snI)}$. The other nodes of the two communities fix the labels up to a constant factor in the loss. The factor $q/n$ does not change the exponent if $\log(n/q)=o(nI/K)$, which can be arranged because $\log K=o(nI/K)$. For $\beta=1$ this fails, because no node can change community alone.

For the last statement, give every community $\lfloor n/K\rfloor$ or $\lceil n/K\rceil$ nodes. These sizes are allowed, because the class is not empty: some community in it has at most $n/K$ nodes and some has at least $n/K$. Pair up communities, keep at least half of each as known anchors, and encode independent bits by swapping one node of one community with one node of the other. Since $n\ge2K$, every community has at least two nodes, so the number of bits is at least a constant times $n$, also when $n/K$ stays bounded. A change of one bit changes the law of only $O(n/K)$ edges, so the two laws have an affinity bounded away from $0$, and a positive fraction of the bits is wrong on average. The anchors fix the labels at the cost of a constant factor in the loss.

## Depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)

## Proof depends on

- [Block-model graph law as a probability mass function](../../../../GraphTheory/random-graphs/random-graphs-exponential-families-and-block-mod/sbm-graph-pmf.md)
- [Exact recovery threshold for the two-community stochastic block model](exact-recovery-threshold-two-community-block-model.md)

## Sources

- A. Y. Zhang and H. H. Zhou, *Minimax rates of community detection in stochastic block models*, Annals of Statistics 44(5) (2016), Theorem 1.1. <https://doi.org/10.1214/15-AOS1428>
