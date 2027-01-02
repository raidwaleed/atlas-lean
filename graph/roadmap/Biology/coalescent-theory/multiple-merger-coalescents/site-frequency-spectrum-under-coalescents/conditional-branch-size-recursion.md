# Appendix recursion for conditional branch-size probabilities

Let $\Lambda$ be a nonzero finite measure on $[0,1]$. Let $g(n,k)$ be its [block-counting Green function](block-counting-green-function.md), let $p_{n,n'}$ be its [embedded jump probabilities](embedded-block-counting-jump-probabilities.md), and let $p^{(n)}[k,b]$ be its [conditional branch-size probabilities](conditional-branch-size-probabilities.md). The integer $n$ is the initial number of leaves, $k$ is a number of branches, and $b$ is a number of leaves subtended by the specified branch.

For integers $n>k\ge2$ with $g(n,k)>0$ and $1\le b\le n-(k-1)$,

$$
p^{(n)}[k,b]
=
\sum_{\substack{k\le n'\le n-1\\g(n',k)>0}}
p_{n,n'}\frac{g(n',k)}{g(n,k)}
\left(
\mathbf 1_{\{b>n-n'\}}
\frac{b-(n-n')}{n'}
p^{(n')}[k,b-(n-n')]
+
\mathbf 1_{\{b<n'\}}
\frac{n'-b}{n'}
p^{(n')}[k,b]
\right).
$$

Here $n'$ is the block count after the first jump, and $\mathbf 1_{\{A\}}$ is $1$ if condition $A$ holds and $0$ otherwise. A term whose indicator is $0$ contributes $0$, and its conditional probability is not evaluated: for $b\le n-n'$ its argument $b-(n-n')$ would be less than $1$. The conditions $g(n,k)>0$ and $g(n',k)>0$ say that level $k$ is reached with positive probability from $n$ and from $n'$, so that the conditional probabilities at these starting states are defined. For $n=3$ and $\Lambda$ the point mass at $1$ the chain jumps from three blocks to one, $g(3,2)=0$, and there is nothing to state for $k=2$. The case $k=n$ is covered by the separate [boundary conditions](conditional-branch-size-boundaries.md).

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)
- [Embedded jump probabilities of the Λ-coalescent block-counting process](embedded-block-counting-jump-probabilities.md)
- [Green function of the Λ-coalescent block-counting process](block-counting-green-function.md)
- [First-jump recursion for the block-counting Green function](block-counting-green-function-recursion.md)
- [Conditional branch-size probabilities at a coalescent level](conditional-branch-size-probabilities.md)
- [Boundary conditions for conditional branch-size probabilities](conditional-branch-size-boundaries.md)

## Proof depends on

- The Appendix's conditional first-jump identity.
- The first-jump decomposition in the proof of the Appendix proposition.
- The proof's two alternatives for the initial $(n-n'+1)$-split, according to whether it occurs among lineages subtended by the specified branch or among the other lineages.

## Expansion

- Prove that $g(m,k)=\mathbb P_m(H_k)/(-q_{kk})$ for integers $m\ge k\ge2$, where $H_k$ is the event that the block-counting process reaches $k$, $\mathbb P_m$ is its law started from $m$ and $-q_{kk}$ is its total jump rate at $k$. So $g(m,k)>0$ is exactly the domain on which $p^{(m)}[k,\cdot]$ is defined, and $g(n,k)>0$ covers the denominator.
- Prove the conditional first-jump identity on this domain: given $H_k$, the first jump from $n>k$ leads to $n'\ge k$ with probability $p_{n,n'}g(n',k)/g(n,k)$ (Birkner, Blath and Eldon, 2013, Appendix, equation (A1)). From an $n'$ with $g(n',k)=0$ the process never reaches $k$; such $n'$ are left out of the sum, so no undefined conditional probability is multiplied by zero.
- Prove that $g(n,k)=0$ for some $n>k\ge2$ only if $\Lambda$ is a multiple of the point mass at $1$. Otherwise two given blocks among $i\ge2$ merge at the positive rate $\int_{[0,1]}(1-x)^{i-2}\,\Lambda(dx)$, and every level is reached from every larger one.
- Prove the recursion from the two alternatives for the first merger, which joins $n-n'+1$ leaves into one of $n'$ lineages. If the chosen branch carries $c$ of these $n'$ lineages, the merged one is among them with probability $c/n'$, and then $b=c+(n-n')$; it is not among them with probability $(n'-c)/n'$, and then $b=c$. The first alternative occurs only for $b>n-n'$ and the second only for $b<n'$, so inactive terms need no value of the conditional probability outside its range (Birkner, Blath and Eldon, 2013, Appendix, proof of Proposition A1).
- Put the conditional first-jump identity and the two alternatives in the Appendix proof on dependency pages.
- The [level decomposition](level-decomposition-of-the-expected-spectrum.md) uses this recursion over its visited levels, which are the $k$ with $g(n,k)>0$.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612> Locator: Appendix, “A recursion for $p^{(n)}[k,b]$,” conditional first-jump display, recursion, and proposition proof.
