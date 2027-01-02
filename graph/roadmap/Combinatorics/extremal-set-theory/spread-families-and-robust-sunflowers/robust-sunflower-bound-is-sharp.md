# The robust sunflower bound is sharp up to lower-order terms

For every sufficiently large $\ell$ there is an $\ell$-uniform family of at least $\big((\log_2 \ell)/8\big)^{\ell - \sqrt{\ell}} = (\log \ell)^{\ell(1 - o(1))}$ subsets of a finite set that contains no $(1/2, 1/2)$-[robust sunflower](robust-sunflowers-and-satisfying-systems.md). Moreover, for all $0<\alpha<1$, $0<\beta<1$ and $\eta>0$, there is no $\ell_0$ such that for every $\ell\ge\ell_0$ every $\ell$-uniform family of more than $(\log \ell)^{\ell(1 - \eta)}$ subsets of a finite set contains an $(\alpha, \beta)$-robust sunflower; here $\log$ is the natural logarithm. Hence, for each fixed $0<\alpha,\beta<1$ and $\eta>0$, there are counterexamples to the threshold $(\log\ell)^{\ell(1-\eta)}$ for arbitrarily large $\ell$.

## Proof sketch

For the first statement, let $\varepsilon = 1/\sqrt{\ell}$, take pairwise disjoint blocks $X_1, \dots, X_\ell$ of size $m = \lfloor\log_2(\varepsilon \ell)\rfloor$, and let $\hat{\mathcal{F}}$ be the family of sets with exactly one element in each block. Greedily choose $\mathcal{F} \subseteq \hat{\mathcal{F}}$ with $|S \cap S'| \le (1 - \varepsilon)\ell$ for all distinct $S, S' \in \mathcal{F}$; this keeps $|\mathcal{F}| \ge 2^{-\ell} m^{(1-\varepsilon)\ell} \ge \big((\log_2 \ell)/8\big)^{\ell - \sqrt{\ell}}$. A robust sunflower in $\mathcal{F}$ with kernel $K$ has two distinct members containing $K$, so $|K| \le (1 - \varepsilon)\ell$ and at least $\varepsilon\ell$ blocks are disjoint from $K$. A random set $W$ of density $1/2$ misses one of these blocks with probability at least $1 - (1 - 2^{-m})^{\varepsilon\ell} \ge 1 - 1/e > 1/2$, and then $W$ contains no $S \setminus K$ with $S \in \mathcal{F}$.

## Remarks

By [Rossman's robust sunflower lemma](rossman-robust-sunflower-lemma.md) there is an absolute constant $C$ such that, for $\ell\ge2$, $0<\alpha<1$ and $0<\beta\le1/e$, every $\ell$-uniform family of more than $(C\log(\ell/\beta)/\alpha)^\ell$ sets contains an $(\alpha,\beta)$-robust sunflower; for fixed $\alpha,\beta$ this threshold is $(\log\ell)^{\ell(1+o(1))}$. So it cannot be lowered to $(\log\ell)^{\ell(1-\eta)}$ for any constant $\eta>0$.

For greater $\beta$ and $\ell\ge2$ the threshold follows from the case $1/e$ with a greater $C$, since $\log(e\ell)\le(1+1/\log2)\log(\ell/\beta)$ and robustness is monotone in $\beta$.

These remarks are not part of the formal statement.

## Sources

- Ryan Alweiss, Shachar Lovett, Kewen Wu, Jiapeng Zhang, "Improved bounds for the sunflower lemma", Annals of Mathematics 194(3) (2021), STOC (2020); arXiv:1908.08483, Lemma 3.1.
