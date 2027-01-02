# Tree probabilities in Aldous' beta-splitting model

Let $\beta>-2$, and let $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$ be the beta function. The beta-splitting laws are the laws

$$q_n^\beta(i)=\frac{\binom ni B(\beta+i+1,\beta+n-i+1)}{\sum_{j=1}^{n-1}\binom nj B(\beta+j+1,\beta+n-j+1)},\qquad n\ge2,\quad 1\le i\le n-1.$$

For $m\ge2$ put

$$a_m(\beta)=\frac{\Gamma(2\beta+m+2)}{\Gamma(m+1)}\int_0^1(1-x^m-(1-x)^m)\,x^\beta(1-x)^\beta\,dx.$$

**Theorem.** Let $P^\beta$ be a [Markov branching model](markov-branching-model.md) with the splitting laws $(q_n^\beta)_{n\ge2}$. Then for every nonempty finite set $X$ of natural numbers, with $n=|X|$, and every [rooted binary tree](../../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md) $\tau$ with tips labelled by $X$,

$$P_X^\beta(\tau)=\frac{\Gamma(\beta+2)^n\,2^{n-1}}{\Gamma(\beta+n+1)}\prod_{v}\frac{\Gamma(\beta+\lambda(v)+1)}{\Gamma(\lambda(v)+1)\,a_{\lambda(v)}(\beta)},$$

where the product runs over the internal vertices $v$ of $\tau$ and $\lambda(v)$ is the number of tips descending from $v$.

See [Interval-splitting models are sampling consistent](interval-splitting-models-are-sampling-consistent.md) for a family of models that contains this one.

## Remarks

The source's claims beyond the statement above. The laws $q_n^\beta$ are the splitting laws of the [Yule–Harding (ERM) model](yule-harding-erm-model-is-markov-branching.md) when $\beta=0$ and those of the [uniform (PDA) model](uniform-pda-model-is-markov-branching.md) when $\beta=-3/2$.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Proposition 4.8 (beta-splitting law). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
