# Sampling-consistent Markov branching models

**Theorem.** Let $P$ be a [Markov branching model](markov-branching-model.md) with splitting laws $(q_n)_{n\ge2}$ that is [sampling consistent](sampling-consistency-of-tree-shape-models.md). Then there is a measure $\mu$ on $[0,1]$, invariant under $x\mapsto1-x$, with

$$\int_{(0,1)}x(1-x)\,\mu(dx)<\infty,$$

such that, for all $n\ge2$ and $1\le i\le n-1$,

$$q_n(i)=\alpha_n^{-1}\Big\{\binom ni\int_{(0,1)}x^i(1-x)^{n-i}\mu(dx)+n\mu(\{0\})\mathbf 1_{i=1}+n\mu(\{1\})\mathbf 1_{i=n-1}\Big\},$$

where $\alpha_n=\int_{(0,1)}(1-x^n-(1-x)^n)\mu(dx)+n\mu(\{0,1\})$.

See [Interval-splitting models are sampling consistent](interval-splitting-models-are-sampling-consistent.md) for the models in which $\mu$ has a density on $(0,1)$ and no mass at $0$ and $1$.

## Remarks

The source's claims beyond the statement above. A more general version of this theorem is credited to Haas, Miermont, Pitman and Winkel.

## Proof sketch

(outline; not compared with the source's proof)

Sampling consistency forces the root splits $(q_n)$ to be those of an exchangeable fragmentation, as follows. Deleting the tip $n+1$ from the root split of $n+1$ tips leaves a split of the first $n$ tips into two nonempty sets, unless the tip $n+1$ is alone on its side of the root. So the splitting laws, multiplied by suitable positive constants, give consistent weights on the splits of $\{1,\dots,n\}$ for all $n\ge2$, and these define an exchangeable measure on the splits of the set of all positive integers. By de Finetti's theorem this measure is a mixture, over a frequency $x$, of splits that send each tip independently to one side with probability $x$ and to the other side with probability $1-x$, together with a part that splits off single tips. The mixing measure is $\mu$ on $(0,1)$, and the second part gives the masses at $0$ and $1$, the dust atoms that peel off single tips.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705: Theorem 4.11 (characterization of sampling-consistent Markov branching models). <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
