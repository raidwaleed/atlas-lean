# Interval-splitting models are sampling consistent

Let $f\colon(0,1)\to[0,\infty)$ be a measurable function with $f(x)=f(1-x)$ and

$$0<\int_0^1x(1-x)f(x)\,dx<\infty.$$

For $n\ge2$ and $1\le i\le n-1$ put

$$q_n^f(i)=\frac{\binom ni\int_0^1x^i(1-x)^{n-i}f(x)\,dx}{\int_0^1(1-x^n-(1-x)^n)f(x)\,dx}.$$

These integrals are finite and the denominator is positive. A [Markov branching model](markov-branching-model.md) with the splitting laws $(q_n^f)_{n\ge2}$ is called an *interval-splitting model*.

**Theorem.** Every interval-splitting model is [sampling consistent](sampling-consistency-of-tree-shape-models.md).

For $\beta>-2$ and $f(x)=x^\beta(1-x)^\beta$ the laws $q_n^f$ are the splitting laws of [Aldous' beta-splitting model](tree-probabilities-in-aldous-beta-splitting-model.md).

## Remarks

Suppose that $\int_0^1f(x)\,dx=1$. Split the unit interval at a random point with density $f$ and place $n\ge2$ independent uniform tips in it, independent of this point. Given that there is a tip on each side, the number of tips on the left has the law $q_n^f$, because the number of tips on the left of $x$ is binomial with parameters $n$ and $x$. The interval-splitting model repeats this, with new independent random points, in every set of at least two tips that a split leaves. This is derived here and is not part of the formal statement.

The same procedure with any probability density $f$ on $(0,1)$, also without $f(x)=f(1-x)$, gives a sampling consistent model: it is the interval-splitting model of the symmetric density $\frac12(f(x)+f(1-x))$, because a tree does not tell its left subtree from its right one. This is derived here and is not part of the formal statement.

For $\beta>-1$ the function $x^\beta(1-x)^\beta$ has the finite integral $B(\beta+1,\beta+1)$ over $(0,1)$, where $B$ is the beta function, and division by it does not change the laws $q_n^f$. This is derived here and is not part of the formal statement.

## Proof sketch

(derived here from the prerequisites; not the source's proof)

Give a split of $n$ tips into a set of $i\ge1$ tips and a set of $n-i\ge1$ tips the weight $\int_0^1(x^i(1-x)^{n-i}+x^{n-i}(1-x)^i)f(x)\,dx$. In the model the root split has a probability proportional to this weight. The tip $n+1$ can join either set of a split of the first $n$ tips, and

$$x^{i+1}(1-x)^{n-i}+x^i(1-x)^{n+1-i}=x^i(1-x)^{n-i}.$$

So, given that the tip $n+1$ is not alone on its side of the root, the split that it leaves on the first $n$ tips has the law of the root split of a tree with $n$ tips. If the tip $n+1$ is alone on its side, its deletion leaves a tree with $n$ tips that has the law of the model. By its defining formula the model on another set of tips is obtained by relabelling the tips, so the claim follows by induction on $n$, applied to the subtree at the root that contains the tip $n+1$.

## Depends on

- [Markov branching model](markov-branching-model.md)
- [Sampling consistency of tree-shape models](sampling-consistency-of-tree-shape-models.md)
- [Tree probabilities in Aldous' beta-splitting model](tree-probabilities-in-aldous-beta-splitting-model.md)

## Proof depends on

None.

## Sources

- Amaury Lambert, "Probabilistic Models for the (sub)Tree(s) of Life", arXiv:1603.03705. <https://doi.org/10.48550/arXiv.1603.03705> Published version: Brazilian Journal of Probability and Statistics 2017, 31(3) 415-475, <https://doi.org/10.1214/16-BJPS320>.
