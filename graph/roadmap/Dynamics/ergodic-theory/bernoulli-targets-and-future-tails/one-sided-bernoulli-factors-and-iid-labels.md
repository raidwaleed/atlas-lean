# One-sided Bernoulli factors and labels with independent readings

Let $T:X\to X$ be a measurable map that preserves a probability $\mu$ on $(X,\mathcal B)$, and let $p=(p_a)_{a\in A}$ be a probability law on a nonempty finite discrete alphabet $A$. Neither ergodicity nor an inverse is assumed, and $(X,\mathcal B)$ may be any measurable space. Let $\sigma(y)_j=y_{j+1}$ be the left shift on $A^{\mathbb N}$, with the product σ-algebra and the law $p^{\mathbb N}$. For a measurable label $f:X\to A$, write

$$
\Phi_f(x)=(f(T^jx))_{j\ge0}.
$$

A factor map onto the shift is a measurable $\pi:X\to A^{\mathbb N}$ with $\pi_*\mu=p^{\mathbb N}$ and $\pi T=\sigma\pi$ almost everywhere.

1. The map $\Phi_f$ is measurable and $\Phi_fT=\sigma\Phi_f$ everywhere. It has law $p^{\mathbb N}$ if and only if for every $n\ge1$ and all $a_0,\dots,a_{n-1}\in A$

$$
\mu\{x: f(T^jx)=a_j\text{ for }0\le j<n\}=\prod_{j<n}p_{a_j}.
$$

2. The assignment $f\mapsto\Phi_f$ is a bijection from the labels with this property to the factor maps onto the shift, both up to equality almost everywhere. Its inverse sends $\pi$ to the reading $x\mapsto\pi(x)_0$ at time zero.
3. If such a label exists, then, with natural logarithms in both entropies,

$$
H(p)=-\sum_{a:p_a>0}p_a\log p_a\le h_\mu(T).
$$

The theorem does not produce a label from an entropy bound.

## Depends on

- [The one-sided left shift](../mixing/shift.md)
- [Product measure for an arbitrary family of probability spaces](../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md) and [the product σ-algebra](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Measure preservation](../ergodic-theorems-and-averages/measure-preserving-transformations/transporting-a-measure-exactly.md)
- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Measure of a cylinder under a product measure](../kolmogorov-sinai-entropy/infinite-pi-cylinder-word.md) and [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md), for item 1
- [Almost-everywhere semiconjugacy passes to iterates](../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md) and [iterates of the shift](../mixing/shift-iterate-apply.md), for item 2
- [Entropy does not increase under factors](../kolmogorov-sinai-entropy/ks-entropy-le-of-factor-ae.md) and [the entropy of a Bernoulli shift](../kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md), for item 3

## Related results

- [Which iid observations can an automorphism produce?](bernoulli-observations-of-automorphisms.md): two-sided targets, for an invertible source.

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, 2019 preprint, [arXiv:1804.05269v3](https://arxiv.org/abs/1804.05269v3), §3, Lemma 3.3, pp. 10–11, for the coding of an action by a partition (not read; unverified).
- The statement for maps without an inverse and its proof are derived here.
