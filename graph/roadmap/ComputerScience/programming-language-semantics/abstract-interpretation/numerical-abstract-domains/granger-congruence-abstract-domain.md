# Granger congruence abstract domain

For $a \in \mathbb{N}$ and $b \in \mathbb{Z}$ let $a\mathbb{Z} + b = \{a k + b \mid k \in \mathbb{Z}\}$, so that $0\mathbb{Z} + b = \{b\}$ and $1\mathbb{Z} + b = \mathbb{Z}$. The *Granger congruence lattice* is the complete lattice

$$
\mathcal{G} = \{\emptyset\} \cup \{a\mathbb{Z} + b \mid a \in \mathbb{N},\; b \in \mathbb{Z}\}
$$

of subsets of $\mathbb{Z}$, ordered by inclusion, with least element $\bot = \emptyset$ and greatest element $\top = \mathbb{Z}$. Pairs $(a, b)$ that denote the same subset of $\mathbb{Z}$ give the same element.

The concretization $\gamma_{\mathcal{G}} : \mathcal{G} \to \mathcal{P}(\mathbb{Z})$ maps an element to itself as a set of integers. The abstraction $\alpha_{\mathcal{G}} : \mathcal{P}(\mathbb{Z}) \to \mathcal{G}$ is given by $\alpha_{\mathcal{G}}(\emptyset) = \bot$ and, for nonempty $S \subseteq \mathbb{Z}$ and any $x_0 \in S$,

$$
\alpha_{\mathcal{G}}(S) = \gcd\{|x - y| \mid x, y \in S\}\,\mathbb{Z} + x_0.
$$

Here the greatest common divisor of a set of natural numbers, finite or infinite, is the natural number whose divisors are exactly the common divisors of the set; in particular $\gcd\{0\} = 0$.

These maps form a [Galois connection](../../static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md) between $(\mathcal{P}(\mathbb{Z}), \subseteq)$ and $\mathcal{G}$ with $\alpha_{\mathcal{G}}(\gamma_{\mathcal{G}}(g)) = g$ for every $g \in \mathcal{G}$, that is, a *Galois insertion*.

See [Inclusion of congruences of integers](inclusion-of-integer-congruences.md) for the order, [Equality of congruences of integers](equality-of-integer-congruences.md) for the pairs $(a, b)$ that denote the same subset, [Join of congruences of integers](join-of-integer-congruences.md) for the join, and [Meet of congruences of integers with a common element](meet-of-integer-congruences.md) and [Nonempty meet of congruences of integers](nonempty-meet-of-integer-congruences.md) for the meet.

## Sources

- P. Granger, "Static analysis of arithmetical congruences", *International Journal of Computer Mathematics* 30(3–4):165–190, 1989, Sections 2–3, <https://doi.org/10.1080/00207168908803778>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Section 4.3, <https://doi.org/10.1561/2500000034>
