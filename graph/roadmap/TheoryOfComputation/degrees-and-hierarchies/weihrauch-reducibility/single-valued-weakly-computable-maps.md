# Single-valued weakly computable maps into computable metric spaces are computable

Take a represented space $X$ and a single-valued partial function
$f:\subseteq X\to Y$, where the computable metric space $Y$ carries its Cauchy
representation. If $f\le_W\mathrm{WKL}$, where $\mathrm{WKL}$ is the path problem
for infinite binary trees, then $f$ has a computable realizer. That is, one
algorithm takes any name of any $x\in\operatorname{dom}(f)$ to a name of $f(x)$.

## Depends on

- [Represented space](represented-space.md)
- [Computable metric space](computable-metric-space.md)
- [Cauchy representation](cauchy-representation.md)
- [Computable and continuous problems](computable-and-continuous-problems.md)
- [Weak computability and the path problem for binary trees](weak-computability.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Proof depends on

- [Kőnig's lemma for inverse systems](../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md)

## Sources

- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*][brattka2011effectivechoice], *Bull. Symbolic Logic* 17(1) (2011), 73–117. In arXiv:0905.4685v4: the paragraph after Proposition 2.8 and Corollary 2.11 (p. 11).

[brattka2011effectivechoice]: https://arxiv.org/abs/0905.4685v4
