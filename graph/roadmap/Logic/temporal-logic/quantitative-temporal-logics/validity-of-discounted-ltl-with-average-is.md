# Validity of discounted LTL with the average operator is undecidable

Adding the average operator $\varphi \oplus \psi$ to discounted LTL makes threshold validity undecidable, for every nonempty set of discounting functions, whereas without averaging, threshold model checking is decidable for the exponential discounting functions $i \mapsto \lambda^i$ with rational $\lambda \in (0,1)$ (Theorem 3 of the source).

**Theorem (Almagor, Boker and Kupferman).** For every nonempty set $\mathcal{D}$ of discounting functions, the [validity problem](discounted-ltl-validity.md) for [$\mathrm{LTL}^{\mathrm{disc}\oplus}[\mathcal{D}]$](discounted-ltl-formulas.md) is undecidable: no algorithm decides, given a formula $\varphi$ and a rational threshold $v \in [0,1]$, whether $[\![\pi, \varphi]\!] > v$ for every computation $\pi$ (Theorem 5 of the source). The proof reduces the 0-halting problem for two-counter machines and uses only the threshold $v = 1/2$.

Undecidability already holds with a single discounting function, so it is the combination of one discounting operator with averaging that causes it.

## Depends on

- [Discounting functions for LTL](discounting-functions.md)
- [Discounted LTL formulas with averaging](discounted-ltl-formulas.md)
- [Discounted LTL without averaging](discounted-ltl-without-averaging.md)
- [Satisfaction values of discounted LTL](discounted-ltl-values.md)
- [Threshold validity in discounted LTL](discounted-ltl-validity.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable for two-counter machines whose counters are unbounded when they do not halt](../../../TheoryOfComputation/undecidable-problems/extended-finite-automata/density-and-counting-of-counter-languages/halting-of-two-counter-machines-with-unbounded-counters.md)

## Sources

- S. Almagor, U. Boker and O. Kupferman, "Discounting in LTL", in *Tools and Algorithms for the Construction and Analysis of Systems (TACAS 2014)*, Lecture Notes in Computer Science 8413, Springer, 2014, pp. 424–439, doi:10.1007/978-3-642-54862-8_37; read as arXiv:1406.4249v2, <https://arxiv.org/abs/1406.4249v2>: Theorem 5 of arXiv:1406.4249v2 (the theorem in the subsection "Adding the Average Operator") and its proof.
