# CNF decompositions of consistency checkers give monotone circuits

Use the notions of [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md). If a consistency checker $f_C$ has a CNF decomposition $C_C$ with auxiliary variables $\mathbf y$, then $f_C$ is computed by a
[well-formed](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md) [monotone flat circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md) with $|\mathbf x|$ input gates and
$O\bigl((|\mathbf y| + 1)(|C_C| + 1)\bigr)$ further gates.

## Depends on

- [CNF decompositions of propagators and consistency checkers](cnf-decomposition-of-a-propagator.md)
- [Monotone circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-monotone-circuit.md)
- [Well-formed flat circuits](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/well-formed-circuit.md)
- [Evaluation of a flat Boolean circuit](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/circuit-eval.md)

## Proof depends on

- [Checker decompositions without negative input literals](checker-decompositions-without-negative-input-literals.md)
- [Checker decompositions with one negative literal per clause](checker-decompositions-with-one-negative-literal-per-clause.md)
- [Layered monotone circuits for unit propagation with one negative literal per clause](layered-monotone-circuits-for-unit-propagation.md)

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, "Circuit complexity and decompositions of global constraints", *Proceedings of the Twenty-First International Joint Conference on Artificial Intelligence (IJCAI 2009)*, 412–417, [https://www.ijcai.org/proceedings/2009/76](https://www.ijcai.org/proceedings/2009/76), numbering of arXiv:0905.3757v1: Lemmas 2–4 and Corollaries 2–3 of §4, with their proofs, pp. 5–6; the source uses $|\mathbf y|$ layers and writes $O(n|C_C|)$.
