# Cali-Gottlob-Pieris: query answering under sticky tuple-generating dependencies

Sticky sets of tuple-generating dependencies, defined by a variable-marking procedure, allow conjunctive query answering by first-order rewriting, which places it in AC0 in data complexity, while the combined complexity is EXPTIME-complete and NP-complete for bounded arity.

**Theorem (Calì, Gottlob and Pieris, 2012).** A *tuple-generating dependency* (TGD) is a sentence $\forall \bar x \forall \bar y\,(\varphi(\bar x, \bar y) \to \exists \bar z\, \psi(\bar x, \bar z))$ with $\varphi$ (the body) and $\psi$ (the head) conjunctions of relational atoms; as in the source, TGDs are assumed in normal form with a single head atom. *Boolean conjunctive query answering* under a finite set $\Sigma$ of TGDs asks, given a finite database $D$ and a Boolean conjunctive query $q$, whether $q$ holds in every model of $D \cup \Sigma$. The marking procedure marks variables of the bodies of $\Sigma$: first, for every TGD and every body variable that does not occur in its head atom, mark all occurrences of that variable in the body; then repeat until nothing changes: if a body variable $v$ of a TGD $\sigma$ occurs in the head atom of $\sigma$ at a position $\pi$, and some TGD has a marked variable at position $\pi$ in its body, mark every occurrence of $v$ in the body of $\sigma$. $\Sigma$ is *sticky* if no TGD has a marked variable occurring more than once in its body. For sticky sets of single-head TGDs, Boolean conjunctive query answering

1. is first-order rewritable: for every fixed $\Sigma$ and $q$ there is a union of conjunctive queries $q_\Sigma$ with $D \cup \Sigma \models q$ if and only if $D \models q_\Sigma$ for all finite $D$; hence it is in $\mathsf{AC}^0$ in data complexity;
2. is $\mathsf{EXPTIME}$-complete in combined complexity, and $\mathsf{NP}$-complete when the arity of the schema is bounded by a constant.

A TGD with several head atoms is not split into several TGDs, since that would lose the correlation through shared existential variables (for example in $P(x) \to \exists y\, (R(x, y) \wedge S(x, y))$); the normal form instead uses a fresh head predicate holding all head variables, followed by projection TGDs, and stickiness is checked on the normalized set.

## Expansion

The rewriting is obtained by backward resolution of $q$ with the TGDs, using piece unifiers and factorization; stickiness guarantees that in every query of the rewriting each variable that does not come from $q$ occurs only once. Such a variable is introduced as a body variable of a TGD that does not occur in its head; it is marked, so it occurs once in this body. In a later step it can be passed on only through a position at which a marked variable stood, and by the marking procedure the body variable that takes its place is marked and occurs once too. So, up to the names of such variables, the queries of the rewriting are built from finitely many atoms, their number depending only on $q$ and $\Sigma$. A second copy of an atom that differs only in these names is redundant, and the rewriting is finite. (Variables that are joined in $q$ itself can disappear: with $R(x) \to \exists y\, S(x, y)$ the query $S(x, y) \wedge S(z, y)$ is factorized and resolved to $R(x)$.) The combined upper bound cannot be obtained by listing these queries, because their number of atoms is polynomial only for bounded arity. Take the TGDs $R_{i+1}(a, b, \bar u, a) \wedge R_{i+1}(a, b, \bar u, b) \to R_i(a, b, \bar u)$ for $0 \le i < n$, where $\bar u$ has $i$ entries; no variable is marked, so the set is sticky. On the database that consists of $A(0)$, $B(1)$ and all facts $R_n(0, 1, \bar w)$ with $\bar w \in \{0, 1\}^n$, the query $\exists a \exists b\, (A(a) \wedge B(b) \wedge R_0(a, b))$ holds, but no longer if one of the facts for $R_n$ is deleted, so a disjunct of the rewriting that is true there has at least $2^n$ atoms. Instead, an alternating procedure guesses a proof of the query and uses only polynomial space, and alternating polynomial space equals $\mathsf{EXPTIME}$. When the arity is bounded, there are only polynomially many atoms up to the names of the variables that occur once, and a nondeterministic procedure guesses one rewritten query together with a polynomial-size certificate of its derivation and a homomorphism into $D$. Hardness reduces from alternating polynomial-space computations, and from conjunctive query evaluation for bounded arity.

Key unstated prerequisites needed before this node is ready for formalization:

- The marking procedure defining stickiness and its invariance properties under resolution steps.
- Termination and correctness of the backward-resolution rewriting with factorization.
- The polynomial (in the query, for fixed schema) bound on the size of disjuncts of the rewriting.

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)
- [The class $\mathsf{AC}^0$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ac0.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Sources

- A. Calì, G. Gottlob and A. Pieris, "Towards more expressive ontology languages: the query answering problem", Artificial Intelligence 193 (2012), pp. 87–128, [doi:10.1016/j.artint.2012.08.002](https://doi.org/10.1016/j.artint.2012.08.002) (definition of sticky sets of TGDs and the data and combined complexity of query answering under them).
- A. Calì, G. Gottlob and A. Pieris, "Advanced processing for ontological queries", Proceedings of the VLDB Endowment 3(1) (2010), [https://www.comp.nus.edu.sg/~vldb2010/proceedings/files/papers/R49.pdf](https://www.comp.nus.edu.sg/~vldb2010/proceedings/files/papers/R49.pdf) (Theorem 7 with its proof idea for the alternating procedure).
