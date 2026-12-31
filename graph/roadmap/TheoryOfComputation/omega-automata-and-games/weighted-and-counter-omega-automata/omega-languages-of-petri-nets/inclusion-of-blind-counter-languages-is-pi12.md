# Inclusion and equality of blind-counter ω-languages lie in Π¹₂

Let $\Gamma$ be a finite alphabet and $(\mathcal P_z)_{z \in \mathbb N}$ an effective enumeration (Gödel numbering) of the [real-time Büchi $4$-blind-counter automata](real-time-buchi-blind-counter-automata.md) over $\Gamma$: the map $z \mapsto \mathcal P_z$ is computable, every such automaton occurs, and an index of a given automaton can be computed from it. The source fixes no particular numbering; the page assumes one of this kind. The sets

$$
\{(z, z') \in \mathbb N^2 : L(\mathcal P_z) \subseteq L(\mathcal P_{z'})\}
\quad\text{and}\quad
\{(z, z') \in \mathbb N^2 : L(\mathcal P_z) = L(\mathcal P_{z'})\}
$$

belong to the [analytical class $\Pi^1_2$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md), subsets of $\mathbb N^2$ being identified with subsets of $\mathbb N$ through a computable pairing function.

## Remarks

The source's claims beyond the statement above. The source states this membership and obtains it from the fact that, for Turing machines reading infinite words, inclusion and equality of the accepted $\omega$-languages lie in $\Pi^1_2$, which it cites from its references (proof of Theorem 6.1, p. 264).

## Depends on

- [Real-time Büchi blind-counter automata](real-time-buchi-blind-counter-automata.md)
- [The analytical class $\Pi^1_n$](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi.md)

## Proof depends on

- [Accepting runs of real-time counter automata coded by functions](accepting-runs-of-counter-automata-coded-by-functions.md): with $k=4$, membership of a coded word in $L(\mathcal P_z)$ is $\exists\rho$ followed by the $\Pi^0_2$ condition $\forall n\,\mathrm{Step}\wedge\forall n\exists m\,\mathrm{Fin}$.
- [Prenex oracle formulas](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-formula.md) and [the truth of a predicate form](../../../degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md): number and function quantifiers are bound one at a time over a matrix, the first remaining argument each time.
- [Reduced quantifier prefix](../../../degrees-and-hierarchies/analytical-hierarchy/function-prefix.md) and [alternations of function quantifiers](../../../degrees-and-hierarchies/analytical-hierarchy/alternations.md): the prefixes $\forall\forall\exists$ and $\forall\forall\forall\forall\exists\exists$ begin with $\forall$ and have one alternation.
- Prenex rules for quantifiers over disjoint variables: $\neg\forall x\,\varphi\leftrightarrow\exists x\,\neg\varphi$ and $\neg\exists x\,\varphi\leftrightarrow\forall x\,\neg\varphi$; $\exists x(\varphi\vee\psi)\leftrightarrow(\varphi\vee\exists x\,\psi)$ and $\forall x(\varphi\wedge\psi)\leftrightarrow(\varphi\wedge\forall x\,\psi)$ when $x$ does not occur in $\varphi$, which use that $\mathbb N$ and $\mathbb N\to\mathbb N$ are nonempty; $\forall x(\varphi\vee\psi)\leftrightarrow(\varphi\vee\forall x\,\psi)$ and $\exists x(\varphi\wedge\psi)\leftrightarrow(\varphi\wedge\exists x\,\psi)$ when $x$ does not occur in $\varphi$; and $\forall x\,\varphi\wedge\forall y\,\psi\leftrightarrow\forall x\forall y(\varphi\wedge\psi)$, $\exists x\,\varphi\vee\exists y\,\psi\leftrightarrow\exists x\exists y(\varphi\vee\psi)$ for distinct variables (plain text). A Boolean combination of the bits of finitely many oracle matrices is an oracle matrix (plain text).\n- [Definition of pairing two natural numbers](../../../../SetTheory/sets-functions-relations/pairing-two-natural-numbers/definition-of-pairing-two-natural-numbers.md) and [pairing natural numbers is primitive recursive](../../../../Logic/proof-theory/heyting-arithmetic/primitive-recursive-pairing.md): the free number $x$ is read as the pair $\langle z,z'\rangle$, and for the second inclusion in the equality as the swapped pair $\langle z',z\rangle$; the two indices are recovered before swapping them by the computable projections of the unpairing ([The first projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md), [The second projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)); unpairing is primitive recursive and inverse to pairing (Mathlib, `Primrec₂.natPair`, `Primrec.unpair`, `Nat.unpair_pair`, `Nat.pair_unpair`).

## Expansion

- Formalize the membership of both sets in $\Pi^1_2$.

## Sources

- O. Finkel and M. Skrzypczak, *On the expressive power of non-deterministic and unambiguous Petri nets over infinite words*, Fundamenta Informaticae 183(3–4), 2021, pp. 243–291, doi:10.3233/FI-2021-2088; read as arXiv:2107.04025v2, <https://arxiv.org/abs/2107.04025v2>, which carries the journal page numbers used here, supplies the automata and their Gödel numbering (§2.1, pp. 247–248; §5, pp. 262–263); the membership in $\Pi^1_2$ is derived here.
