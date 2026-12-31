# A role-chain inclusion problem for finitely presented group words

A role denotes a binary relation on a common nonempty set, which may be infinite.
A chain is a nonempty string of roles, read from left to right: $(x,z)\in R;S$ means
that some $y$ satisfies $(x,y)\in R$ and $(y,z)\in S$. An equation $p=R$ requires the
chain $p$ and the single role $R$ to denote the same relation on the entire set.

Given finitely many such equations, a chain $q$ and a distinguished role $E$, it is
undecidable whether $q\subseteq E$ in every interpretation satisfying the equations.
Allowing the empty domain as well does not affect the question.

More precisely, let $G=\langle X\mid L\rangle$ be a group given by a finite presentation,
with relators written as words. The group need not be finite. Give each $g\in X$ two role
names $R_g,R_{g^{-1}}$ for its positive and negative letters. These are independent relation
symbols, not a role and its relational converse. Write $p_w$ for the chain spelling a word
$w$ in these names, using the additional role $E$ for the empty word.

Use the following equations, with $R$ ranging over the signed letter roles:

$$
E;E=E,\qquad E;R=R,\qquad R;E=R,
$$

$$
R_g;R_{g^{-1}}=E,\qquad R_{g^{-1}};R_g=E\quad(g\in X),\qquad
p_\ell=E\quad(\ell\in L).
$$

The following conditions are equivalent:

1. The word $w$ represents the identity of $G$.
2. Every interpretation satisfying the equations has $p_w=E$.
3. Every such interpretation has $p_w\subseteq E$.

There is no requirement that $E$ be the diagonal. When the first condition fails, there
is a counterexample to inclusion on $G$ itself in which $E$ is the diagonal and the signed
letter roles are graphs of right translations. There is a fixed finite presentation for
which condition 3 is undecidable with only $w$ varying.

## Depends on

- [Group given by generators and relations](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Homomorphisms out of a presented group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/universal-property-of-presented-groups.md)
- [Novikov–Boone theorem](../../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)
- [Multi-stack decidability and computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

The role-chain result is derived here. For the context of role-value map subsumption
and the SE fragment only:

- Paolo Pareti, George Konstantinidis and Fabio Mogavero, *Satisfiability and containment
  of recursive SHACL*, *Journal of Web Semantics* 74 (2022), article 100721,
  [doi:10.1016/j.websem.2022.100721](https://doi.org/10.1016/j.websem.2022.100721),
  section on SCL satisfiability, discussion of the SE fragment (not read; unverified).
