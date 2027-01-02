# Unbounded-model satisfiability with only sequence paths and role equality

Shape constraint logic (SCL) uses constants for RDF terms, unary predicates for shapes
and filters, and binary predicates for properties, also called roles. Models have nonempty
domains and need not be finite. The base paths are roles and their converses. The base
constraints at $x$ are built from truth, $x=c$ for a constant $c$, filter and shape atoms,
negation, conjunction and restrictions

$$
\exists y\,(\pi(x,y)\land\psi(y)),
$$

where $\pi$ is a path and $\psi$ is a constraint. The **SE** fragment adds two features:

- **S**, sequence: $(\pi;\rho)(x,y)$ means $\exists z\,(\pi(x,z)\land\rho(z,y))$.
- **E**, property-pair equality: for a path $\pi$ and a single role $R$, the constraint
  $\forall y\,(\pi(x,y)\leftrightarrow R(x,y))$ compares their successor sets at $x$.

A sentence is a finite conjunction of definitions
$\forall x\,(s(x)\leftrightarrow\psi(x))$ and targets. Targets assert $s(c)$, require
$s$ of every member of a named class, or require $s$ at every source or every destination
of a specified property. In symbols the latter two forms are
$\forall x\,(\mathit{isA}(x,c)\to s(x))$ and
$\forall x\,y\,(R^{\pm}(x,y)\to s(x))$, where $R^{\pm}$ is $R$ or its converse.
Nonrecursion means that no shape refers to itself, even indirectly, through definitions.

Both of the following problems are undecidable:

1. **Formula satisfiability:** given an SE constraint $\psi(x)$, is it true at some point
   of some model? This already holds for formulas without shape atoms.
2. **Nonrecursive sentence satisfiability:** given a nonrecursive SE sentence, does some
   model satisfy it? This already holds for a single target $s(c)$ and a single definition
   of $s$ by a formula without shape atoms.

There is no prescribed bound here on the number of binary relation symbols.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A role-chain inclusion problem for finitely presented group words](a-role-chain-inclusion-problem-for-finitely-presented-group-words.md): the presentation equations and their translation countermodels.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

The two undecidability conclusions in the stated restricted forms are derived here.
For the SCL conventions and the context of the SE result via Schmidt-Schauß's role-value
map subsumption problem:

- Paolo Pareti, George Konstantinidis and Fabio Mogavero, *Satisfiability and containment
  of recursive SHACL*, *Journal of Web Semantics* 74 (2022), article 100721,
  [doi:10.1016/j.websem.2022.100721](https://doi.org/10.1016/j.websem.2022.100721),
  definition of SCL, table of SHACL components and SCL expressions, and the SE result in
  the section on SCL satisfiability (not read; unverified).
