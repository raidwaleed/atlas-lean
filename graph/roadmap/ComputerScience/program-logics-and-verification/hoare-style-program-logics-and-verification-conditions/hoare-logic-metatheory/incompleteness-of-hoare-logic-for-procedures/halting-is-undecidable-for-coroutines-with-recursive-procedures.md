# Halting is undecidable for coroutines with recursive procedures

Fix any interpretation $I$ whose domain is finite and has at least two elements. There is no
algorithm that decides, given a program in [Clarke's coroutine language](clarke-s-coroutine-language.md)
$L_{c,r}$, whether it terminates in $I$ from its initial values.

## Depends on

- [Clarke's coroutine language](clarke-s-coroutine-language.md)
- [Algol-like programs with procedure parameters](algol-like-programs-with-procedure-parameters.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Coroutines with recursive procedures simulate two-stack machines](coroutines-simulate-two-stack-machines.md)
- [Halting is undecidable for two-stack machines](halting-is-undecidable-for-two-stack-machines.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The [simulation](coroutines-simulate-two-stack-machines.md) and the
[two-stack halting problem](halting-is-undecidable-for-two-stack-machines.md) are stated for the same
[two-stack machines](two-stack-machines.md). The simulation, with initial values that differ for its two
constant variables, reduces the two-stack halting problem to the termination of programs in $I$. The
reduction is derived here; no further steps need pages.

## Sources

- E. M. Clarke Jr., [Programming Language Constructs for Which It Is Impossible To Obtain Good Hoare Axiom Systems](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/emc/www/papers/Papers%20In%20Refereed%20Journals/79_impossible_hoareaxiom.pdf), *Journal of the ACM* 26(1):129–147, 1979, §8, Lemma 8.1 and its proof, pp. 144–145, including cases (1)–(3) and Figure 3; §3, p. 134, for the instruction counter in the earlier queue simulation.
