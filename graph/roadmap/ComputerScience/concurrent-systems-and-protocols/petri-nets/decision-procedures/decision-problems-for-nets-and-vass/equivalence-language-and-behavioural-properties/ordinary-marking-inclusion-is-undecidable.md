# Inclusion of reachability sets of ordinary Petri nets is undecidable

Consider two ordinary Petri nets $A,B$ with initial markings on the
same finite set of indexed places. All arcs have weight one. The
transitions and initial markings can differ. Write $R(A)$ and $R(B)$
for the sets of all markings reachable from the respective initial
markings, including those markings themselves.

**Theorem (Rabin).** It is undecidable whether $R(A)\subseteq R(B)$.
More precisely, no total multi-stack machine decides this question on
the [ordinary pair codes](marking-equivalence-and-comparison-nets/marking-equivalence.md),
rejecting malformed inputs. Require each net to have at least one place
or transition. With no places the only marking is the empty tuple.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Marking equivalence of Petri nets](marking-equivalence-and-comparison-nets/marking-equivalence.md) for the pair code, excluding a net with neither places nor transitions
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Diophantine roots reduce to failure of ordinary marking inclusion](diophantine-roots-and-failure-of-marking-inclusion.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Some multi-stack machine has an undecidable halting set](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable predicates are closed under negation](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-pred-not.md)
- [Decidability transfers along mapping reductions](../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Check the substitution of a numerical input into the Diophantine
representation and the reversal of the inclusion answer. The request
for a source proving [weak polynomial computation](weak-computation-of-nonnegative-polynomials.md)
remains open.

## Sources

Rabin did not publish the result. Baker described the proof in a
technical memo, and Hack used the result to prove undecidability of
equality of reachability sets. The credit below concerns the theorem
and the proof idea via Hilbert's tenth problem. The detailed argument
using the linked reductions is derived here.

- Javier Esparza and Mogens Nielsen, "Decidability issues for Petri nets: a survey", *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994; read as arXiv:2411.01592v1, <https://arxiv.org/abs/2411.01592v1>: Section 4, paragraph "Marking equivalence", of arXiv:2411.01592v1, which states the result and its proof idea and credits it to Rabin and to Baker's memo.
