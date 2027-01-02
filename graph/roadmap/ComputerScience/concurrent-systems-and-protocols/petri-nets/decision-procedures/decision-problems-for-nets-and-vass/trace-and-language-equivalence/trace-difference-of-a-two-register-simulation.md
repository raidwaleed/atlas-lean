# The trace difference of a two-register semi-simulation

The two nets agree on all words except possibly one: the instruction sequence of a genuine halting run followed by the termination letter.

**Lemma.** Let $P$ be any deterministic [two-register Minsky program](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) on finitely many labels, with start $s$, halt $h$, an instruction at every label but $h$, none at $h$, and all successors in the label set. For any initial register values $m,n\in\mathbb N$, take the [semi-simulation nets](two-register-semi-simulation-markings.md) $A,B$ with termination letter $f$. Only $B$ requires a recorded false zero for termination.

Write $\operatorname{Tr}$ for the [set of all finite traces](labeled-net-pair-codes.md), including the empty word and without a final marking condition. Then $\operatorname{Tr}(B)\subseteq\operatorname{Tr}(A)$ and

$$
\operatorname{Tr}(A)\setminus\operatorname{Tr}(B)=
\begin{cases}
\{wf\} & \text{if the run from }(s,m,n)\text{ reaches }h\text{ with instruction word }w,\\
\varnothing & \text{if it never reaches }h.
\end{cases}
$$

Here the run uses the actual zero tests of $P$, not the relaxed rule. The register values at halt are unrestricted. If $s=h$, the distinguishing word consists of $f$ alone.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Reachable markings in a two-register semi-simulation](two-register-semi-simulation-markings.md) for the nets, their letters and the possible control bits
- [Pair codes for trace and language equivalence of labeled Petri nets](labeled-net-pair-codes.md)

## Proof depends on

None.

## Sources

- Javier Esparza and Mogens Nielsen, *Decidability issues for Petri nets: a survey*, EIK 30(3), 1994, pp. 143–160, [arXiv:2411.01592v1](https://arxiv.org/abs/2411.01592v1), Section 2 (not read; unverified), for the trace convention.
- The exact difference for arbitrary programs and initial values is derived here.
