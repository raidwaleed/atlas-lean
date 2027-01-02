# The outgoing constant table of IMP constant folding approximates the final state

Let $t : \mathbb{N} \to \mathbb{N} \cup \{\bot\}$ be a [constant table](const-table.md), $c$ an IMP [command](../../the-imp-language/operational-semantics-of-imp/cmd.md) and $(\operatorname{fold}_t(c), t')$ the pair returned by the pass of [constant folding and propagation of IMP commands](fold.md) from $t$: the folded command and the outgoing table. If $t$ [approximates](const-approx.md) the [state](../../the-imp-language/operational-semantics-of-imp/state.md) $s$ and $c$ run from $s$ terminates in $f$ under the [big-step semantics](../../the-imp-language/operational-semantics-of-imp/big-step.md), then $t'$ approximates $f$: every variable that the outgoing table records as holding the constant $n$ holds $n$ in $f$.

## Depends on

- [Constant tables for IMP constant folding](const-table.md)
- [A constant table approximates an IMP state](const-approx.md)
- [Constant folding and propagation of IMP commands](fold.md)
- [Big-step semantics of IMP](../../the-imp-language/operational-semantics-of-imp/big-step.md)

## Proof depends on

- [Constant folding preserves the value of an IMP arithmetic expression when the table agrees with the state](afold-eval.md)

## Sources

- F. Nielson, H. R. Nielson and C. Hankin, *Principles of Program Analysis*, Springer, 1999, Section 2.1 (not read; unverified), for constant propagation.

The statement for this pass and its proof are derived here.
