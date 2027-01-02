# Deferred acceptance never rejects a student from her school in a matching without justified envy

**Lemma.** Consider a [school-choice problem](school-choice-model.md) with finitely many students and schools, in which each school ranks all students in priority order above an empty seat, so that every student is acceptable to every school. Let $\nu$ be an assignment that respects the capacities and eliminates [justified envy](blocking-pairs.md): whenever a student $t$ prefers a school $c$ to $\nu(t)$, every student assigned to $c$ under $\nu$ has higher priority at $c$ than $t$. The assignment $\nu$ need not be individually rational or non-wasteful.

Run [student-proposing deferred acceptance](../many-to-one-matching/manipulation-by-colleges-in-stable-mechanisms/the-student-optimal-stable-mechanism.md). If $\nu(s)$ is a school that the student $s$ finds acceptable, then no round of the procedure has $\nu(s)$ reject $s$.

## Depends on

- [The school-choice model and stability](school-choice-model.md)
- [Blocking pairs: waste and justified envy](blocking-pairs.md)
- [The student-optimal stable mechanism](../many-to-one-matching/manipulation-by-colleges-in-stable-mechanisms/the-student-optimal-stable-mechanism.md)

## Proof depends on

- [Rejection under responsive choice](rejection-under-responsive-choice.md)

## Expansion

The lemma is derived here; what remains is a Lean proof on the school-choice model with deferred acceptance in rounds, or a published source to compare it with.

## Sources

The lemma is derived here.
