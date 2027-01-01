# NP ⊆ NQP ⊆ NEXP, with both inclusions strict

Nondeterministic quasi-polynomial time lies strictly between nondeterministic polynomial and nondeterministic exponential time:

$$
\mathrm{NP} \subsetneq \mathrm{NQP} \subsetneq \mathrm{NEXP}.
$$

See [Nondeterministic quasi-polynomial time](nqp-class.md), [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md) and [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md) for the three classes.

## Proof sketch

The inclusions compare time bounds, once NP, defined by polynomial-time verifiers, is identified with $\mathrm{NTIME}[n^{O(1)}]$; the two classes are equal, and the inclusion $\mathrm{NP} \subseteq \mathrm{NQP}$ needs that NP lies in $\mathrm{NTIME}[n^{O(1)}]$. See [Nondeterministic time classes](../../complexity-classes/time-and-space-complexity-classes/ntime.md) for the classes $\mathrm{NTIME}(t)$. For $n \ge 1$ and the binary logarithm, $n^{c} = 2^{c \log n}$ and $2^{C \log^{k} n} \le 2^{C n^{k}}$.

The separations follow from the nondeterministic time hierarchy theorem in its general form for time-constructible bounds. See [Nondeterministic time hierarchy](../../computational-complexity/hierarchy-theorems-and-barriers/nondet-time-hierarchy.md) for the case of the bounds $n$ and $n^{2}$; that case, $\mathrm{NTIME}(n^{2}) \not\subseteq \mathrm{NTIME}(n)$, by itself gives neither of the two separations.

The proof uses [Nondeterministic time classes](../../complexity-classes/time-and-space-complexity-classes/ntime.md) and the general form of the theorem of which the page [Nondeterministic time hierarchy](../../computational-complexity/hierarchy-theorems-and-barriers/nondet-time-hierarchy.md) states one case.

## Sources

- C. Murray, R. Williams, "Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP", STOC (2018); SIAM Journal on Computing 49 (2020): the abstract and Section 1 for $\mathrm{NQP}$; Section 5 takes its hard languages from the nondeterministic time hierarchy of Seiferas, Fischer and Meyer and of Žák.
- J. I. Seiferas, M. J. Fischer and A. R. Meyer, "Separating nondeterministic time complexity classes", *Journal of the ACM* 25 (1978), 146–167.
- S. Žák, "A Turing machine time hierarchy", *Theoretical Computer Science* 26 (1983), 327–333.
