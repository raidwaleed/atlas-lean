# The parameterized Owicki–Gries rule

Use the Owicki–Gries rules for partial correctness with assertions interpreted as sets of states. The system $\mathcal F$ extends the fixed-size calculus by the following rule for a component scheme $S$. Write $\vdash_{\mathcal F}$ for derivability in this system.

Take $n\ge 1$ arbitrary but fixed. Use one parameterized outline whose instance for component $i$ has entry assertion $P(i,n)$ and exit assertion $Q(i,n)$. Require both premises:

- For every $1\le i\le n$ the outline for $S(i,n)$ is locally derivable: the annotated component is derivable in the component calculus (local correctness).
- For every ordered pair of distinct indices $i,j$ in this range, each atomic action $a$ of $S(j,n)$ preserves every assertion $r$ of the outline for $S(i,n)$, including its exit assertion. With $D$ the entry assertion of $a$, the required triple is $\vdash\{r\cap D\}\ a\ \{r\}$ in the component calculus. For an await, $a$ includes its guard.

The conclusion is

$$
\vdash_{\mathcal F}
\Big\{\bigcap_{i=1}^n P(i,n)\Big\}
\quad\Vert_{i=1}^n S(i,n)\quad
\Big\{\bigcap_{i=1}^n Q(i,n)\Big\}.
$$

For $n=1$ there is no interference test. The first premise asks for a derivation, not just validity of the outline.

For the history variable, use the reduction form of auxiliary elimination: the variable occurs in the program only in assignments to itself and neither boundary assertion depends on it. Reduction deletes those assignments. For any single assignment $A$, including an array update $y[a_0]:=a_1$, it may then replace selected occurrences of $\mathbf{await}\ \mathrm{true}\ \mathbf{then}\ A\ \mathbf{end}$ by $A$. This second operation is distinct from deletion.

## Depends on

- [Instantiation of a parameterized parallel program](parameterized-parallel-programs.md)
- [Proof outlines for parameterized components](parameterized-component-outlines.md)
- [Local correctness of an outline](../owicki-gries-proof-outlines/local-correctness-of-an-outline.md)
- [Interference freedom of proof outlines](../owicki-gries-proof-outlines/interference-freedom-of-proof-outlines.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)
- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Reduction of true-guarded assignments](reduction-of-true-guarded-assignments.md)

## Proof depends on

None.

## Sources

- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.dvi.gz), FMPPTA at IPDPS 2001, author copy, §1, pp. 1–2 (rule and system), §3, p. 5, conditions (b)–(c) and footnote 4 (derivability, interference and use of reduction). [IEEE proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), §2, pp. 221–222, Definition 1 and reduction rule (preservation triples and the two operations of reduction).
- Prensa Nieto, §1, p. 2, credits soundness to T. Nipkow and L. Prensa Nieto, [*Owicki/Gries in Isabelle/HOL*](https://www21.in.tum.de/~nipkow/pubs/fase99.html), FASE 1999, LNCS 1577, pp. 188–203 (not read; unverified).
