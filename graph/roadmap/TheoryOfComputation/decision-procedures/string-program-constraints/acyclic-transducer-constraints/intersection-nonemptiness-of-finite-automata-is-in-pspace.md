# Intersection nonemptiness of finite automata is in PSPACE

Given nondeterministic finite automata $A_1,\dots,A_m$ over a common finite alphabet, with $m\ge1$ and the alphabet part of the input, the problem to decide whether $L(A_1)\cap\dots\cap L(A_m)\ne\emptyset$ is in [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md). The input is a finite table: the size $k\ge1$ of the alphabet $\{1,\dots,k\}$ in unary, and for each automaton its number $q_i$ of states in unary, the lists of its initial and of its accepting states, and the list of its transitions $(p,a,p')$, with states and letters written in binary. So $m$ and every $q_i$ are at most the length of the input.

If the intersection is not empty and $A_i$ has $q_i$ states, then it contains a word of length less than $q_1q_2\cdots q_m$.

## Depends on

- [The complexity class PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Nondeterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)

## Proof depends on

- [The complexity class NPSPACE](../../../complexity-classes/time-and-space-complexity-classes/npspace.md)
- [Savitch's theorem: NPSPACE = PSPACE](../../../complexity-classes/savitch.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- D. Kozen, "Lower bounds for natural proof systems", 18th Annual Symposium on Foundations of Computer Science (FOCS 1977), pp. 254–266, doi:[10.1109/SFCS.1977.16](https://doi.org/10.1109/SFCS.1977.16) (not read; unverified): background, for the problem.
- The statement in this form and its proof are derived here.
