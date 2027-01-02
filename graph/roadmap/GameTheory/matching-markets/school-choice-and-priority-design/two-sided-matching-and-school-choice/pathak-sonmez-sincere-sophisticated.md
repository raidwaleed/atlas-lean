# Sincere and sophisticated players under Boston

When some students report truthfully and the rest best-respond, the pure-strategy Nash equilibrium outcomes of the Boston mechanism are the stable matchings of a modified economy, and sophisticated students weakly prefer its Pareto-dominant equilibrium to deferred acceptance.

**Setting.** Consider a school choice problem with strict priorities and the [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md) under complete information. Students are partitioned into sincere students, who always report their true preferences, and sophisticated students, who choose rankings strategically. The modified economy keeps all true preferences and capacities and replaces each school's priority as follows: at school $s$, the first priority class consists of all sophisticated students together with the sincere students who rank $s$ first; for $k\geq2$, the $k$-th class consists of the sincere students who rank $s$ in position $k$; sincere students who do not rank $s$ come last; within each class the original priority $\succ_s$ is kept.

**Theorem (Pathak and Sonmez 2008).**

- The set of pure-strategy Nash equilibrium outcomes of the Boston game with sincere and sophisticated students equals the set of stable matchings of the modified economy.
- In particular there is a Pareto-dominant pure-strategy Nash equilibrium outcome, the student-optimal stable matching of the modified economy, and every sophisticated student weakly prefers her assignment there to her assignment under truthful student-proposing deferred acceptance with the original priorities.

## Expansion

- Given the sophisticated students' strategies, show that a sincere student's Boston priority at a school effectively depends first on the round in which she applies there, which yields the modified priorities.
- Adapt the argument for the case with only sophisticated students to show that equilibrium outcomes are stable in the modified economy and that every such stable matching is supported by an equilibrium.
- The first part of the theorem also holds for the matchings $\mu$ that are the outcome with probability one of an equilibrium in mixed strategies of the sophisticated students. No assignment in $\mu$ is unacceptable, since sincere students list only acceptable schools and a sophisticated one would gain by an empty list. Suppose that a student $i$ prefers a school $s$ to $\mu(i)$. If $i$ is sincere, $s$ has rejected her in the round in which she applied there, so all its seats went to students who applied earlier or who applied in the same round with a higher original priority. All of these are above $i$ in the modified priority. If $i$ is sophisticated, let her list $s$ first. She is rejected only if $q_s$ other students of higher original priority apply to $s$ in the first round too; these are in the first class, and they would hold all seats of $s$ in $\mu$. So if $s$ had a free seat in $\mu$ or a student of lower modified priority than $i$, she would get $s$ for certain. Equilibria with a random outcome are not covered.
- Compare the modified and original economies: sophisticated students gain priority relative to sincere ones, so the modified student-optimal stable matching is weakly better for them than deferred acceptance.

## Depends on

- [Boston (immediate acceptance) mechanism](boston-immediate-acceptance.md)
- [Boston equilibria are the stable matchings](ergin-sonmez-boston-nash-stable.md)

## Proof depends on

- [Boston equilibria are the stable matchings](ergin-sonmez-boston-nash-stable.md)

## Sources

- P. A. Pathak and T. Sonmez, Leveling the Playing Field: Sincere and Sophisticated Players in the Boston Mechanism, American Economic Review 98(4) (2008) 1636-1652: [doi:10.1257/aer.98.4.1636](https://doi.org/10.1257/aer.98.4.1636).
