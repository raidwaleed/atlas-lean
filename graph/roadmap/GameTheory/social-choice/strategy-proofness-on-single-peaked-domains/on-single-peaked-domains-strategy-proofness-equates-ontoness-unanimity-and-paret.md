# Ontoness, unanimity and Pareto optimality on single-peaked domains

Let $a, b$ be real numbers and $V$ a finite set of voters, which may be empty. A *profile* $P = (P_i)_{i \in V}$ consists of one [single-peaked preference](ordinal-single-peaked-preferences-on-an-interval.md) $P_i$ on $[a, b]$ for each voter $i$, with peak $p_i$. A *rule* $f$ assigns to every profile $P$ a point $f(P) \in [a, b]$. The rule $f$ is

- *strategy-proof* when there are no voter $i$ and no profiles $P$ and $Q$, equal at all voters other than $i$, for which voter $i$ strictly prefers $f(Q)$ to $f(P)$ under $P_i$;
- *onto* when every point of $[a, b]$ is the outcome at some profile;
- *unanimous* when $f(P) = p$ for every $p \in [a, b]$ and every profile $P$ in which every voter has the peak $p$;
- *Pareto optimal* when there is no profile $P$ with a point of $[a, b]$ that every voter weakly prefers to $f(P)$ and some voter strictly prefers to $f(P)$;
- *weakly Pareto optimal* when there is no profile $P$ with a point of $[a, b]$ that every voter strictly prefers to $f(P)$.

Then the following hold.

1. If $f$ is strategy-proof, then $f$ is onto if and only if it is unanimous. If moreover $V$ is nonempty, then $f$ is unanimous if and only if it is Pareto optimal.
2. If $V$ is nonempty, then, whether or not $f$ is strategy-proof, $f$ is weakly Pareto optimal if and only if it is Pareto optimal, and $f$ is Pareto optimal if and only if, at every profile $P$,

    $$\min_{i \in V} p_i \le f(P) \le \max_{i \in V} p_i.$$

## Proof sketch

*Part 2.* If the outcome lies below the smallest peak, every voter strictly prefers the smallest peak to it, and if it lies above the largest peak, every voter strictly prefers the largest peak. So a weakly Pareto optimal rule chooses between the extreme peaks. If the outcome lies between them, a voter with the largest peak strictly prefers it to every lower point, and a voter with the smallest peak strictly prefers it to every higher point, so $f$ is Pareto optimal. With at least one voter, Pareto optimality implies weak Pareto optimality.

*Onto and unanimous.* Let $f$ be strategy-proof and onto, and let $P$ be a profile in which every peak is $p$. Take a profile $Q$ with $f(Q) = p$ and change the reports from $Q$ to $P$ one voter at a time. The outcome stays $p$: otherwise the voter whose report was changed last, with the true preference $P_i$ of peak $p$, would strictly prefer the earlier report. Conversely, a unanimous rule chooses $p$ when every voter has the peak $p$, so it is onto.

*Unanimous and Pareto optimal.* Let $V$ be nonempty, let $f$ be strategy-proof and unanimous, and let $q$ be the smallest peak of a profile $P$. Start from the profile in which every voter reports one fixed single-peaked preference with peak $q$ that ranks every point of $[a, q]$ strictly above every point of $(q, b]$; its outcome is $q$. Change the reports to those of $P$ one voter at a time. The outcome stays at least $q$: suppose that the change by voter $i$ moves it from $y \ge q$ to $z \lt q$. If $y \le p_i$, then voter $i$ strictly prefers $y$ to $z$ under $P_i$ and would not make the change. If $y > p_i$, then $y > q$, and under the earlier preference voter $i$ strictly prefers $z$ to $y$ and would report $P_i$ instead. Both contradict strategy-proofness, so $f(P) \ge q$. The upper bound is symmetric, and part 2 gives Pareto optimality. Conversely, if every voter has the peak $p$, a Pareto optimal rule chooses $p$ by part 2.

## Sources

- James Schummer and Rakesh V. Vohra, "Mechanism Design without Money", Algorithmic Game Theory, Cambridge University Press, 2007.
