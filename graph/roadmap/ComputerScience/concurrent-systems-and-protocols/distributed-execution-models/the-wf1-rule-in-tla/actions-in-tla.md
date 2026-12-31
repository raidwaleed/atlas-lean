# Actions in TLA

In the temporal logic of actions (TLA), a state assigns a value from a fixed set of data values to each name in an infinite set of flexible variables. Write $\mathrm{St}$ for all such assignments. Truth values are separate from the data values assigned to variables.

Here an action $A$ is a first-order formula whose free names are flexible variables, primed flexible variables and rigid variables. Its constants, functions and relations have a fixed interpretation on the data values. It describes a relation on pairs of states $(s,t)$. In $A(s,t)$, an unprimed flexible variable takes its value from $s$ and a primed one from $t$. Rigid variables act as parameters: one assignment gives them values, the same for both states. Quantifiers in actions bind only rigid variables.

## Remarks

Here a state predicate $P$ is a formula without primed variables. As an action it tests $P(s)$, while $P'$ tests $P(t)$. Here a state function $v$ is a term without primed variables. On the pair $(s,t)$, the expressions $v$ and $v'$ denote $v(s)$ and $v(t)$ respectively. This is not part of the formal statement.

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §§2.1–2.4 and 2.6–2.7, equations (1)–(3), and §5.6, Figure 4.
