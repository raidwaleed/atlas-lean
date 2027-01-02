# Group strategy-proof direct mechanism

In [matching with slot-specific priorities](../slot-specific-priorities/matching-with-slot-specific-priorities.md), a direct mechanism maps each profile of agents' preferences, the slots' priorities and precedence orders held fixed, to an outcome.

A direct mechanism $\varphi$ is *group strategy-proof* if no set $I'$ of agents and reports $\bar P_{I'} \ne P_{I'}$ make every member of $I'$ strictly better off.

An agent $i$ compares two outcomes by its own contract in them: the contract of $i$ in the outcome, if there is one, and the null contract $\emptyset_i$ otherwise. An outcome has at most one contract per agent.

In full: there are no profile $P$ of true preferences, nonempty set $I'$ of agents and joint report $\bar P_{I'}=(\bar P_i)_{i\in I'}$, different from $P_{I'}=(P_i)_{i\in I'}$ for at least one member, such that every $i\in I'$ strictly prefers, under its true order $P_i$, its contract in $\varphi(\bar P_{I'},P_{-I'})$ to its contract in $\varphi(P)$. In the profile $(\bar P_{I'},P_{-I'})$ every member $i$ of $I'$ reports $\bar P_i$, and every agent $j$ outside $I'$ reports $P_j$. All members have to gain strictly.

The formal definition does not ask that the set $X$ of contracts is finite, and it allows any finite sets of contracts as the values of $\varphi$. If such a set has several contracts of $i$, agent $i$ compares it by one of them, which depends only on the set and on $i$. The formal definition takes finite sets $I'$. This excludes nothing: the two values of $\varphi$ that are compared are finite sets of contracts, so an infinite set of agents has a member without a contract in either of them, and this member is not strictly better off.

## Remarks

Derived here: the condition that excludes joint reports from which no member loses and at least one gains is in general a different one.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Sections 3.2 and 3.4 (Definition 6). <https://doi.org/10.3982/TE1839>
