# Strategyproof assignment by hierarchical exchange

A rule for allocating indivisible objects without money is group strategy-proof, Pareto efficient and reallocation-proof exactly when it is a hierarchical exchange rule.

**Setting.** Finite nonempty sets of agents and objects; each agent has a strict preference over the objects, prefers every object to receiving nothing and gets at most one object. A hierarchical exchange rule fixes an inheritance tree for every object $a$. This is a rooted tree with an agent at every node and an object other than $a$ on every edge; no agent and no object occurs twice on a path from the root, and as long as a path leaves out an agent, its last node has exactly one edge for every object other than $a$ that is not on the path yet. The agent at the root owns $a$ at the start. Owners trade by top trading cycles, and when an owner leaves with an object $b$, ownership of each of her other objects $a$ passes on along the edge $b$ in the tree of $a$. If the agent there has left already, go on along the edge of the object that agent has received, until an agent is reached who is still present. So the next owner is the first agent still present on the path that starts at the root and leaves each agent along the edge of the object she has received. The procedure stops when no agent or no object is left. A rule is reallocation-proof if no two agents can jointly misreport and swap their assigned objects to make both weakly better off and at least one strictly better off than under truth, with each agent's assignment unchanged from truth if only that agent submits the proposed misreport. Pareto efficiency and group strategy-proofness are meant as on the linked pages, but for allocations in which an agent may also get nothing.

**Theorem (Papai 2000).** A rule is group strategy-proof, Pareto efficient and reallocation-proof if and only if it is a hierarchical exchange rule.

**Remark.** The inheritance must not depend on other departures. Let $A$ own $x$ and $y$, let $B$ own $z$, and let $y$ pass from $A$ to $C$ if $B$ has left by then, and to $D$ otherwise. Let $A$ rank $x$ first, $B$ rank $z$ first, and $C$ and $D$ rank $y$ first. Then $C$ gets $y$. If $B$ puts $x$ above $z$ instead, $A$ leaves alone, $D$ gets $y$ and $B$ still gets $z$, so $B$ and $D$ can manipulate this rule together.

**Agents who may prefer nothing.** Suppose that an agent may also rank receiving nothing above some of the objects. Then serial dictatorship is still group strategy-proof, Pareto efficient and reallocation-proof. Here the agents choose one after the other, in a fixed order, what they like best among the remaining objects and receiving nothing. In terms of ownership, every object passes along the same line of agents, also when an agent leaves with nothing. This is an example and no characterization for such preferences.

## Expansion

- Show each hierarchical exchange rule is group strategy-proof, efficient and reallocation-proof by the top-trading-cycles argument applied round by round.
- For serial dictatorship with the option of receiving nothing, let some agents misreport together, and let $i$ be the first agent in the order whose outcome changes. The same objects are left for her as before, so she has misreported, and she now has something worse than her best choice. So if nobody in the group loses, nothing changes. In the same way every other allocation is worse for the first agent whose outcome differs, which gives efficiency. For reallocation-proofness let $i$ choose before $j$. If they swap, $i$ gets something that was available to her when she chose, so she loses unless this is her assignment under truth. By the last condition in the definition, and since $j$ chooses later, she had the same assignment before the swap. So both agents had it, which is possible only if it is nothing, and then $j$ has not gained.
- Conversely, recover the initial ownership from which agent receives each object when all agents rank it first.
- Recover the inheritance structure inductively and show the rule must coincide with the associated hierarchical exchange rule.

## Depends on

- [House allocation and trading-cycles mechanisms](../trading-cycles/house-allocation-and-trading-cycles-mechanisms.md)
- [Pareto-efficient house allocation mechanism](../trading-cycles/pareto-efficient-house-allocation-mechanism.md)
- [Group strategy-proof house allocation mechanism](../trading-cycles/group-strategy-proof-house-allocation-mechanism.md)

## Proof depends on

None.

## Sources

- [Papai, Strategyproof Assignment by Hierarchical Exchange, Econometrica 68 (2000), 1403-1433](https://doi.org/10.1111/1468-0262.00166)
- [Mandal and Roy, Strategyproof Allocation of Indivisible Goods when Preferences are Single-peaked, MPRA Paper 105320 (2020)](https://mpra.ub.uni-muenchen.de/105320/), Section 6.2, Definition 6.1: inheritance trees
