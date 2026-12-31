# The clearing vector of a regular financial network without a shock is unique

Consider $n \ge 1$ financial institutions (nodes). Node $i$ has outside assets $e_i \ge 0$, owes the outside sector $b_i \ge 0$ and owes node $j \neq i$ the amount $\bar p_{ij} \ge 0$. Let $\bar p_i = b_i + \sum_{j \neq i} \bar p_{ij}$ be its total obligation, and let $a_{ij} = \bar p_{ij} / \bar p_i$ if $j \neq i$ and $\bar p_i > 0$, and $a_{ij} = 0$ otherwise. A [clearing vector](eisenberg-noe-clearing-vectors.md) of this network, without a shock, is a vector $p \in \mathbb{R}^n$ with $p \ge 0$ and

$$
p_i = \min\Big( \bar p_i, \ e_i + \sum_{j=1}^n a_{ji} p_j \Big) \qquad \text{for every } i .
$$

Say that node $k$ can be *reached* from node $i$ if $k = i$ or if there are nodes $i = i_0, i_1, \dots, i_r = k$ with $i_{s-1} \neq i_s$ and $\bar p_{i_{s-1} i_s} > 0$ for $s = 1, \dots, r$. Call the network *regular* if from every node $i$ with $\bar p_i > 0$ one can reach a node $k$ with $e_k > 0$ or $b_k > 0$.

A regular network has exactly one clearing vector.

## Expansion

The right-hand side of the clearing condition is a monotone self-map of the box $\prod_i [0, \bar p_i]$, so by the Knaster–Tarski theorem there is a greatest clearing vector $p^+$. Let $p$ be any clearing vector. The equity $e_i + \sum_j a_{ji} p_j - p_i$ of each node is at least as large for $p^+$ as for $p$, while the sum of all equities is the sum of the outside assets minus the payments to the outside sector, which is at most as large for $p^+$ as for $p$. So the equity of each node, and its payment to the outside sector, is the same for the two vectors. Let $D$ be the set of nodes $i$ with $p^+_i > p_i$. No node of $D$ owes anything to the outside sector, every node that can be reached from $D$ is in $D$, and the nodes of $D$ default under $p$. Adding the clearing conditions for $p$ over $D$ shows that the nodes of $D$ have no outside assets. By regularity, $D$ is empty. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Eisenberg and Noe's article for the uniqueness of the clearing vector in regular financial systems, compare the definition of a regular system and the statement with it, and give the place.

## Depends on

- [Eisenberg–Noe clearing vectors](eisenberg-noe-clearing-vectors.md)

## Proof depends on

- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- L. Eisenberg and T. H. Noe, "Systemic risk in financial systems", *Management Science* 47(2), 2001, 236–249, <https://doi.org/10.1287/mnsc.47.2.236.9835> (not read; unverified).
