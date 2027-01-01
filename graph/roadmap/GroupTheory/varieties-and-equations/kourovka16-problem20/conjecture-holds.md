# Kourovka 16 Problem 20 (claim)

A *quasi-identity* is an implication $u_1 = v_1 \wedge \dots \wedge u_m = v_m \Rightarrow u = v$ between group words in countably many variables; a group satisfies it when every assignment of group elements to the variables that satisfies all the premises also satisfies the conclusion. A *quasivariety* is the class of groups satisfying a given set of quasi-identities. For a quasivariety $\mathcal N$, a group $A$ and a subgroup $H \le A$, the *dominion* $\mathrm{dom}^{\mathcal N}_A(H)$ is the set of elements $a \in A$ such that $f(a) = g(a)$ for every group $B \in \mathcal N$ and all homomorphisms $f, g : A \to B$ that agree on $H$.

The target states that there are a quasivariety $\mathcal M$, a group $A \in \mathcal M$ and a subgroup $H \le A$ such that the family of dominions $\mathrm{dom}^{\mathcal N}_A(H)$, over all quasivarieties $\mathcal N \subseteq \mathcal M$, ordered by inclusion, is a lattice that is modular but not distributive. It is an existence statement; no proof of it has been checked here, and the answer below is a reported one.

Claimed to hold (unrefereed): Yes, it can (confirmed by A. I. Budkin), new in v50; target existential. Kourovka
Notebook v50 (2 Nov 2026), Problem 16.20 marked solved: see note; entry status dated 2026-10-20
cites the v48 (6 Oct) revision. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: The Kourovka Notebook, 21st edition,
arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka16Problem20`.
