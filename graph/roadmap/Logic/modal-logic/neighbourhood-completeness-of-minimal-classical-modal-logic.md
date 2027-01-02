# Soundness and completeness of the minimal classical modal logic for neighbourhood models

Fix a set of atoms, and consider the [modal formulas](kripke-semantics/formula.md) over it, built from the atoms and $\bot$ with $\to$ and $\Box$; $\varphi \leftrightarrow \psi$ is the [biconditional](kripke-semantics/iff.md).

The *minimal classical modal logic* $\mathbf{E}$ is the least set of formulas that

- contains every propositional tautology, that is, every formula that is true under all assignments of truth values to the atoms and to the formulas $\Box \varphi$, with $\bot$ false and $\to$ read as the material conditional;
- is closed under modus ponens;
- contains $\Box \varphi \leftrightarrow \Box \psi$ whenever it contains $\varphi \leftrightarrow \psi$.

A *neighbourhood model* $M = (W, N, V)$ consists of a nonempty set $W$ of worlds, a map $N$ that assigns to each world $w$ an arbitrary set $N(w)$ of subsets of $W$, and a set $V(p) \subseteq W$ for each atom $p$. The set $[\![\varphi]\!]_M \subseteq W$ of the worlds at which $\varphi$ is true is defined by recursion:

$$[\![p]\!]_M = V(p), \qquad [\![\bot]\!]_M = \varnothing, \qquad [\![\varphi \to \psi]\!]_M = (W \setminus [\![\varphi]\!]_M) \cup [\![\psi]\!]_M,$$

$$[\![\Box \varphi]\!]_M = \{w \in W : [\![\varphi]\!]_M \in N(w)\}.$$

Then, for every formula $\varphi$,

$$\varphi \in \mathbf{E} \quad\Longleftrightarrow\quad [\![\varphi]\!]_M = W \text{ for every neighbourhood model } M = (W, N, V).$$

## Expansion

Soundness is an induction on membership in $\mathbf{E}$: if $\varphi \leftrightarrow \psi$ is true at every world of $M$, then $\varphi$ and $\psi$ have the same truth set, so $\Box \varphi$ and $\Box \psi$ have the same truth set as well. For completeness, take as worlds the maximal $\mathbf{E}$-consistent sets of formulas, for propositional consequence from the formulas of $\mathbf{E}$, write $|\varphi|$ for the set of those that contain $\varphi$, and let $N(w) = \{|\varphi| : \Box \varphi \in w\}$ and $V(p) = |p|$. There is at least one such set, because $\bot \notin \mathbf{E}$ by soundness. If $|\varphi| = |\psi|$, then $\varphi \leftrightarrow \psi$ is in $\mathbf{E}$, hence so is $\Box \varphi \leftrightarrow \Box \psi$; this gives $[\![\varphi]\!] = |\varphi|$ for every $\varphi$ by induction. A formula outside $\mathbf{E}$ is missing from some maximal $\mathbf{E}$-consistent set, so it is false at a world of this model. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Chellas's book for the completeness of the smallest classical modal logic E with respect to minimal models, check that these are the neighbourhood models defined above, compare the statement with it and give the place.

## Depends on

- [Modal formulas](kripke-semantics/formula.md)
- [Biconditional](kripke-semantics/iff.md)

## Proof depends on

None.

## Sources

- B. F. Chellas, *Modal Logic: An Introduction*, Cambridge University Press, 1980 (not read; unverified).
- E. Pacuit, *Neighborhood Semantics for Modal Logic*, Springer, 2017 (not read; unverified).
