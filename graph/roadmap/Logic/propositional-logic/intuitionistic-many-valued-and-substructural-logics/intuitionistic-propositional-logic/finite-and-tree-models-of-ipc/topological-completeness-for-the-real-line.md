# Topological completeness of intuitionistic propositional logic for the real line

Consider formulas built from propositional variables and $\bot$ with $\wedge$, $\vee$ and $\to$. Let $v$ assign an open subset $v(p)$ of the real line $\mathbb{R}$, with its usual topology, to every propositional variable $p$. Extend $v$ to all formulas by $v(\bot) = \emptyset$ and

$$v(\varphi \wedge \psi) = v(\varphi) \cap v(\psi), \qquad v(\varphi \vee \psi) = v(\varphi) \cup v(\psi), \qquad v(\varphi \to \psi) = \operatorname{int}\bigl((\mathbb{R} \setminus v(\varphi)) \cup v(\psi)\bigr),$$

where $\operatorname{int}$ denotes the interior in $\mathbb{R}$.

A formula $\varphi$ is derivable from the empty context in [natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md) if and only if $v(\varphi) = \mathbb{R}$ for every such assignment $v$.

## Expansion

The open subsets of $\mathbb{R}$ form a Heyting algebra with the operations displayed above, so a derivable formula has the value $\mathbb{R}$. If $\varphi$ is not derivable, then there is a finite Kripke model with a least state that does not force $\varphi$. Let $P$ be its ordered set of states, with the upward closed sets as open sets. There is a continuous and open map $f$ of $\mathbb{R}$ onto $P$. One constructs it by induction on the number of states. If there is one state, $f$ is constant. Otherwise $f$ sends the Cantor set to the least state $r$, and it maps every component of the complement of the Cantor set, by the induction hypothesis, onto the set of the states above some state $s \ne r$, with $s$ included; the choice of $s$ for each component is made so that every $s \ne r$ is chosen for some component inside every neighbourhood of every point of the Cantor set. Such a choice exists: assign the states $s \ne r$ in turn to the stages of the construction of the Cantor set, so that the components that are removed at one stage have the same state; the two unbounded components may have any of these states. Let $v(p)$ be the set of the points $x$ such that $f(x)$ forces $p$. Since $f$ is continuous and open, the inverse image of the interior of a set is the interior of its inverse image, so the same description holds for all formulas in place of $p$. Hence $v(\varphi)$ does not contain the points that $f$ sends to $r$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Tarski's article for the completeness theorem for the open sets of a topological space, compare the statement with it, in particular the conditions on the space, and give the place.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)
- [Heyting algebra semantics of intuitionistic propositional logic](../heyting-algebra-semantics-of-ipc.md)
- [Heyting implication of open sets](../opens-coe-himp.md)

## Proof depends on

- [Soundness and completeness of IPC for Heyting algebras](../soundness-and-completeness-of-ipc-for-heyting-algebras.md)
- [Finite model property of intuitionistic propositional logic](ipc-has-the-finite-model-property.md)
- [Forcing is unchanged in generated submodels](generated-submodels-preserve-forcing.md)
- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)

## Sources

- A. Tarski, "Der Aussagenkalkül und die Topologie", *Fundamenta Mathematicae* 31 (1938), 103–134 (not read; unverified).
- J. C. C. McKinsey and A. Tarski, "The algebra of topology", *Annals of Mathematics* 45 (1944), 141–191 (not read; unverified).
