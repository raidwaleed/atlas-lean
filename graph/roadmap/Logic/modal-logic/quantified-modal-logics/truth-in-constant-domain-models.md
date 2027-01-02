# Truth of one-variable modal formulas in constant-domain models

A constant-domain model $\mathfrak{M} = (W, R, D, I)$ has a nonempty set $W$ of worlds, a relation $R \subseteq W \times W$, a nonempty domain $D$ and, for every world $w$ and every predicate symbol $p$, an interpretation $p^{I(w)} \subseteq D$. For $w\in W$, $d\in D$ and a [formula of the one-variable fragment](formulas-of-the-one-variable-modal-fragment.md) $\varphi$, truth $\mathfrak{M}, w, d \models \varphi$ is defined by recursion on the formula:

- $\mathfrak{M}, w, d \models p(x)$ iff $d \in p^{I(w)}$;
- $\mathfrak{M}, w, d \models \top$ always;
- $\mathfrak{M}, w, d \models \neg\varphi$ iff $\mathfrak{M}, w, d \models \varphi$ does not hold;
- $\mathfrak{M}, w, d \models \varphi\wedge\psi$ iff $\mathfrak{M}, w, d \models \varphi$ and $\mathfrak{M}, w, d \models \psi$;
- $\mathfrak{M}, w, d \models \exists x\,\varphi$ iff $\mathfrak{M}, w, d' \models \varphi$ for some $d' \in D$;
- $\mathfrak{M}, w, d \models \Diamond\varphi$ iff $\mathfrak{M}, w', d \models \varphi$ for some $w'\in W$ with $(w, w') \in R$.

See [Kripke model](../kripke-semantics/kripke-model.md), [One-variable first-order modal logic Q¹K](one-variable-first-order-modal-logics-q1k-and.md) and [One-variable first-order modal logic Q¹S5](one-variable-first-order-modal-logic-q1s5.md).

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, "Deciding the existence of interpolants and definitions in first-order modal logic", *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; arXiv:2303.04598v4, <https://arxiv.org/abs/2303.04598v4>: Section 2 (constant-domain models).
