# Ground rewriting that reduces exactly the move-trains to the empty train

Use the alphabet $A$ with blank $\square$, the pair constants $c_{ab}$ for $(a,b)\in A^2$, the list symbols $c_w,f_w,c_t,f_t$, the word terms $[\cdot]_w$ and the signature $\Sigma_{\mathrm{mv}}$ of the [move-train encoding](../../../../Logic/type-theoretic-foundations/higher-order-unification/machine-move-train-encoding.md). Let $\mathcal M\subseteq A^*\times A^*$ be a set of move pairs as there, with $\bigl||u|-|v|\bigr|\le1$ for $(u,v)\in\mathcal M$. Write $C=\{c_{ab}:(a,b)\in A^2\}$, and let $E\subseteq C^*$ be the set of encoded strings of the pairs in $\mathcal M$: the shorter string is padded with one blank and aligned letters $a,b$ are replaced by $c_{ab}$. Suppose that $E$ is a [regular language](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md) over the finite alphabet $C$.

A ground rewrite rule is a rule $\ell\to r$ of a [term rewriting system](../../../../Logic/first-order-logic/automated-deduction/term-rewriting-systems.md) whose two sides are ground terms; for such rules a step of the rewrite relation $\to_R$ replaces one occurrence of some $\ell$ by the corresponding $r$, and $\to_R^*$ is its reflexive–transitive closure. The depth of a term is its height as on the page on [flat term rewriting systems](../../../../Logic/first-order-logic/term-rewriting/decision-problems-for-restricted-rewrite-systems/flat-term-rewriting-system.md): constants have depth $0$, and a compound term is one level deeper than its deepest argument.

**Theorem.** There are a finite set $Q$ of fresh constants, disjoint from $A$ and from $\Sigma_{\mathrm{mv}}$, and a finite set $R$ of ground rewrite rules over $\Sigma_{\mathrm{mv}}\cup Q$, each of whose two sides has depth at most $1$, such that for every ground term $t$ over $\Sigma_{\mathrm{mv}}$

$$
t\to_R^*c_t\quad\Longleftrightarrow\quad t\text{ is an }\mathcal M\text{-move-train}.
$$

In particular the empty train $c_t$ itself reduces to $c_t$ in zero steps. Whether $E$ is regular for the moves of a given machine is a separate question.

## Depends on

- [Term rewriting systems](../../../../Logic/first-order-logic/automated-deduction/term-rewriting-systems.md)
- [Flat term rewriting system](../../../../Logic/first-order-logic/term-rewriting/decision-problems-for-restricted-rewrite-systems/flat-term-rewriting-system.md)
- [Term encoding of a sequence of machine moves](../../../../Logic/type-theoretic-foundations/higher-order-unification/machine-move-train-encoding.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [The determinized reversal accepts the reversed language](../../../automata-and-formal-languages/automaton-minimization-and-algebraic-theory/brzozowski-s-algorithm/rev-det-accepts.md), since a word term is read from its last letter upward

## Expansion

A good expansion compares the statement with the Train Lemma and Lemma 12 of the source below, with exact locators, and may split off the general fact that a deterministic word automaton becomes a ground rewrite system on word terms.

## Sources

The statement and its proof are derived here. The proof is in the commit message.

- J. Levy and M. Veanes, "On the undecidability of second-order unification", *Information and Computation* 159(1–2):125–150, 2000, doi:[10.1006/inco.2000.2877](https://doi.org/10.1006/inco.2000.2877), Sections 6.2–6.3, Lemma 12, for the corresponding step in the undecidability proof (not read; unverified).
