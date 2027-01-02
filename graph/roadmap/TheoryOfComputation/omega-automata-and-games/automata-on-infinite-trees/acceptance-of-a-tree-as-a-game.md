# Acceptance of a tree as a game

Let $\mathcal{A}$ be a [Muller tree automaton](infinite-tree-automata-model/muller-tree-automata/muller-tree-automaton.md), a [top-down tree automaton](tree-automata-on-infinite-trees.md) with finite state set $Q$, finite alphabet and initial state $q_0$ whose acceptance condition is a family $\mathcal{F}$ of sets of states: a run is successful if, on every branch, the set of states that occur infinitely often belongs to $\mathcal{F}$. Let $t$ be an [infinite binary tree](infinite-tree-automata-model/tree.md) over its alphabet. The game $\Gamma_{\mathcal{A}, t}$ is played by
*Automaton* and *Pathfinder*: from a position $(w, t(w), q)$, Automaton chooses a transition $(q, t(w), q', q'')$ of $\mathcal{A}$, and
Pathfinder chooses a direction, moving to $(w0, t(w0), q')$ or $(w1, t(w1), q'')$; the initial position is $(\varepsilon, t(\varepsilon), q_0)$.
Automaton wins an infinite play if the sequence of states it builds satisfies the acceptance condition of $\mathcal{A}$, that is, if the set of states that occur infinitely often in it belongs to $\mathcal{F}$, and loses a finite
play that reaches a position where $\mathcal{A}$ has no transition.

**Theorem.** $\mathcal{A}$ [accepts](infinite-tree-automata-model/muller-tree-automata/language.md) $t$ if and only if Automaton has a winning strategy in $\Gamma_{\mathcal{A}, t}$ from the initial position.

## Proof sketch

A successful run fixes the transitions along every path: at the position $(w, t(w), q)$ with $q$ the state of the run at $w$, Automaton chooses the transition that the run uses at $w$. A play in which Automaton does so follows a path of the tree and builds the states of the run on it, so Automaton wins, since the set of [states that occur infinitely often on the path](infinite-tree-automata-model/inf-on-path.md) belongs to $\mathcal{F}$.

Conversely, let Automaton have a winning strategy, and fix it. Each finite sequence of choices of Pathfinder then determines one play up to its node. The strategy never comes to a position without a transition, so for each node $w$ this play reaches a position at $w$, and its state there is the label of $w$. This labelling is a run, each path is the path of a play that Automaton wins, and so the run is successful.

## Remarks

The source's claims beyond the statement above. The theorem also holds for [Büchi](infinite-tree-automata-model/buchi-tree-automata/language.md), [Rabin](infinite-tree-automata-model/rabin-tree-automata/language.md), [Streett](infinite-tree-automata-model/streett-tree-automata/language.md) and [parity (Rabin chain)](infinite-tree-automata-model/parity-tree-automata/language.md) tree automata, with their own acceptance condition: keep the initial state and the transitions, and let $\mathcal{F}$ be the family of the sets of states that pass the test of the model when they are the states that occur infinitely often on a branch. $\mathcal{A}$ may first be completed by a rejecting sink state, after which every play is infinite. The correspondence uses the same top-down run rule in each model and tests each branch
using that model's own acceptance condition; it does not require the parity condition in particular.

## Sources

- W. Thomas, "Languages, automata, and logic", Bericht 9607, Institut für Informatik und Praktische Mathematik, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997; numbering of the preprint): Section 6.2, the definition of the game $\Gamma_{\mathcal{A}, t}$, and Remark 6.7.
