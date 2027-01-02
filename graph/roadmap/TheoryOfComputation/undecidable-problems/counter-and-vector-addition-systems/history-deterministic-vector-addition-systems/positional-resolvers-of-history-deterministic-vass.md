# History-deterministic VASS have positional resolvers

Let $\mathcal{A}$ be an $\varepsilon$-free [vector addition system with states](history-deterministic-vector-addition-systems.md), in the coverability or the reachability semantics. If $\mathcal A$ is history-deterministic, then it has a resolver $r'$ that builds an accepting run from $(q_0,\mathbf 0)$ on every word of $L(\mathcal A)$ and whose value on a finite run and a next letter depends only on the last configuration of the run and the letter.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)

## Proof depends on

- [A resolver that builds accepting runs on all accepted words makes language-maximal choices](accepting-runs-force-language-maximal-choices.md): for a resolver $r$ witnessing history-determinism.
- [Language-maximal choices of a resolver build accepting runs](language-maximal-choices-give-accepting-runs.md): for $r'$.
- Choice of one run $h_c$ of $r$ from $(q_0,\mathbf 0)$ ending in $c$, for every configuration $c$ that $r$ reaches: the runs of $r$ from $(q_0,\mathbf 0)$ are determined by their words, so $h_c$ can be the run of $r$ on the first word, in a fixed enumeration of the finite words over the alphabet, on which $r$ builds a run ending in $c$; no further choice is needed (plain text).
- At a configuration $c$ that $r$ does not reach, $r'$ returns, for the letter $a$, the value of $r$ on the empty run from $c$ and $a$; this fallback depends only on $c$ and $a$, and it is a transition reading $a$ exactly when one can be taken from $c$, as $r$ is a resolver (plain text).
- Induction on the length of the runs of $r'$: every configuration reached by $r'$ from $(q_0,\mathbf 0)$ is reached by $r$ (plain text).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
