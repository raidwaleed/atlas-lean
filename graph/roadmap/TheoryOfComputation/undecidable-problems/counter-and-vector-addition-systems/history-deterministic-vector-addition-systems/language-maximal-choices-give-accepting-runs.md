# Language-maximal choices of a resolver build accepting runs

Let $\mathcal{A}$ be an $\varepsilon$-free [vector addition system with states](history-deterministic-vector-addition-systems.md), in the coverability or the reachability semantics. For a configuration $c$ let $L(c)$ be the set of words read by accepting runs from $c$, and for a letter $a$ let $\mathrm{Post}_a(c)$ be the finite set of configurations reached from $c$ by one transition reading $a$. Let $r$ be a resolver of $\mathcal{A}$, a function of the finite run built so far and the next letter, as on the definition page; it may return no transition, which it does exactly when no transition reading the letter can be taken. The choices of $r$ are *language-maximal* if, whenever $r$ extends a run that it builds from $(q_0,\mathbf 0)$ and that ends in $c$ by a transition reading $a$ that leads to $c'$, every word of $L(d)$ for some $d\in\mathrm{Post}_a(c)$ lies in $L(c')$.

If the choices of $r$ are language-maximal, then $r$ builds an accepting run from $(q_0,\mathbf 0)$ on every word of $L(\mathcal A)$; so $\mathcal A$ is history-deterministic.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)

## Proof depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md): a resolver builds at most one run on a word, one transition per letter, and builds none exactly when it returns no transition at some prefix.
- As $\mathcal A$ is $\varepsilon$-free, the empty word lies in $L(c)$ exactly when $c$ is accepting, and a word $av$ lies in $L(c)$ exactly when $v\in L(d)$ for some $d\in\mathrm{Post}_a(c)$ (plain text).
- Extending the prefix: on a run that $r$ builds, $r$ returns a transition whenever one reading the next letter can be taken, and the run on $ua$ is the run on $u$ followed by the returned transition (`Cslib.Automata.VASS.Resolver.next_ne_none`, `Cslib.Automata.VASS.Resolver.run_append_singleton`, main's own Lean names, with `Cslib.Automata.VASS.Resolver.run_nil` for the empty word).
- The suffix invariant: a run reading $av$ from $c$ splits into a first transition to some $d\in\mathrm{Post}_a(c)$ and a run reading $v$ from $d$, and a run reading the empty word is empty, so it ends where it starts (`Cslib.LTS.MTr.append_iff`, `Cslib.LTS.MTr.nil_iff`, from CSLib).
- Induction on the length of the prefix read (plain text).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
