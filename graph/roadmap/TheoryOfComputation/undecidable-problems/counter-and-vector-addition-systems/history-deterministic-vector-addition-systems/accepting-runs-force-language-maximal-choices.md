# A resolver that builds accepting runs on all accepted words makes language-maximal choices

Let $\mathcal{A}$ be an $\varepsilon$-free [vector addition system with states](history-deterministic-vector-addition-systems.md), in the coverability or the reachability semantics. For a configuration $c$ let $L(c)$ be the set of words read by accepting runs from $c$, and for a letter $a$ let $\mathrm{Post}_a(c)$ be the finite set of configurations reached from $c$ by one transition reading $a$. Let $r$ be a resolver of $\mathcal{A}$, a function of the finite run built so far and the next letter, as on the definition page; it may return no transition, which it does exactly when no transition reading the letter can be taken. The choices of $r$ are *language-maximal* if, whenever $r$ extends a run that it builds from $(q_0,\mathbf 0)$ and that ends in $c$ by a transition reading $a$ that leads to $c'$, every word of $L(d)$ for some $d\in\mathrm{Post}_a(c)$ lies in $L(c')$.

If $r$ builds an accepting run from $(q_0,\mathbf 0)$ on every word of $L(\mathcal A)$, then the choices of $r$ are language-maximal.

## Depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md)

## Proof depends on

- [History-deterministic vector addition systems](history-deterministic-vector-addition-systems.md): a resolver is a function of the run built so far and the next letter, so on a word it builds at most one run, letter by letter; its run on a word extends its run on every prefix of the word, and acceptance is a property of the whole run. The run of $r$ on $uav'$ agrees with its run on $u$ and then takes the transition $r$ returns for that run and $a$, as the run is a left fold over the word (`List.foldlM_append`, through `Cslib.Automata.VASS.Resolver.run_append_singleton`, main's own Lean name).
- As $\mathcal A$ is $\varepsilon$-free, a run from $(q_0,\mathbf 0)$ reading $u$ to $c$, a transition from $c$ reading $a$ to $d$ and an accepting run from $d$ reading $v$ concatenate to an accepting run on $uav$, and conversely the run of $r$ on $uav'$ splits into its run on $ua$, ending in $c'$, and an accepting run from $c'$ reading $v'$ (`Cslib.LTS.MTr.append_iff`, from CSLib).

## Expansion

- Formalize the statement.

## Sources

- The result is derived here.
