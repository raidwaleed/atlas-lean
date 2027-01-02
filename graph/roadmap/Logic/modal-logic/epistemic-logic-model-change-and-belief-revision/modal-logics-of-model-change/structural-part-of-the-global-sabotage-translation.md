# The structural part of the global sabotage translation

Let $\varphi$ be a formula of the [monomodal memory logic](monomodal-memory-logic.md), let $s$ be a propositional letter that does not occur in $\varphi$, and let $\mathrm{Struct}(\varphi)$ and $\Box_s^i$ be as in the [translation of memory logic into global sabotage logic](global-sabotage-translation.md). Let $\mathcal M=(W,R,V)$ be a Kripke model and $w\in W$. Call a sequence $w=v_0,v_1,\dots,v_i$ an *$s$-free path of length $i$* from $w$ if $(v_{l-1},v_l)\in R$ and $v_l\notin V(s)$ for $1\le l\le i$. There is no condition on $s$ at the initial world $v_0=w$. So the only $s$-free path of length $0$ from $w$ is $w$ itself, also if $w\in V(s)$.

1. For every formula $\chi$ of [global sabotage logic](relation-changing-modal-logics.md) $\mathcal{ML}(\langle gsb\rangle)$ and every $i\ge0$, $\mathcal M,w\models\Box_s^i\chi$ if and only if $\mathcal M,v_i\models\chi$ for the last world $v_i$ of every $s$-free path of length $i$ from $w$.
2. $\mathcal M,w\models\mathrm{Struct}(\varphi)$ if and only if $w\notin V(s)$ and every world $v$ that is the last world of an $s$-free path of length at most $\mathrm{md}(\varphi)$ from $w$ has exactly one $u\in W$ with $(v,u)\in R$ and $u\in V(s)$.

## Depends on

- [Translation of memory logic into global sabotage logic](global-sabotage-translation.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Kripke model](../../kripke-semantics/kripke-model.md)

## Proof depends on

- [Global sabotage expresses that a world has exactly one successor with a given letter](unique-successor-by-global-sabotage.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
