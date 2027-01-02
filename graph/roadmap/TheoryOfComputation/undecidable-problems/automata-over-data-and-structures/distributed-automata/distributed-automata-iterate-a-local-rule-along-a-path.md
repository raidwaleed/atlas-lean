# Distributed automata iterate a local rule along a directed path

Let $\Delta$ be a finite set, $\bot\notin\Delta$, let $u:(\Delta\cup\{\bot\})\times\Delta\times\Delta\to\Delta$, and let $z$ be a nonempty word over $\Delta$ and $d\in\Delta$. Let $s^0$ be the sequence $z$ followed by $d,d,\dots$, and for $i\ge1$ and $p\ge0$ let

$$
s^i_p=u\bigl(s^{i-1}_{p-1},\,s^{i-1}_p,\,s^{i-1}_{p+1}\bigr),\qquad s^{i-1}_{-1}:=\bot .
$$

There are a [distributed automaton](distributed-automata.md) $(Q,q_0,\delta,F)$ over $1$-relational graphs with a one-letter labeling alphabet, for any choice of $F\subseteq Q$, and a map $\mathrm{out}:Q\to\Delta\cup\{\bot\}$, all computable from $u$, $z$ and $d$, with the following property. On the directed path $v_1\to v_2\to\dots\to v_k$, for every $1\le i\le k$ and every round $t$,

$$
\mathrm{out}\bigl(\rho_t(v_i)\bigr)=\begin{cases}\bot&t<2i-1,\\ s^{i-1}_{\,t-2i+1}&t\ge2i-1.\end{cases}
$$

So the node $v_i$ shows the sequence $s^{i-1}$, one entry in each round from the round $2i-1$ on.

## Depends on

- [Distributed automata](distributed-automata.md)

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement in this form and its proof are derived here.
