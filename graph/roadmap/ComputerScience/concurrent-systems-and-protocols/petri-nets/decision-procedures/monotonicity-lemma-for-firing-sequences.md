# Monotonicity lemma for Petri net firing sequences

Let $N$ be a [Petri net](../place-transition-petri-nets.md) with a finite set $P$ of places and a finite set $T$ of transitions, not both empty. For a place $p$ and a transition $t$, let $w(p,t)$ and $w(t,p)$ in $\mathbb{N}$ be the weights of the arcs from $p$ to $t$ and from $t$ to $p$, where $0$ means that there is no such arc. The net is ordinary if all its arcs have weight $1$; this is not assumed.

A marking is a map $P \to \mathbb{N}$. A transition $t$ is enabled at a marking $M$ if $w(p,t) \le M(p)$ for every place $p$. Firing it then gives the marking $M'$ with $M'(p) = M(p) - w(p,t) + w(t,p)$ for every $p$, written $M [t\rangle M'$. For a finite sequence $\sigma = t_1 \cdots t_n$ of transitions, $M [\sigma\rangle M'$ means that $M = M_0 [t_1\rangle M_1 [t_2\rangle \cdots [t_n\rangle M_n = M'$ for some markings $M_0, \dots, M_n$; for the empty sequence this is $M' = M$.

Let $M$ and $L$ be markings of $N$, added placewise.

1. If $M [\sigma\rangle M'$ for a finite sequence of transitions $\sigma$, then $M + L [\sigma\rangle M' + L$.
2. If an infinite sequence $\sigma = t_1 t_2 \cdots$ is enabled at $M$, that is, $M [t_1\rangle M_1 [t_2\rangle M_2 \cdots$ for some markings $M_1, M_2, \dots$, then $\sigma$ is enabled at $M + L$.

## Sources

- J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of 18 June 2019, <https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf>, Definitions 1.3.2 and 1.3.4, Proposition 1.3.6 and Lemma 1.3.7 ("Monotonicity lemma"), pp. 15–16.

The source treats ordinary nets; the weighted case is derived here.
