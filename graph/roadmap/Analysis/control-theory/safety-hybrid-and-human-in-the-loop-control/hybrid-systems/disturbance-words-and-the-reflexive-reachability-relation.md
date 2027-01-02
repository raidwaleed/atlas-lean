# Disturbance words and the reflexive reachability relation

Let $X$ be a set of states, $W$ a set of disturbances and $f:X\times W\to X$ an update map. Every disturbance is allowed at every state. A word $(w_0,\ldots,w_{n-1})\in W^n$ of length $n\ge 0$ drives $x_0$ to $x_n$ by the recurrence

$$
x_{i+1}=f(x_i,w_i)\qquad(0\le i < n).
$$

Define the relation $R$ on $X$ by $x\,R\,y$ if $y=f(x,w)$ for some $w\in W$. Write $R^*$ for its reflexive transitive closure. For every $x,y\in X$, the relation $x\,R^*\,y$ holds if and only if some finite disturbance word drives $x$ to $y$.

More precisely, for an initial set $I\subseteq X$ define

$$
A_0=I,\qquad A_{k+1}=\{f(z,w):z\in A_k,\ w\in W\}\qquad(k\ge 0).
$$

For every integer $k\ge 0$, $A_k$ is exactly the set of endpoints of words of length $k$ starting in $I$. If $x_0\in I$, the prefix of length $k$ of any word of length $n$ ends at $x_k\in A_k$ for each $0\le k\le n$. In particular,

$$
\{y\in X:\exists x\in I,\ x\,R^*\,y\}=\bigcup_{k\ge 0}A_k.
$$

The empty word leaves the starting state unchanged. If $W$ is empty this is the only word, and $A_k$ is empty for every $k>0$.

## Depends on

- [Discrete-time dynamical system](../discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md) and [reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md)

## Proof depends on

- [Discrete dynamics as labelled transition systems](../discrete-time-systems-and-safety/labelled-transition-system-of-discrete-dynamics.md) for the correspondence between words and labelled runs
- [Reachability as the reflexive transitive closure of the unlabelled step](../../../../ComputerScience/programming-language-semantics/pcf-and-computational-adequacy/operational-semantics-and-program-equivalence/operational-semantics-over-labelled-transition-s/steps-iff-refl-trans-gen.md)

## Sources

- The characterization by disturbance words and exact-length layers is derived here.
