# Each value of a pull count precedes at most one choice of that arm

Let $(A_1,X_1,\ldots,A_n,X_n)$ be a history of $n$ rounds, let $i$ be an arm, and let $T_i(t)=\#\{u\le t:A_u=i\}$ be its [pull count](pull-count.md) after $t$ rounds, so that $T_i(0)=0$ and $T_i(t-1)$ counts the choices of $i$ before round $t$. For every integer $k\ge0$ there is at most one round $t\in\{1,\ldots,n\}$ with

$$
A_t=i\qquad\text{and}\qquad T_i(t-1)=k.
$$

## Depends on

- [History of a bandit interaction](history.md)
- [Pull count of an arm](pull-count.md)

## Proof depends on

None.

## Sources

The lemma is derived here.
