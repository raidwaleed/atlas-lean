# The domination chain

Let $G$ be a finite simple graph with vertex set $V$; the graph need not be connected, and $V$ may be empty. For $v \in V$ let $N[v]$ be the set that consists of $v$ and its neighbours. A set $S \subseteq V$ is

- *independent* if no two vertices of $S$ are adjacent,
- [*dominating*](is-dominating.md) if the union of the sets $N[v]$ with $v \in S$ is $V$,
- [*irredundant*](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/domination-identifying-codes-and-metric-dimension/irredundance/is-irredundant.md) if for every $v \in S$ the set $N[v]$ is not contained in the union of the sets $N[u]$ with $u \in S \setminus \{v\}$.

In what follows, maximal and minimal refer to inclusion. Let

- $\operatorname{ir}(G)$ and $\operatorname{IR}(G)$ be the smallest and the largest number of elements of a maximal irredundant set,
- $\gamma(G)$ and $\Gamma(G)$ be the smallest and the largest number of elements of a minimal dominating set,
- $i(G)$ and $\alpha(G)$ be the smallest and the largest number of elements of a maximal independent set.

Then

$$\operatorname{ir}(G) \le \gamma(G) \le i(G) \le \alpha(G) \le \Gamma(G) \le \operatorname{IR}(G).$$

## Expansion

A maximal independent set is dominating, because a vertex outside it has a neighbour in it, and it is a minimal dominating set, because none of its vertices has a neighbour in it. A minimal dominating set $D$ is irredundant: if $v \in D$ and $N[v]$ were contained in the union of the sets $N[u]$ with $u \in D \setminus \{v\}$, then $D \setminus \{v\}$ would be dominating. It is a maximal irredundant set, because for $w \notin D$ the set $N[w]$ is contained in the union of the sets $N[u]$ with $u \in D$. So the maximal independent sets are among the minimal dominating sets, and these are among the maximal irredundant sets. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Cockayne, Hedetniemi and Miller and in the book of Haynes, Hedetniemi and Slater for the chain of six parameters, compare the statement and the definitions with it and give the place.

## Depends on

- [Dominating set](is-dominating.md)
- [Domination number](domination-number.md)
- [Independent domination number](indep-domination-number.md)
- [Irredundant sets](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/domination-identifying-codes-and-metric-dimension/irredundance/is-irredundant.md)
- [Independent dominating set](is-indep-dominating.md)

## Proof depends on

None.

## Sources

- E. J. Cockayne, S. T. Hedetniemi and D. J. Miller, "Properties of hereditary hypergraphs and middle graphs", *Canadian Mathematical Bulletin* 21 (1978), 461–468 (not read; unverified).
- T. W. Haynes, S. T. Hedetniemi and P. J. Slater, *Fundamentals of Domination in Graphs*, Marcel Dekker, 1998 (not read; unverified).
