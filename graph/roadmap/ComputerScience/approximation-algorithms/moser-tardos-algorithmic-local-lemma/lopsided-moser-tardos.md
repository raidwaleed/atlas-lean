# Lopsided Moser-Tardos theorem

In the variable model with mutually independent variables, let $A_1, \dots, A_m$ be the events, let $x_1, \dots, x_m \in [0,1)$, and for each $i$ let $\Gamma'(i)$ be a set of indices that contains every $j$ for which $A_j$ is [lopsidependent](lopsidependent-events.md) with $A_i$. Suppose that for every $i$

$$
\Pr[A_i] \le x_i \prod_{j \in \Gamma'(i)} (1 - x_j).
$$

Then the conclusions of the Moser-Tardos theorem hold under every valid selection rule for the [Moser-Tardos algorithm](moser-tardos-algorithm.md): the expected number of resamplings of $A_i$ is at most $x_i/(1-x_i)$ for every $i$, and almost surely the algorithm stops after finitely many steps, at an assignment that avoids all events. In particular such an assignment exists. If under the rule the number of resamplings of $A_i$ is not a random variable, then the bound on its expected number means that this number is at most some random variable with expectation at most $x_i/(1-x_i)$.

The symmetric case: suppose instead that, for a real number $q$ and a natural number $d$, every event has probability at most $q$ and is lopsidependent with at most $d$ events, and that $e\,q\,(d+1) \le 1$. Then under every valid selection rule the algorithm stops almost surely at an assignment that avoids all events, and the expected number of resamplings of each event is at most $1/d$ when $d \ge 1$, and at most $q/(1-q)$ when $d = 0$, in the same sense.

## Proof sketch

Build witness trees with respect to lopsidependence: the label of a child is equal to the label of its parent or is that of a lopsidependent event. Two consecutive resamplings of events that are not lopsidependent can be commuted: in the new order each of the two events still holds when it is resampled, and the assignment after both is the same. So a log can be normalized to a canonical depth-ordered form; the witness tree lemma then holds with lopsidependence in place of adjacency, and the counting argument is unchanged.

For the symmetric case let $\Gamma'(i)$ be the set of all $j$ for which $A_j$ is lopsidependent with $A_i$. Take $x_i = 1/(d+1)$ when $d \ge 1$, and $x_i = \Pr[A_i]$ when $d = 0$.

## Depends on

- [Moser-Tardos resampling algorithm in the variable model](moser-tardos-algorithm.md)
- [Lopsidependent events in the variable model](lopsidependent-events.md)

## Proof depends on

- [Moser-Tardos witness tree lemma](moser-tardos-witness-tree-lemma.md)
- [Moser-Tardos theorem: the resampling algorithm finds an assignment avoiding all events](moser-tardos-theorem.md)

## Sources

- Robin A. Moser and Gábor Tardos, "A Constructive Proof of the General Lovász Local Lemma", Journal of the ACM 57(2), 2010.
