# Transitivity and wreath compatibility of action division

Let $X=(P,S)$ and $Y=(Q,T)$ be faithful right actions of nonempty
semigroups, and let $X'=(P',S')$, $Y'=(Q',T')$ and $Z=(R,U)$ be further
such actions. Write $X\mid Y$ for [division of right actions](semigroup-quotient-and-generator-test-for-division-of-right-actions.md):
there is a surjection $\varphi:D\to P$ from $D\subseteq Q$ such that
for each $s\in S$ some $t\in T$ maps $D$ into itself and satisfies
$\varphi(q\cdot t)=\varphi(q)\cdot s$ for every $q\in D$.

Use the wreath action $X\circ Y$ on $P\times Q$. With multiplicative
notation, a pair $(f,t)$ with $f:Q\to S$ and $t\in T$ acts by

$$
(p,q)\cdot(f,t)=(p\cdot f(q),q\cdot t).
$$

Division is transitive and compatible with this product:

$$
X\mid Y,\quad Y\mid Z\quad\Longrightarrow\quad X\mid Z,
$$

$$
X\mid X',\quad Y\mid Y'\quad\Longrightarrow\quad
X\circ Y\mid X'\circ Y'.
$$

For the second implication, the product of the witnessing partial
surjections on the product of their domains is a witness. Each lifted
pair has a function defined on **all** of $Q'$, even outside the domain
of the second surjection.

The assertion uses the displayed lifting condition on the wreath actions.
It holds also for empty state sets. If a wreath action is not faithful,
its transformation semigroup is the image of that action on the state
set, identifying pairs that act alike. No faithfulness of the pairs on
an empty product is asserted.

## Depends on

- [Division by a partial surjection](semigroup-quotient-and-generator-test-for-division-of-right-actions.md)
- [Semidirect and wreath products of transformation semigroups](wreath-products-of-transformation-semigroups.md), including the right-action convention.

## Proof depends on

- [The surjection from admissible lifts](semigroup-quotient-and-generator-test-for-division-of-right-actions.md)
- [Lifting a family through a surjection](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/lifting-a-family-through-a-surjection.md), for the first coordinate on the second partial domain.

## Expansion

Distinguish the domain of a composite partial surjection from the
product domain. A family of lifts is a choice of elements, not a
multiplication-preserving section.

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, *The Krohn–Rhodes theorem and local divisors*, Fundamenta Informaticae 116 (2012), 65–77 (not read; unverified), for the notion of division of transformation semigroups. Transitivity and wreath compatibility are derived here.
