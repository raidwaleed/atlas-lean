# Optimal but incomplete addition in sign analysis

Let $\Sigma=\{-,0,+\}$ and let $s:\mathbb Z\to\Sigma$ take an integer to its sign. Order powersets by inclusion and pairs of sets componentwise. Write $\alpha(X)=\{s(x)\mid x\in X\}$ for a set of integers $X$, and $\gamma(U)=\{x\in\mathbb Z\mid s(x)\in U\}$ for a set of signs $U$. Use these maps componentwise on the input pair and singly on the result.

For $X,Y\subseteq\mathbb Z$, let $c(X,Y)=\{x+y\mid x\in X,\ y\in Y\}$. For $U,V\subseteq\Sigma$, let $a(U,V)$ be the union of the [abstract sums of signs](../../abstract-interpretation/add-signs.md) over $u\in U$ and $v\in V$, with the empty union equal to $\varnothing$.

Then $a$ is [optimal](sound-optimal-and-complete-abstractions.md): for all $U,V$,

$$
a(U,V)=\alpha\bigl(c(\gamma(U),\gamma(V))\bigr).
$$

It is not complete: for $X=\{1\}$ and $Y=\{-1\}$, the abstract sum $a(\alpha(X),\alpha(Y))$ contains all three signs while $\alpha(c(X,Y))=\{0\}$. Consequently there is no monotone abstraction of $c$ that is both sound and complete for these maps.

## Depends on

- [Abstract addition on signs](../../abstract-interpretation/add-signs.md)
- [Sound, optimal and complete abstractions](sound-optimal-and-complete-abstractions.md)

## Proof depends on

- [Soundness of abstract sign addition](../../abstract-interpretation/sign-add-mem-add-signs.md)
- [Optimality and existence of sound and complete abstractions](sound-and-complete-abstractions-are-optimal.md)

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/>: Section 12.2 (the remark that $\alpha \circ \gamma$ is in many cases the identity function, and Exercise 12.14 for sign analysis); Section 12.5, Exercise 12.46 (sound and complete implies optimal, but not conversely, compare Exercises 12.36 and 12.43) and Exercise 12.47 (a sound and complete abstraction exists if and only if the optimal abstraction is sound and complete).
