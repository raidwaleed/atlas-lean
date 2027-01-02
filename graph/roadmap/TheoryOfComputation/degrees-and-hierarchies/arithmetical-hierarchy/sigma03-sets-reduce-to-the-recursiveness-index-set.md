# Every Σ⁰₃ set many-one reduces to the index set of computable c.e. sets

Fix a standard acceptable numbering $(\varphi_e)_{e\in\mathbb N}$ of the partial computable functions, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.** For every $\Sigma^0_3$ set $A \subseteq \mathbb N$,

$$
A \le_m \mathrm{REC} = \{e \in \mathbb N : W_e \text{ is computable}\}:
$$

there is a total computable $f$ with $x \in A \iff W_{f(x)}$ computable, for every $x$.

## Remarks

The source's claims beyond the statement above. Miller modifies the moving-marker construction of [the cofiniteness index set](cofiniteness-index-set-is-sigma03-complete.md) so that, when the constructed set $B_x$ is coinfinite, the final marker positions bound the halting times of the diagonal computations. The $e$-th marker gets one more reason to be bumped, and its final position $p_e$ then satisfies: if $\psi_e(e)\downarrow$, then $\psi_{e,p_e}(e)\downarrow$, that is, the computation halts within $p_e$ steps. Here $\psi$ is the notes' numbering. So for coinfinite $B_x$ the set $K = \{e : \psi_e(e)\downarrow\}$ (Example 7.6) can be decided relative to $B_x$, that is, $K \le_T B_x$ (proof of Proposition 40.4).

The set $K$ in that proof differs from the linked [halting set](../turing-reducibility/halting-set.md) $\{n : \varphi_n(0)\downarrow\}$; the argument works equally with that set, which is m-equivalent to $K$.

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)

## Proof depends on

- [Parametrized s-m-n theorem](../../computability/exists-computable-code.md)
- [The cofiniteness index set is Σ⁰₃-complete](cofiniteness-index-set-is-sigma03-complete.md)
- [The halting set](../turing-reducibility/halting-set.md)
- [The halting set is not Turing reducible to a decidable set](../turing-reducibility/not-turing-reducible-halting.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40, the second part of the proof of Proposition 40.4, which modifies the proof of Proposition 40.3, and Example 7.6 (the set $K$).
