# Simultaneous pumping of the finite partial orbit of an infinite word

Let $\mathcal T=(Q,\Sigma,\delta)$ be an [S-automaton](automaton-semigroups.md), with finite
nonempty state set $Q$ and finite alphabet $\Sigma$. A state acts on an infinite word by reading
one letter and emitting one letter at each step. Its output is defined exactly when no required
transition is missing. A finite state word acts by composition of these partial maps, with the empty word
acting as the identity. Write $O(\alpha)=Q^*\circ\alpha$ for the set of all defined outputs
on $\alpha\in\Sigma^\omega$.

Suppose $O(\alpha)$ is finite. There are integers $0\le i < j$ such that the same replacement
on every $\beta\in O(\alpha)$,

$$
F(\beta)=\beta[0,i)\,\bigl(\beta[i,j)\bigr)^\omega ,
$$

gives a bijection from $O(\alpha)$ onto $O(F(\alpha))$ preserving the entire labeled partial
action. Here positions start at zero, the right endpoint of each block is excluded, and
$w^\omega$ repeats the nonempty word $w$ forever. For every $\boldsymbol q\in Q^*$ and
$\beta\in O(\alpha)$ the two outputs $\boldsymbol q\circ\beta$ and $\boldsymbol q\circ F(\beta)$
are either both undefined or both defined, with

$$
\boldsymbol q\circ F(\beta)=F(\boldsymbol q\circ\beta)
$$

in the latter case. The block $\alpha[i,j)$ contains every letter occurring infinitely often
in $\alpha$. In particular $F(\alpha)$ is ultimately periodic with the same finite orbit size.

## Depends on

- [Automaton semigroups and monoids](automaton-semigroups.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Output of a partial synchronous run](../synchronous-transducer-state-actions/run-out.md)

## Proof depends on

- [Length preservation](../synchronous-transducer-state-actions/run-out-length.md)
- [Prefix compatibility](../synchronous-transducer-state-actions/run-out-prefix.md)
- [The Cartesian product of two finite sets is finite](../../../SetTheory/finite-sets/cartesian-products-of-finite-families/finite-product-finite.md)
- [A map to a smaller finite set has a collision](../../../Combinatorics/elementary-enumeration/pigeonhole-principle/a-map-to-a-smaller-finite-set-has-a-collision.md)

## Expansion

Separate the choice of a common prefix preserving failures and distinctions from the simultaneous
return of the states of the defined runs.

For the alternative approach by duality, let $\operatorname{Pre}\alpha$ consist of the finite
prefixes of $\alpha$. For $K\subseteq Q^*$ and $L\subseteq\Sigma^*$, form $K/L$ by identifying
state words whose partial actions agree on $L$, including where they are undefined. The dual
transducer replaces each $p\xrightarrow{a/b}q$ by $a\xrightarrow{p/q}b$. Use it to form the
analogous quotient of input words by their actions on state words. Write $\partial K$ and
$\partial L$ for the languages of reversed words.

For $K$ closed under taking suffixes, establish that $K/\operatorname{Pre}\alpha$ is infinite
exactly when the set of defined outputs $K\circ\alpha$ is infinite. For such $K$ and for $L$
closed under taking prefixes, establish that $K/L$ is infinite exactly when $\partial L/\partial K$ is infinite.

The source uses both comparisons without proof: D'Angeli, Francoeur, Rodaro and Wächter, 2022,
§2, Proposition 2.6, arXiv p. 9, citing their 2020 paper, Proposition 2.4, for the first, and
Proposition 2.7, arXiv p. 9, citing Proposition 3.1 of that paper, for the second.

## Sources

- Daniele D'Angeli, Dominik Francoeur, Emanuele Rodaro and Jan Philipp Wächter, "On the orbits of automaton semigroups and groups", *Algebra and Discrete Mathematics* 33(1), 2022, pp. 1–29, doi:[10.12958/adm1692](https://doi.org/10.12958/adm1692), [arXiv:2007.10273v1](https://arxiv.org/abs/2007.10273v1), §4, Proposition 4.1 and its proof (not read; unverified), for the ultimately periodic finite-orbit conclusion.
- In the same version, §2, p. 3 (not read; unverified), for prefixes and closure under prefixes or suffixes, pp. 3–4 (not read; unverified), for reversal, p. 7 (not read; unverified), for the dual, p. 8 (not read; unverified), for restricted orbits, and p. 9 (not read; unverified), for the quotients. Proposition 2.6 (not read; unverified) and Proposition 2.7 (not read; unverified) concern the two infinitude comparisons.
- D. D'Angeli, D. Francoeur, E. Rodaro and J. P. Wächter, *Infinite automaton semigroups and groups have infinite orbits*, *J. Algebra* 553 (2020), 119–137, Proposition 2.4 (not read; unverified) and Proposition 3.1 (not read; unverified), as cited for those comparisons.

The simultaneous preservation of the labeled partial action is derived here.
