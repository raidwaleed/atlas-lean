# Dropping a pumped prefix under complete reversible state action

Let $\mathcal T=(Q,\Sigma,\delta)$ be a [complete reversible S-automaton](automaton-semigroups.md)
with finite nonempty state set $Q$ and finite alphabet $\Sigma$. For each state and input letter
there is exactly one step. For each input letter and target state there is at most one incoming
step with that letter. No permutation condition is imposed on the output letters.

For an infinite word $\gamma$, let $O(\gamma)=Q^*\circ\gamma$ be its orbit under finite
compositions of state actions, including the identity. Write $\operatorname{drop}_k$ for removal
of the first $k$ letters. For every finite word $u$, including the empty word, and every
$\beta\in\Sigma^\omega$,

$$
O(\beta)=\{\operatorname{drop}_{|u|}(\gamma):\gamma\in O(u\beta)\} .
$$

In particular, if $\alpha\in\Sigma^\omega$ has finite orbit, one can choose $u\in\Sigma^*$ and $v\in\Sigma^+$
as in the [simultaneous pumping lemma](simultaneous-pumping-of-the-finite-partial-orbit-of-an-infinite-word.md)
so that $v$ contains every letter occurring infinitely often in $\alpha$ and

$$
|O(v^\omega)|\le |O(uv^\omega)|=|O(\alpha)| .
$$

Thus the purely periodic word obtained by repeating the same nonempty block also has finite orbit.

## Depends on

- [Automaton semigroups and monoids](automaton-semigroups.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Simultaneous pumping of the finite partial orbit of an infinite word](simultaneous-pumping-of-the-finite-partial-orbit-of-an-infinite-word.md), for the orbit action and the choice of prefix and block

## Proof depends on

- [Testing reversibility](../synchronous-transducer-state-actions/reversible-iff.md)
- [Totality of the word actions](../synchronous-transducer-state-actions/complete-iff-run-out-ne-none.md)
- [An injective map from a finite set to itself is surjective](../../../SetTheory/finite-sets/injective-self-map-finite-set-surjective.md)
- [Output of a sequential transducer on a concatenation](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/sequential-transducers-mealy-and-moore-machines/run-out-append.md)

## Expansion

For a state word $\boldsymbol p$, let $\boldsymbol p\cdot u$ record the states reached after
reading $u$, each state receiving the preceding state's output. In an S-automaton that is not
complete, $\boldsymbol p\cdot u$ is undefined when the output $\boldsymbol p\circ u$ is. Separate the bijection at each
finite length from the splitting of the output at $|u|$. Extend the length-preserving bijection
to $Q^*\cup Q^\omega$ by considering compatible finite prefixes of state sequences.

The source states without proof (D'Angeli, Francoeur, Rodaro and Wächter, 2022, §2, Fact 2.3,
arXiv p. 8) that, for every complete and reversible S-automaton and every $u\in\Sigma^*$, the map
$\boldsymbol p\mapsto\boldsymbol p\cdot u$ on $Q^*\cup Q^\omega$ is a length-preserving bijection.

## Sources

- Daniele D'Angeli, Dominik Francoeur, Emanuele Rodaro and Jan Philipp Wächter, "On the orbits of automaton semigroups and groups", *Algebra and Discrete Mathematics* 33(1), 2022, pp. 1–29, doi:[10.12958/adm1692](https://doi.org/10.12958/adm1692), [arXiv:2007.10273v1](https://arxiv.org/abs/2007.10273v1), §4, Proposition 4.1 and its proof (not read; unverified), for the periodic finite-orbit conclusion.
- In the same version, §2, pp. 5–6 (not read; unverified), for the right action on state words, and Fact 2.3, p. 8 (not read; unverified), for the bijection on state sequences.

The suffix identity and the orbit size bound are derived here.
