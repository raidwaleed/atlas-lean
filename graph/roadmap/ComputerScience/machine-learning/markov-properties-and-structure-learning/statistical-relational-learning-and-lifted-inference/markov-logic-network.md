# Markov logic network

Let $C$ be a finite nonempty set, the *domain*, whose elements also serve as distinct names for themselves, called *constants*. Let $R$ be a finite set of predicates, each with an arity, a nonnegative integer. Formulas are first-order formulas with equality over these predicates and constants, without other function symbols.

A *Markov logic network* $L$ over $C$ and $R$, with a finite index set $I$, assigns to each $i\in I$

- an integer $k_i\ge 0$;
- a formula $F_i$ with $k_i$ distinct free variables, in a fixed order, each of which occurs free in $F_i$;
- a finite real *log-weight* $w_i$.

The set $I$ may be empty, and the same formula may belong to several indices.

See [World probability in a Markov logic network](world-probability-in-a-markov-logic-network.md) for the distribution that $L$ defines on the possible worlds, and [Ground graph of a Markov logic network](ground-graph-of-a-markov-logic-network.md) for the graph on the ground atoms.

## Remarks

If no constant occurs in the formulas $F_i$, the same formulas and log-weights define a Markov logic network over every finite nonempty domain. A page that speaks of one network and lets the number of constants vary means this family; its partition function and its distribution over the domain $C$ are then written $Z_{L,C}$ and $P_{L,C}$. This is not part of the definition.

## Sources

- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, [Symmetric weighted first-order model counting](https://doi.org/10.1145/2745754.2745760), PODS 2015, pp. 313–328. Example 1.1 and footnote 2 of [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3) give the finite-domain weighting rule and its log-weight convention.
- G. Van den Broeck, N. Taghipour, W. Meert, J. Davis and L. De Raedt, [Lifted probabilistic inference by first-order knowledge compilation](https://doi.org/10.5591/978-1-57735-516-8/IJCAI11-363), IJCAI 2011, pp. 2178–2185, §3.1, Example 2 (p. 2179): a real weight on a formula gives its reified predicate true weight exp(weight) and false weight 1.
- O. Kuželka, [Weighted First-Order Model Counting in the Two-Variable Fragment With Counting Quantifiers](https://doi.org/10.1613/jair.1.12320), *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, §2.4.1, p. 1286, Eq. (1) (finite-domain Markov logic distribution and groundings, following Richardson and Domingos). The original node-and-feature construction is Richardson and Domingos, “Markov Logic Networks”, *Machine Learning* 62 (2006), Definition 4.1.
