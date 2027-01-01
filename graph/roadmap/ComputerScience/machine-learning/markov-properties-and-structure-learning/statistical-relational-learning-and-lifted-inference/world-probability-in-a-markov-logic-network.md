# World probability in a Markov logic network

Let $L$ be a [Markov logic network](markov-logic-network.md) with domain $C$, formulas $F_i$ with $k_i$ free variables, and log-weights $w_i$, where $i$ ranges over the finite index set $I$. A *ground atom* is a predicate of $L$ applied to a tuple of constants of the length given by its arity. A *possible world* $x$ specifies which ground atoms are true.

A *grounding* of $F_i$ is an assignment of constants to its free variables, that is, a tuple in $C^{k_i}$. Different variables may receive the same constant; repeated occurrences of one variable receive the same constant. A formula without free variables has one grounding, the empty tuple. In the resulting sentence each constant denotes itself and quantifiers range over $C$. Let $n_i(x)$ be the number of groundings of $F_i$ that are true in $x$. The *probability* of the world $x$ is

$$
P(x) = \frac{1}{Z} \exp\Big(\sum_{i\in I} w_i\, n_i(x)\Big), \qquad Z = \sum_{x'} \exp\Big(\sum_{i\in I} w_i\, n_i(x')\Big),
$$

where $x'$ ranges over the finitely many possible worlds. The exponential $\exp(\sum_{i\in I} w_i\, n_i(x))$ is the *weight* of the world $x$, and $Z$ is the *partition function*. There is at least one world and every summand of $Z$ is positive, so $Z > 0$.

See [Finite relational Markov logic networks](gibbs-factorization-probability.md) for the Gibbs factorization of $P$, and [Ground graph of a Markov logic network](ground-graph-of-a-markov-logic-network.md) for the graph over whose cliques it factorizes.

## Remarks

If two worlds differ only in the number of true groundings of one formula $F_i$, a positive $w_i$ gives the world with more true groundings the larger probability, and a negative $w_i$ the smaller one. Since every $w_i$ is a real number, no world has probability $0$. A Markov logic network is a modelling formalism: its weights are parameters, set by the modeller or fitted to data, not consequences of the logic. This is not part of the definition.

If a unary predicate $S$ is true of exactly $s$ constants in a world, the formula $S(u)\wedge S(v)$ with two distinct variables $u,v$ has $s^2$ true groundings, including the diagonal; $S(u)\wedge S(u)$ has only $s$. This is not part of the definition.

**Example.** Take the single weighted formula $1.5 : \mathrm{Smokes}(u) \Rightarrow \mathrm{Cancer}(u)$ with $u$ free, two predicates and two constants. The four ground atoms give $16$ worlds, and $n_1(x) \in \{0, 1, 2\}$ counts the constants $c$ with $\neg\mathrm{Smokes}(c) \lor \mathrm{Cancer}(c)$ true in $x$. Each constant contributes the factor $3e^{1.5} + 1$ to $Z$, so $Z = (3 e^{1.5} + 1)^2$. This is not part of the definition.

## Sources

- P. Beame, G. Van den Broeck, E. Gribkoff and D. Suciu, [Symmetric weighted first-order model counting](https://doi.org/10.1145/2745754.2745760), PODS 2015, pp. 313–328. Example 1.1 and footnote 2 of [arXiv:1412.1505v3](https://arxiv.org/abs/1412.1505v3) give the finite-domain weighting rule and its log-weight convention.
- G. Van den Broeck, N. Taghipour, W. Meert, J. Davis and L. De Raedt, [Lifted probabilistic inference by first-order knowledge compilation](https://doi.org/10.5591/978-1-57735-516-8/IJCAI11-363), IJCAI 2011, pp. 2178–2185, §3.1, Example 2 (p. 2179): a real weight on a formula gives its reified predicate true weight exp(weight) and false weight 1.
- O. Kuželka, [Weighted First-Order Model Counting in the Two-Variable Fragment With Counting Quantifiers](https://doi.org/10.1613/jair.1.12320), *Journal of Artificial Intelligence Research* 70 (2021), 1281–1307, §2.4.1, p. 1286, Eq. (1) (finite-domain Markov logic distribution and groundings, following Richardson and Domingos). The original node-and-feature construction is Richardson and Domingos, “Markov Logic Networks”, *Machine Learning* 62 (2006), Definition 4.1.
