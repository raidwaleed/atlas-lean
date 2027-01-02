# The fixed-start companions are equivalent exactly when the automaton is universal

Let $\mathcal A=(\Sigma,Q,I,F,\delta)$ be a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md), and let $\mathcal A_1$ and $\mathcal A_2$ be its [fixed-start companions](fixed-start-companions-of-a-nominal-automaton.md), whose alphabet is $\Sigma\uplus\overline Q\uplus\{\diamond\}$. Let

$$
K=\{\diamond^n\,\overline q\,w : n\ge 0,\ q\in Q,\ w\in\mathcal L(q)\},
$$

where $\mathcal L(q)\subseteq\Sigma^*$ is the language accepted from $q$ in $\mathcal A$. Then

$$
\mathcal L(\mathcal A_1)=\mathcal L(\mathcal A)\cup K
\qquad\text{and}\qquad
\mathcal L(\mathcal A_2)=\Sigma^*\cup K.
$$

In particular, the two languages contain the same words outside $\Sigma^*$, and $\mathcal L(\mathcal A_1)=\mathcal L(\mathcal A_2)$ if and only if $\mathcal L(\mathcal A)=\Sigma^*$.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Fixed-start companions of a nominal automaton](fixed-start-companions-of-a-nominal-automaton.md)

## Proof depends on

None.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; in the numbering of arXiv:1910.11666v7, the proof of Proposition 5.3 (not read; unverified), for the idea of reducing universality to the equivalence of two automata built from the given one.
- The two languages and the equivalence above are derived here.
