# The register automaton of a two-counter machine

A two-counter machine is turned into a one-state register automaton over the composition algebra of rational polynomials, with six registers: for the state and the two counters of the machine, the number of steps read, a polynomial used for zero tests, and a witness.

**Definition.** Let $M = (Q, \delta)$ be a [two-counter machine with a total transition function](two-counter-machine-with-a-total-transition-function.md), with states $Q = \{1, \dots, n\}$, $n \ge 1$. Its transitions are the pairs $\tau = ((i, b_1, b_2), (j, d_1, d_2))$ with $\delta(i, b_1, b_2) = (j, d_1, d_2)$.

Let $\mathcal C = (\mathbb Q[x], +, \times, \circ)$ be the [composition algebra](composition-algebra.md), where $P \circ R$ is the polynomial $P(R(x))$. For $1 \le i \le n$ let $E_i(x) = \prod_{1 \le j \le n,\ j \ne i} (x - j)$, so that $E_1 = 1$ when $n = 1$. The *register automaton $M'$ of $M$* is the [bottom-up register automaton](bottom-up-register-automaton.md) over $\mathcal C$ with:

- the input symbols $\bot$, of rank $0$, and every transition $\tau$ of $M$, of rank $1$;
- a single state $s$ and six registers $r_q, r_1, r_2, r_+, r_z, r_w$;
- for $\bot$, the rule $\bot \to s$ setting $(r_q, r_1, r_2, r_+, r_z, r_w)$ to the constant polynomials $(1, 0, 0, 0, 1, 1)$;
- for each transition $\tau = ((i, b_1, b_2), (j, d_1, d_2))$, the rule $\tau(s) \to s$ whose update, computed from the register values before the step, is $r_q \leftarrow j$, $r_1 \leftarrow r_1 + d_1$, $r_2 \leftarrow r_2 + d_2$, $r_+ \leftarrow r_+ + 1$, $r_z \leftarrow r_z \times (x - r_+ - 1)$ and $r_w \leftarrow r_w \times (E_i \circ r_q) \times T_1 \times T_2$, where $T_k = r_k$ if $b_k = 1$ and $T_k = r_z \circ r_k$ if $b_k = 0$;
- the output $(E_n \circ r_q) \times r_w$ at the state $s$.

These updates and the output are [polynomial functions](is-polynomial.md) of $\mathcal C$, with the polynomials $x$, $E_i$ and the integers involved as constants.

## Remarks

The source's claims beyond the statement above. After $M'$ has read $\bot$ and then $m$ transitions, $r_+$ holds $m$ and $r_z$ holds the polynomial $Z_m(x) = \prod_{j=1}^{m} (x - j)$, so that $Z_0 = 1$ (p. 16).

After $M'$ has read $\bot$ and then a computation from $(1, 0, 0)$ that ends in the configuration $(q, c_1, c_2)$, the registers $r_q$, $r_1$ and $r_2$ hold the constant polynomials $q$, $c_1$ and $c_2$. See [Reachability of the last state of a two-counter machine](reachability-of-the-last-state-of-a-two-counter-machine.md).

## Sources

- Adrien Boiret, Radosław Piórkowski and Janusz Schmude, "Reducing Transducer Equivalence to Register Automata Problems Solved by \"Hilbert Method\"", in *FSTTCS 2018*, LIPIcs 122, 2018, pp. 48:1–48:16, doi:[10.4230/LIPIcs.FSTTCS.2018.48](https://doi.org/10.4230/LIPIcs.FSTTCS.2018.48); numbering of arXiv:1806.04361v2 ([arXiv](https://arxiv.org/abs/1806.04361v2)): Section 4, Definition 18, pp. 14–15, and the reduction of two-counter reachability, pp. 15–16 (the six registers, the polynomials written $P_{q=i}$ and $P^{\le m}_{c=0}$ there, the register updates, and the output function). The source prints the output function as $(P_{q=i})[x := r_q] \times r_w$, leaving the index $i$ free; its next sentence shows that the factor for the last state $n$ is meant, and that is the output used here. The source does not list the initial register values: the values chosen here satisfy its invariants after no step, where the witness register only needs a nonzero value, here $1$.
