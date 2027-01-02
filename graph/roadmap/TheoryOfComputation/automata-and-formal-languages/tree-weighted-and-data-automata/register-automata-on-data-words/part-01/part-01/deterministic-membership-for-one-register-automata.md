# Deterministic membership of one-register automata is undecidable

No algorithm decides whether the language of a given nondeterministic register automaton with one register is recognized by some deterministic register automaton.

**Theorem.** The DRA membership problem is undecidable for one-register automata: there is no algorithm that, given a nondeterministic [register automaton](register-automata-on-data-words.md) $A$ with one register, decides whether some deterministic register automaton, with any number of registers, recognizes $L(A)$.

When the number $k$ of registers of the deterministic automaton is fixed, the problem becomes decidable for one-register inputs (Theorem 1.2 of the source), although not primitive recursive; for fixed $k$ it is undecidable for two-register inputs and for one-register inputs with guessing (Theorem 1.6 of the source).

## Depends on

- [Register automata on data words](register-automata-on-data-words.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finiteness of reachability sets of lossy counter machines is Σ⁰₁-complete](../../../../../../ComputerScience/concurrent-systems-and-protocols/distributed-execution-models/parameterized-and-infinite-state-verification/lossy-counter-machines/finiteness-for-lossy-counter-machines-sigma01-complete.md)
- [A lossy counter machine has finitely many reachable configurations exactly when its bad run encodings form a DRA language](lcm-finiteness-is-dra-membership-of-the-bad-encodings.md)

## Expansion

- Prove that it is undecidable, for a lossy counter machine with four counters, whether only finitely many configurations are reachable from its initial location with all counters $0$. Here a step applies an operation that is enabled at its source and may then lower the counters (used without proof in Clemente, Lasota and Piórkowski, *Determinisability of one-clock timed automata*, 2020, Section 5.1, Theorem 5.1, citing Mayr, *Undecidable problems in unreliable computations*, 2003, Theorem 13). The linked theorem on finiteness allows any number of counters and any start configuration, so it does not give this case by itself.
- Prove that for every lossy counter machine $M$ with four counters a nondeterministic one-register automaton recognizing the complement of the language $L_M$ of reversal run encodings of $M$ exists, where $L_M$ consists of the data words over $(Q \cup \Delta \cup \{c_1, \ldots, c_4\}) \times \mathbb A$ whose letters, read without data values, spell $p_n \delta_n \mathrm{enc}(u_n) \cdots p_1 \delta_1 \mathrm{enc}(u_1)\, p_0\, \mathrm{enc}(u_0)$ for a run $(q_0, \mathbf 0) = (p_0, u_0) \xrightarrow{\delta_1} \cdots \xrightarrow{\delta_n} (p_n, u_n)$ of $M$ with the steps just described (so a zero test of $c_j$ by $\delta_i$ needs $u_{i-1}(c_j) = 0$), with $\mathrm{enc}(u) = c_1^{u(c_1)} \cdots c_4^{u(c_4)}$, whose data values are distinct within each block $\mathrm{enc}(u_i)$, and in which, for each $i \ge 1$ and counter $c_j$, an increment of $c_j$ by $\delta_i$ gives every non-last occurrence of $c_j$ in $\mathrm{enc}(u_i)$ an occurrence of $c_j$ with the same data value in $\mathrm{enc}(u_{i-1})$, a decrement gives every occurrence of $c_j$ in $\mathrm{enc}(u_i)$ such an occurrence that is not the last occurrence of $c_j$ in $\mathrm{enc}(u_{i-1})$, a zero test leaves both blocks without $c_j$, and any other operation gives every occurrence of $c_j$ in $\mathrm{enc}(u_i)$ such an occurrence (stated without proof in Clemente, Lasota and Piórkowski, 2022, arXiv:2104.03690v4, Section 8.2.1).
- Prove that this one-register automaton is computable from $M$ (stated without proof in Clemente, Lasota and Piórkowski, 2022, arXiv:2104.03690v4, Section 8.2.1, after Lemma 8.2).

## Sources

- Lorenzo Clemente, Sławomir Lasota and Radosław Piórkowski, "Determinisability of register and timed automata", *Logical Methods in Computer Science* 18(2), 2022, paper 9, doi:[10.46298/lmcs-18(2:9)2022](https://doi.org/10.46298/lmcs-18(2:9)2022); numbering of arXiv:2104.03690v4 ([arXiv](https://arxiv.org/abs/2104.03690v4)): Theorem 1.4 (Section 1.3), its proof in Section 8.2 (encoding of lossy counter machine runs and Lemma 8.2, relating finiteness to DRA membership, with Corollary 8.3); Theorems 1.2 and 1.6.
- L. Clemente, S. Lasota and R. Piórkowski, "Determinisability of one-clock timed automata", in *31st International Conference on Concurrency Theory (CONCUR 2020)*, LIPIcs 171, paper 42, 2020, doi:10.4230/LIPIcs.CONCUR.2020.42; read as arXiv:2007.09340: Section 5.1, steps of a lossy counter machine and Theorem 5.1 (finiteness for four counters, all $0$ at the start).
- arXiv:2104.03690v4 (2022), read; published as L. Clemente, S. Lasota and R. Piórkowski, *Determinisability of register and timed automata*, Logical Methods in Computer Science 18(2) (2022), paper 9. The step locators follow the arXiv version.
