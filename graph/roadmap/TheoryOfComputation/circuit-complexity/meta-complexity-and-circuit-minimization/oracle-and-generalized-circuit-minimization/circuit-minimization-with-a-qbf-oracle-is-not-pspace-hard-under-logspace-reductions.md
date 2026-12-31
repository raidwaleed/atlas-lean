# Circuit minimization with a QBF oracle is not PSPACE-hard under logspace reductions

For an oracle $A$, take $M^A$ to be either $\mathrm{MCSP}^A$ or $\mathrm{MKTP}^A$, separately. The former minimizes the size of circuits with access to $A$. The latter tests a bound on $|d|+t$ for a description $d$ and a time limit $t$. In the source's convention the fixed universal machine with access to $A$ and random access to $d$ must accept the test for index $i$ and symbol $b$ within $t$ steps exactly when $b$ is the symbol at $i$, including the end marker. This differs from requiring the machine to output the symbol by the deadline on the linked definition page.

The target for many-one reductions is as follows. Hardness for a class means that every language in it reduces to the stated problem.

Let $\mathrm{QBF}$ be the language of true quantified Boolean formulas. Neither problem with oracle $\mathrm{QBF}$ is $\mathrm{PSPACE}$-hard under logspace reductions. For $\mathrm{MCSP}^{\mathrm{QBF}}$ this contrasts with completeness for $\mathrm{PSPACE}$ under $\mathrm{ZPP}$ Turing reductions.

## Expansion

- Succinct versions of reductions whose output bits are computable in polynomial space (logspace reductions), for succinct QBF, with the resulting class containment.
- $\mathrm{EXPSPACE}$-completeness of succinct QBF with the chosen encoding, which with the space hierarchy theorem rules out $\mathrm{EXPSPACE}=\mathrm{PSPACE}$.
- The succinct $\mathrm{MKTP}^A$ bound of Theorem 9 and its transfer to the linked output convention.

## Depends on

- [Oracle circuit minimization MCSP^A and MKTP^A](oracle-circuit-minimization-mcsp-a.md)
- [TQBF as a decision problem](../../../completeness-other-classes/true-quantified-boolean-formulas/tqbf-dec.md)
- [Log-space many-one reductions](../../../complexity-classes/time-and-space-complexity-classes/log-space-red.md)
- [Polynomial space for decision problems](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)
- [ZPP](../../../complexity-classes/time-and-space-complexity-classes/zpp.md)

## Proof depends on

- [Oracle-succinct presentation of a language](oracle-succinct-presentation-of-a-language.md)
- [Second-level upper bound for oracle-succinct MCSP](second-level-upper-bound-for-oracle-succinct-mcsp.md)
- [TQBF is PSPACE-complete](../../../completeness-other-classes/true-quantified-boolean-formulas/tqbf-pspace-complete.md)
- [The class EXPSPACE](../../../complexity-classes/time-and-space-complexity-classes/expspace.md)
- [Space hierarchy theorem for space-constructible bounds](../../../computational-complexity/hierarchy-theorems-and-barriers/space-hierarchy-theorem/space-hierarchy-theorem-for-space-constructible.md)

## Sources

- Eric Allender, Dhiraj Holden and Valentine Kabanets, *The Minimum Oracle Circuit Size Problem*, STACS 2015, LIPIcs 30, §1.1, pp. 22–23; §1.3, p. 24; §2, Definitions 1–3 and the following transfer statement, p. 25; §2.1, Theorems 7 and 9 and Corollary 8, pp. 26–27; §3.1, Theorems 15 and 17 and Corollaries 18 and 19, pp. 28–29, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.21/LIPIcs.STACS.2015.21.pdf>.
