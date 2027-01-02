# NP-hardness of circuit minimization with an EXP oracle collapses NEXP to EXP

For an oracle $A$, take $M^A$ to be either $\mathrm{MCSP}^A$ or $\mathrm{MKTP}^A$, separately. The former minimizes the size of circuits with access to $A$. The latter tests a bound on $|d|+t$ for a description $d$ and a time limit $t$. In the source's convention the fixed universal machine with access to $A$ and random access to $d$ must accept the test for index $i$ and symbol $b$ within $t$ steps exactly when $b$ is the symbol at $i$, including the end marker. This differs from requiring the machine to output the symbol by the deadline on the linked definition page.

The target for many-one reductions is as follows. Hardness for a class means that every language in it reduces to the stated problem.

With a standard $\mathrm{EXP}$-complete oracle, $\mathrm{NP}$-hardness of $M^{\mathrm{EXP}}$ under polynomial-time reductions implies $\mathrm{NEXP}=\mathrm{EXP}$.

## Expansion

- Succinct versions of reductions from SAT whose output bits are computable with an $\mathrm{EXP}$ oracle (polynomial-time reductions), for succinct 3SAT, with the resulting class containment.
- The succinct $\mathrm{MKTP}^A$ bound of Theorem 9 and its transfer to the linked output convention.

## Depends on

- [Oracle circuit minimization MCSP^A and MKTP^A](oracle-circuit-minimization-mcsp-a.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class NEXP](../../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [The class EXP](../../../complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Oracle-succinct presentation of a language](oracle-succinct-presentation-of-a-language.md)
- [Second-level upper bound for oracle-succinct MCSP](second-level-upper-bound-for-oracle-succinct-mcsp.md)
- [Succinct 3SAT is NEXP-complete](../../../completeness-other-classes/succinct-3sat/succinct-three-sat-nexp-complete.md)

## Sources

- Eric Allender, Dhiraj Holden and Valentine Kabanets, *The Minimum Oracle Circuit Size Problem*, STACS 2015, LIPIcs 30, §1.1, pp. 22–23; §1.3, p. 24; §2, Definitions 1–3 and the following transfer statement, p. 25; §2.1, Theorems 7 and 9 and Corollary 8, pp. 26–27; §3.1, Theorems 15 and 17 and Corollaries 18 and 19, pp. 28–29, <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.21/LIPIcs.STACS.2015.21.pdf>.
