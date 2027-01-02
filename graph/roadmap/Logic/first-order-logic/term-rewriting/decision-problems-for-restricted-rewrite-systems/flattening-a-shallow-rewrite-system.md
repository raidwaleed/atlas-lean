# Flattening turns a shallow rewrite system into a flat one

Replacing non-constant ground proper subterms of the rules by new constants, first in the left-hand sides and then in the right-hand sides, turns a finite shallow term rewriting system into a flat one after finitely many steps.

Let $R$ be a finite [shallow term rewriting system](shallow-term-rewriting-system.md) over a finite signature. Apply to $R$ step a) of [Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination](replacing-ground-subterms-of-left-hand-sides.md), each time with a new constant, as long as some left-hand side has a proper subterm that is ground and not a constant; then apply step b) of [Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination](replacing-ground-subterms-of-right-hand-sides.md), each time with a new constant, as long as some right-hand side has such a proper subterm. Every step, a) or b), decreases the total number of positions at depth greater than $1$ in the left-hand and right-hand sides of the rules, positions and depth being as on [Shallow term rewriting system](shallow-term-rewriting-system.md), so both phases stop after finitely many steps, and they end with a [flat term rewriting system](flat-term-rewriting-system.md) (Barguñó, Godoy, Huntingford and Tiwari, Section 3, pp. 5–6).

## Remarks

In the source the two phases prepare its proofs: a left-shallow $R$ may be taken to be left-flat, because repeated use of step a) makes it so (p. 5), and all rules may be taken to be right-flat, because repeated use of step b) makes them so (p. 6). That each step decreases the number of positions counted above is also said there (p. 6).

The source's claims beyond the statement above. Each step also makes the system larger by at most two constants. From this the source concludes that the process ends in linear time and that the flat system it reaches is larger than the shallow one by at most a constant factor (p. 6).

## Depends on

- [Shallow term rewriting system](shallow-term-rewriting-system.md)
- [Flat term rewriting system](flat-term-rewriting-system.md)
- [Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination](replacing-ground-subterms-of-left-hand-sides.md)
- [Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination](replacing-ground-subterms-of-right-hand-sides.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 3, pp. 5–6 (steps a) and b), and the paragraph after step b) on the decrease, the running time and the size of the result).
