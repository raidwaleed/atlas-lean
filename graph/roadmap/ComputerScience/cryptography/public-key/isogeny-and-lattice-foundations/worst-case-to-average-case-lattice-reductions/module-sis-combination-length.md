# Membership and length of the Module-SIS combination

Consider the Gaussian combining step for Module-SIS with all its input, width and oracle conditions. Write $M$ for its module lattice of dimension $N$, $S$ for the input spanning set and $\|S\|$ for the maximum Euclidean length in $S$. Condition on the oracle returning a valid solution $z$ on the sampled columns.

The combination $h=q^{-1}\sum_{i=1}^m z_i y_i$ of the $m$ Gaussian samples $y_i$ at modulus $q$ belongs to $M$. Its length satisfies

$$
\|h\|\le \frac{\|S\|}{2}
$$

except with probability negligible in $N$, meaning smaller than every inverse polynomial for sufficiently large $N$.

## Expansion

The tail estimate for a module combination of independent Gaussian samples on cosets has a page, listed under Proof depends on, which is still planned, as are the two facts on Gaussians that it uses. It remains to settle these pages and to compare the statement with Lemma 3.11 and its proof in the source.

## Depends on

- [Gaussian combining step for Module-SIS](module-sis-combining-step.md)
- [Negligible advantage](../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Tail of a module combination of independent Gaussians on cosets](tail-of-a-module-combination-of-coset-gaussians.md), for the length
- [Statistical distance of the Module-SIS challenge from uniform](module-sis-challenge-distance.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2.4, Lemma 2.11, pp. 10–11 and §3.2, Lemma 3.11 and its proof, p. 14. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).
