# Conjugates of one generator by powers of the other freely generate a free subgroup

Sending the $i$-th generator to a word of two letters that records $i$ gives an injective homomorphism of free groups.

**Setting.** A *group alphabet* is a set $\Gamma = \{z_1, \ldots, z_\ell, \overline{z_1}, \ldots, \overline{z_\ell}\}$ in which $\overline{z_i}$ is the formal inverse of $z_i$, and $\Gamma_2 = \{c, d, \overline{c}, \overline{d}\}$ is a *binary group alphabet*, one with two generators. Write $\mathrm{FG}(\Gamma)$ for the free group on $z_1, \ldots, z_\ell$ and $\mathrm{FG}(\Gamma_2)$ for the free group on $c, d$.

**Lemma (Birget and Margolis).** The homomorphism $\alpha : \mathrm{FG}(\Gamma) \to \mathrm{FG}(\Gamma_2)$ determined by

$$\alpha(z_i) = c^i d \overline{c}^{\,i} \quad (1 \le i \le \ell),$$

so that $\alpha(\overline{z_i}) = c^i \overline{d} \, \overline{c}^{\,i}$, is injective. Equivalently, the elements $c^i d \overline{c}^{\,i}$ for $1 \le i \le \ell$ form a free basis of the subgroup of $\mathrm{FG}(\Gamma_2)$ they generate.

## Remarks

Ko, Niskanen and Potapov define $\alpha$ on the letters of $\Gamma$ and extend it to $\mathrm{FG}(\Gamma)$ (Lemma 2, page 132:4). This page states the lemma directly for the induced homomorphism, which is the form they use.

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

- [Reduced-word normal form of an element of a free group](../../../../GroupTheory/free-groups/reduced-words-and-normal-forms/normal-form-for-free-groups.md)

## Sources

- S.-K. Ko, R. Niskanen and I. Potapov, "On the identity problem for the special linear group and the Heisenberg group", in *45th International Colloquium on Automata, Languages, and Programming (ICALP 2018)*, LIPIcs 107, paper 132, 2018, doi:[10.4230/LIPIcs.ICALP.2018.132](https://doi.org/10.4230/LIPIcs.ICALP.2018.132): Lemma 2, page 132:4, which states it citing Birget and Margolis. Read in the published version.
- J.-C. Birget and S. Margolis, "Two-letter group codes that preserve aperiodicity of inverse finite automata", *Semigroup Forum* 76:159–168, 2008, doi:[10.1007/s00233-007-9024-6](https://doi.org/10.1007/s00233-007-9024-6); read in arXiv:math/0701264v1 ([arXiv](https://arxiv.org/abs/math/0701264v1)): Definition 1.1, which makes a group code the image of the generating letters under a map whose extension to the free group is injective, and the proof of Proposition 1.2 on page 2, which records that the elements $a^n b a^{-n}$ with $n \ge 0$ form a Nielsen basis. Restricting that basis to the indices $1 \le i \le \ell$ leaves a Nielsen basis of the subgroup it generates, so the map above is injective.
