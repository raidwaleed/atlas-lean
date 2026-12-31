# An explicit constant for haplotype frequencies at two biallelic loci

Take two loci with the alleles $A,a$ and $B,b$, the four haplotypes $AB$, $Ab$, $aB$, $ab$, and the genotype frequencies $G_h$ of a probability vector $h$ on them, as on the page on [haplotype frequencies from genotype frequencies](haplotype-frequencies-from-genotypes-at-several-loci.md). For all probability vectors $h$ and $h'$ on the four haplotypes

$$
\sum_x|h_x-h'_x|\le 12\sum_g|G_h(g)-G_{h'}(g)| ,
$$

where $g$ runs over the nine genotypes. So assertion 2 of that page holds with $c=12$ for two biallelic loci. The value $12$ is not claimed to be the best possible.

## Depends on

- [Haplotype frequencies at several loci from genotype frequencies](haplotype-frequencies-from-genotypes-at-several-loci.md), for the genotype frequencies $G_h$

## Proof depends on

None.

## Expansion

Find the best constant, or a place in the literature for a bound of this kind, and cite it with an exact locator.

## Sources

- The statement and its proof are derived here.
