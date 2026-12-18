# Possible gametes from random chromosome alignment in meiosis

When a diploid organism with $n$ homologous chromosome pairs undergoes meiosis I, each pair is assumed to align independently in either of two orientations. Without recombination, $2^n$ distinct paternal–maternal chromosome combinations are then possible for a gamete, and each gamete has one of them. In humans ($n = 23$), independent alignment by itself allows $2^{23} = 8{,}388{,}608$ distinct chromosome combinations.

**Setting.** A diploid organism with $n$ homologous chromosome pairs, labelled $1, \dots, n$, each consisting of one maternally inherited and one paternally inherited chromosome. So $n$ is the haploid number, and each pair stands for one binary choice. Recombination (crossing over) is ignored. A paternal–maternal chromosome combination says for each pair whether a gamete receives its maternal or its paternal chromosome.

**Statement.**

1. The model assumes that during metaphase I each homologous pair (tetrad) adopts one of two orientations independently of all other pairs, so that every choice of orientations is possible. The orientation decides which pole receives the maternal chromosome and which receives the paternal chromosome.
2. Because each of the $n$ pairs makes an independent binary choice, the number of distinct paternal–maternal chromosome combinations a gamete can inherit from independent alignment alone is $2^n$. This counts what is possible for one gamete over all orientations of the pairs, not the products of one meiosis.
3. Taking $n = 23$ for humans gives $2^{23} = 8{,}388{,}608$ (over eight million) distinct gamete combinations before accounting for crossing over.

## Depends on

This node has no prerequisites.

## Proof depends on

None beyond the statement prerequisites.

## Context

The [Mendelian offspring law at one locus](mendel-law.md) in this folder gives the allele-count distribution at a single biallelic locus from the parental genotypes.

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, 2018, Section 11.1, "The Process of Meiosis", the passage on random alignment at the metaphase plate (Figure 11.5).
- B. Alberts, A. Johnson, J. Lewis, M. Raff, K. Roberts and P. Walter, *Molecular Biology of the Cell*, 4th ed., Garland Science, 2002, Chapter 20, section on meiosis, <https://www.ncbi.nlm.nih.gov/sites/books/NBK26840/>: independent assortment of the chromosome pairs, which alone allows $2^n$ combinations for haploid number $n$ and about 8.4 million for humans (subsection on genetic reassortment by crossing over, second paragraph, and caption of Figure 20-8A); 22 pairs of autosomes and two sex chromosomes in humans (subsection on genetic maps, first paragraph).
