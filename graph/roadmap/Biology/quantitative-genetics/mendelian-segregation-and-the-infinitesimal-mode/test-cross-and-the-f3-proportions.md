# Test cross and Mendel's F3 proportions

In a test cross, an organism with the dominant phenotype is crossed with a homozygous recessive organism. If the dominant organism is homozygous, all offspring are heterozygous and show the dominant trait. If it is heterozygous, each offspring is a heterozygote or a recessive homozygote with probability $1/2$ each, when segregation is fair and independent. Among F2 plants showing the dominant trait, the same model gives probability $1/3$ of breeding true and $2/3$ of segregating with probabilities $3/4$ and $1/4$. The source states these as the ratios $1:1$, $1:2$ and $3:1$; a finite family need not show them exactly.

**Setting.** One gene with complete dominance. The test-cross parent is homozygous recessive for the same characteristic. A heterozygous parent transmits each of its two alleles with probability $1/2$, independently for each gamete.

**Statement.**

1. Homozygous dominant parent: all F1 offspring are heterozygotes expressing the dominant trait.
2. Heterozygous dominant parent: each F1 offspring is a heterozygote with probability $1/2$ and a recessive homozygote with probability $1/2$, the ratio $1:1$ of the source.
3. Mendel's F3 cross: self-crossing the F2 plants with green seeds gave only green seeds ($yy$). An F2 plant from $Yy\times Yy$ with yellow seeds is $YY$ with probability $1/3$, and self-crossing it gives only yellow seeds. It is $Yy$ with probability $2/3$, and each offspring of its self-cross is then yellow with probability $3/4$ and green with probability $1/4$. The source states this as one third breeding true and two thirds segregating 3 yellow : 1 green.
4. The source's exercise crosses a wrinkled ($rr$) pea plant with a round plant of unknown genotype, obtains three plants all with round peas, and asks whether this tells the genotype of the round parent and, if it is heterozygous, the probability that a random sample of 3 progeny peas will all be round.

## Context

The test cross is still used by plant and animal breeders. The source notes that it further validates Mendel's postulate that pairs of unit factors segregate equally.

The [Mendelian offspring law at one locus](mendel-law.md) in this folder is the probability law of an offspring's allele count at one biallelic locus given the parents' counts.

## Depends on

## Proof depends on


- [A recessive tester reveals the transmitted allele](recessive-tester-reveals-transmitted-allele.md)
- [Genotype proportions among yellow F2 pea offspring](genotype-proportions-among-yellow-f2-peas.md)

## Expansion

The test-cross lemma reduces the two cases in Figure 12.5 to which allele the round parent transmits. The conditional genotype lemma gives the probabilities of the two genotypes among yellow F2 offspring; the paragraph on Mendel's F3 cross identifies those genotypes with the true-breeding and segregating families. The exercise after Figure 12.5 still needs a sample-level probability calculation and an explanation of what three round progeny establish about the parent's genotype.

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, 2018, Section 12.2, "Characteristics and Traits", the paragraph on Mendel's F3 cross and the section "The Test Cross Distinguishes the Dominant Phenotype" (Figure 12.5 and the exercise that follows it), <https://openstax.org/books/biology-2e/pages/12-2-characteristics-and-traits>.
