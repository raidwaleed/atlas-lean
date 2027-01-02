# Self-complementary DNA strands

In a fully paired Watson–Crick DNA duplex, a strand is **self-complementary** if the two strands have identical sequences when each is read from $5'$ to $3'$. Thus for a strand $x=x_1\cdots x_n$ of length $n\ge 2$, the test is membership in the DNA palindromes of length $n$:

$$
x=\mathrm{RC}(x)=\bar x_n\cdots\bar x_1.
$$

Here $\mathrm{RC}$ is the reverse complement and the bar exchanges $A$ with $T$ and $C$ with $G$. The test compares the entire strand with its partner, not just a segment.

## Depends on

- [Watson–Crick complementation](../../../bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/dna-complement.md)
- [Reverse complement of a word](../../../bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/rc-2.md)
- [Palindromes of a given length](../../../bioinformatics/sequencing-and-genome-assembly/bidirected-de-bruijn-graph-construction/palindromes.md)

## Proof depends on

None.

## Sources

- J. Shi, B. Zhang, T. Zheng, T. Zhou, M. Guo, Y. Wang and Y. Dong, “DNA Materials Assembled from One DNA Strand”, *International Journal of Molecular Sciences* 24(9) (2023), 8177, <https://doi.org/10.3390/ijms24098177> (PMC10179628.1, CC BY 4.0), §6.1 (self-complementarity and pairing of copies of a palindromic strand).
- S. Vinga, A. M. Carvalho, A. P. Francisco, L. M. S. Russo and J. S. Almeida, “Pattern matching through Chaos Game Representation: bridging numerical and discrete data structures for biological sequence analysis”, *Algorithms for Molecular Biology* 7 (2012), 10, <https://doi.org/10.1186/1748-7188-7-10> (PMC3402988.1, CC BY 2.0), Results, “Finding palindromes and tandem repeats”, opening paragraph (complemented palindrome).
- D. Tulpan, M. Andronescu and S. Leger, “Free energy estimation of short DNA duplex hybridizations”, *BMC Bioinformatics* 11 (2010), 105, <https://doi.org/10.1186/1471-2105-11-105> (PMC2837027.1, CC BY 2.0), Methods, “The TNN-Triplets-PM Model”, opening paragraph (Watson–Crick pairs and antiparallel strands).
