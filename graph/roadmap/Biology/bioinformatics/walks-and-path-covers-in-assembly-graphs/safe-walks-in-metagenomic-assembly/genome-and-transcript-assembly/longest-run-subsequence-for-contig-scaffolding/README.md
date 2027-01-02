# Longest run subsequence for contig scaffolding

The Longest Run Subsequence problem models scaffolding of genome assemblies against a related assembly: binned contigs are mapped to contigs of the other assembly, and one looks for a longest subsequence of the resulting string in which each target contig that occurs forms a single run.

In more detail, a contig of one assembly $X$ is split into bins of equal size, and each bin is mapped to a best-matching contig of a related assembly $Y$. Reading the bins in order gives a string $S$ whose symbols are contigs of $Y$. Mapping errors and mutations can scatter one contig of $Y$ over several blocks of $S$. A [longest run subsequence](../../is-longest-run-subseq.md) of $S$ then groups the bins that it keeps into blocks, one for each contig of $Y$ that it contains.

The [decision form of the problem](../../has-run-subseq-of-length.md), an [example](../../example-string-longest-run-subseq.md), a [kernel](../../lrs-kernel-spec.md) and the [NP-hardness of the problem](../../lrs-dec-np-hard-and-fpt.md) are stated in the folder [Safe walks in metagenomic assembly](../../README.md). The article here covers the parameterized and approximation complexity.

- [Parameterized and approximation complexity of longest run subsequence](parameterized-and-approximation-complexity-of-longest-run-subsequence.md)

## Sources

- R. Dondi, F. Sikora, "The longest run subsequence problem: further complexity results", 32nd Annual Symposium on Combinatorial Pattern Matching (CPM 2021); arXiv:2011.08119, <https://doi.org/10.48550/arXiv.2011.08119>. Sections 1 and 2.
