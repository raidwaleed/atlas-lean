# Binomial coverage-matching weights for phasing aneuploid regions

**Setting.** Let $s_i$ and $s_j$ be SNPs in different haplotype fragments, each with two alleles $a$ and $b$. The allele coverages $c(s_i^a),c(s_i^b)$ and $c(s_j^a),c(s_j^b)$ are the numbers of reads that carry each allele, which are nonnegative integers. For $x,y\in\{a,b\}$ set $p_i^x=c(s_i^x)/(c(s_i^a)+c(s_i^b))$ and $p(s_j^y)=c(s_j^y)/c(s_j)$ with $c(s_j)=c(s_j^a)+c(s_j^b)$. So $p_i^b=1-p_i^a$ if some read covers $s_i$.

**Weights.** The edge between the allele $x$ of $s_i$ and the allele $y$ of $s_j$ has the two components

$$
w_i(s_i^x,s_j^y)=\frac{-1}{p(s_j^y)\log p_i^x},\qquad w_j(s_i^x,s_j^y)=\frac{-1}{p_i^x\log p(s_j^y)},
$$

the second with the roles of $s_i$ and $s_j$ exchanged, and the weight $w=w_i+w_j$. The edges with $x=y$ belong to the relative phase "$aa|bb$" (allele $a$ of $s_i$ on the same homolog as allele $a$ of $s_j$), and the cross edges with $x\ne y$ to "$ab|ba$". The four weights are normalized to sum to $1$: each is divided by the sum of the four, which gives the weights $v(s_i^x,s_j^y)$.

**Decision rule.** Let $W_{\rm cis}=v(s_i^a,s_j^a)+v(s_i^b,s_j^b)$ and $W_{\rm trans}=v(s_i^a,s_j^b)+v(s_i^b,s_j^a)$, and let $\tau$ be a real threshold. The four edges between $s_i$ and $s_j$ are retained, with the weights $v$, if and only if $\min(W_{\rm cis},W_{\rm trans})/\max(W_{\rm cis},W_{\rm trans})\le\tau$; otherwise all four are removed.

**Zero counts.** If all four coverages are positive, then all logarithms are negative, all weights are positive, and the four $v$ sum to $1$. For the other cases the definition uses the conventions $x/0=0$ and $\log0=0$. Then both proportions of a SNP without reads are $0$; the component $w_i(s_i^x,s_j^y)$ is $0$ if $p_i^x$ is $0$ or $1$ or if $p(s_j^y)=0$, and $w_j(s_i^x,s_j^y)$ is $0$ if $p(s_j^y)$ is $0$ or $1$ or if $p_i^x=0$; if all four weights are $0$, then so are the $v$ and the quotient in the decision rule.

## Remarks

In an aneuploid region the two homologs have different copy numbers, so reads covering a heterozygous SNP split unevenly between its alleles, and alleles on the same homolog show similar coverage proportions.

Under the relative phase "$aa|bb$", $c(s_j^a)$ is binomial with $N=c(s_j)$ trials and success probability $p_i^a$, giving log-likelihood

$$
\ell(aa|bb)=c(s_j^a)\log p_i^a+c(s_j^b)\log p_i^b
$$

up to the term $\log\binom{N}{c(s_j^a)}$, which does not depend on $p_i^a$; this and the normalization are proved on the page on the [log-likelihood and the normalization of the weights](edge-weights-spec.md). After normalizing by $c(s_j)$, its two terms are $p(s_j^a)\log p_i^a$ and $p(s_j^b)\log p_i^b$, and the edge components $w_i(s_i^a,s_j^a)$ and $w_i(s_i^b,s_j^b)$ are their negated reciprocals.

The original pipeline uses the threshold 0.4. Phasing the resulting coverage matching graph is a minimum multiple s-t cut.

Each normalized term is negative, so its negated reciprocal is a positive weight. Normalizing by total coverage removes locus-level biases of Hi-C coverage (GC content, mappability, restriction-site density), leaving only the allelic ratio. In balanced regions ($p\approx 1/2$) both phases receive similar weight and the ambiguity filter drops the edges, which is why such regions need linkage-disequilibrium information instead. A related coverage-ratio scan corrects switch errors inside fragments, using prefix and suffix counts of SNPs whose coverage favors each haplotype.

## Sources

- Pan W, Gong D, Sun D, Luo H. HiCancer: accurate and complete cancer genome phasing with Hi-C reads. *Scientific Reports* 11 (2021) 6609. <https://doi.org/10.1038/s41598-021-86104-6>. PMCID: PMC7987978. Methods, Step 3 (switching error correction; assembly of haplotype fragments and gap filling).
