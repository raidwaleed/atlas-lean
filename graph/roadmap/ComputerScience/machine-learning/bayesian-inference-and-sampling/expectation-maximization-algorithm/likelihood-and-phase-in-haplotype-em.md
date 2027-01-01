# Likelihood ascent and phase ambiguity in haplotype EM

Consider the haplotype-frequency update $h'_a=r_a/(2n)$ for $n\ge 1$
independent unrelated diploid individuals at $L\ge 1$ biallelic loci.
Each individual's two haplotypes are independent draws from the same
probability vector $h$ on $\{0,1\}^L$. Their sum gives the unphased
genotype $g_i$, and $r_a$ is the expected sample count of haplotype $a$
given the genotypes at $h$. Assume $P_h(g_i)>0$ for each $i$, allowing
zero haplotype frequencies. Write $\ell(u)=\sum_i\log P_u(g_i)$ when
all the observed genotypes have positive probability under $u$.

Summing over the compatible ordered haplotype pairs
$C(g)=\{(b,c):b+c=g\}$, so that $P_h(g)=\sum_{(b,c)\in C(g)}h_b h_c$,
the update reads

$$
h'_a=\frac1{2n}\sum_{i=1}^n\sum_{(b,c)\in C(g_i)}
 \frac{h_bh_c}{P_h(g_i)}\bigl(\mathbf1_{b=a}+\mathbf1_{c=a}\bigr).
$$

Then $h'$ is a probability vector, every observed genotype still has
positive probability, and $\sum_i\log P_{h'}(g_i)\ge\sum_i\log P_h(g_i)$,
that is, $\ell(h')\ge\ell(h)$.
If each genotype is heterozygous at at most one locus, one step returns
the actual counted haplotype frequencies.
The finite-sample likelihood can have strict nonglobal local maxima,
despite population identifiability.

For the two-locus case, write $A,B$ for allele $1$ at the respective
loci and $a,b$ for allele $0$. Consider this sample of $52$ individuals:

$$
\begin{array}{c|rrrrr}
g &(0,0)&(0,2)&(2,0)&(2,1)&(1,1)\\
\text{count}&3&1&5&3&40
\end{array}
$$

## Depends on

- [Haplotype](../../../../Biology/population-genetics/selection-migration-and-transmission/selection-drives-and-polygenic-adaptation/selection-recombination-equation/haplotype.md)
- [Probability distributions on a finite set](../../../../Probability/not-yet-classified/is-dist.md)
- [Iid Genotype](../../../../Biology/population-genetics/hardy-weinberg-law/iid-genotype.md)
- [Compatible haplotype pairs for an unphased genotype](compatible-haplotype-pairs.md)
- [Probability of an unphased genotype under random mating](unphased-genotype-probability.md)
- [Posterior haplotype counts from unphased genotypes](posterior-haplotype-counts.md)
- [The EM update for haplotype frequencies](haplotype-frequency-m-step.md)
- [Log-likelihood of a latent-variable model](log-lik.md)
- [Strict local maximum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-max.md)
- [Observation](../../../../Biology/population-genetics/conservation-genetics/estimating-squared-linkage-disequilibrium/observation.md)
- [Genotype Prob](../../../../Biology/population-genetics/conservation-genetics/estimating-squared-linkage-disequilibrium/genotype-prob.md)

## Proof depends on

- [EM ascent for nonnegative finite mixtures](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/prod-sum-mul-le-of-surrogate-le.md)
- [Responsibility of a single contributing component](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/responsibility-eq-one.md)

## Proof outline

The posterior phase weights sum to one for each observation, so the
expected chromosome counts sum to $2n$. Any old positive phase weight
assigns positive expected counts to both of its haplotypes. Thus its pair
probability under $h'$ is positive and every observed $P_{h'}(g_i)>0$.

The linked generic ELBO assumes positivity for every latent configuration;
this model has structural zeros and may have zero haplotype frequencies.
Instead restrict Jensen's inequality, for each observation, to the pairs
with positive old posterior weight. On that support,
$\log(P_{h'}(g_i)/P_h(g_i))$ is at least the posterior mean of
$\log(h'_b h'_c/(h_bh_c))$; omitted pairs only increase the new likelihood.
Summing gives the increase in the complete-data objective
$\sum_a r_a\log h_a$, where $r_a$ are the expected chromosome counts.
Its maximum on the simplex is attained at $h'_a=r_a/(2n)$, with zero
count terms read as zero. This proves monotonicity without an invalid
full-support premise. For this argument there is no prerequisite beyond
the explicit finite model and this support-restricted derivation.

For the two-locus sample of $52$ individuals above, write haplotypes in
order $AB,Ab,aB,ab$.
Every EM update has the form
$H(t)=(3+40t,53-40t,42-40t,6+40t)/104$, where
$t=h_{AB}h_{ab}/(h_{AB}h_{ab}+h_{Ab}h_{aB})$.
At a fixed point,
$1600t^3-2520t^2+942t-9=0$.
This cubic has three roots in $(0,1)$, one each in
$(0.009,0.011)$, $(0.58,0.59)$ and $(0.98,0.99)$.
The first and third give respectively
$(0.0326192,0.5058423,0.4000731,0.0614654)$ and
$(0.4058575,0.1326040,0.0268348,0.4347037)$,
with log-likelihoods about $-71.4022253$ and $-79.9946435$.

The lower-likelihood point is a strict local maximum, not merely an
observed stopping point. In coordinates $h_4=1-h_1-h_2-h_3$, the three
leading principal minors of the log-likelihood Hessian there lie in
$(-496,-495)$, $(412093,412094)$ and
$(-1129731752,-1129731751)$, respectively.
These bounds follow by rational root isolation and interval evaluation
of the Hessian of
$3\log h_1+13\log h_2+2\log h_3+6\log h_4
+40\log(h_1h_4+h_2h_3)+43\log2$.
The tangent gradient is zero at the fixed point and Sylvester's criterion
makes the Hessian negative definite. Direct positive rational likelihood
bounds distinguish the two maxima, not just rounded log values.
The phase update is strictly increasing on $[0,1]$; the cubic's signs
show attraction to the first or third root on either side of the middle
root. The starts $(0.01,0.5,0.2,0.29)$ and $(0.45,0.1,0.05,0.4)$ have
phase values $29/1029$ and $36/37$ in the respective basins.

## Expansion

The proof outline above argues each of these points except the third,
which is only stated.

- Show that every observed genotype retains positive probability under $h'$.
- Establish $\ell(h')\ge\ell(h)$ without assuming that every phase has positive weight.
- When each $g_i$ has at most one entry equal to $1$, show that one step returns the actual chromosome counts divided by $2n$.
- For the displayed sample, verify a strict local maximum of $\ell$ on the frequency simplex that is not global.
- Determine the attracting fixed points for the starts $(0.01,0.5,0.2,0.29)$ and $(0.45,0.1,0.05,0.4)$ in haplotype order $AB,Ab,aB,ab$.

## Background

The full positivity hypotheses of the following general bounds need not hold for incompatible pairs or absent haplotypes.

- [The evidence lower bound](elbo-le-log-lik.md)
- [The EM theorem](log-lik-le-of-em-q-le.md)
- [EM iterates have monotone likelihood](log-lik-iterate-monotone.md)

For the distinction between the sample likelihood and identification from population probabilities:

- [Two-locus haplotype frequencies are identified by genotype frequencies](../../../../Biology/population-genetics/linkage-disequilibrium-and-haldane-s-map-functio/two-locus-haplotype-frequencies-are-identified-b.md)

## Sources

- Y. Yang et al., [*Efficiency of single-nucleotide polymorphism haplotype estimation from pooled DNA*](https://pmc.ncbi.nlm.nih.gov/articles/PMC165857/), PNAS 100 (2003), 7225–7230, Methods, EM Algorithm, for the update only ($K=1$).
- Original reference for haplotype estimation: L. Excoffier and M. Slatkin, [*Maximum-likelihood estimation of molecular haplotype frequencies in a diploid population*](https://doi.org/10.1093/oxfordjournals.molbev.a040269), Molecular Biology and Evolution 12 (1995), 921–927 (not read; unverified).
- The two-locus sample is a separate example, not attributed to either paper.
