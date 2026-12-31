# Gamete frequencies under parent-of-origin effects on viability

Consider a deterministic model of one autosomal locus with two alleles
$A_1,A_2$ and discrete, nonoverlapping generations. A heterozygote's viability
can depend on which parent supplied $A_1$. Let $p_f,p_m\in[0,1]$ be the
frequencies of $A_1$ in female and male gametes, respectively, and set
$q_s=1-p_s$ for $s\in\{f,m\}$. Gametes unite independently, and offspring
sex is independent of genotype before selection.

Write the maternal allele first. In sex $s$, the ordered genotypes
$A_1A_1,A_1A_2,A_2A_1,A_2A_2$ have constant positive relative viabilities
$w_{s1},u_s,v_s,w_{s3}$, respectively. Within each sex, weight the four
genotype frequencies by these viabilities and normalize to sum to one.
Each survivor contributes equally within its sex and transmits either allele
copy with probability $1/2$, without mutation.

Then the frequencies of $A_1$ in the female and male gametes of the next
generation are $T(p_f,p_m)=(p_f',p_m')$, where, for $s\in\{f,m\}$,

$$H_s=u_s p_f q_m+v_s q_f p_m,\qquad
p_s'=\frac{w_{s1}p_f p_m+H_s/2}{w_{s1}p_f p_m+H_s+w_{s3}q_f q_m}.$$

The denominators are positive on $[0,1]^2$, the map $T$ sends $[0,1]^2$ into
itself, and it fixes $z_0=(0,0)$ and $z_1=(1,1)$.

## Depends on

- [Selection map applied to the four ordered types](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [Law of a random gamete](../../hardy-weinberg-law/gamete.md)

## Proof depends on

- [Random union of a female and a male gamete](../../unequal-allele-frequencies-in-the-sexes-and-x-li/bind-map-prod-mk-apply.md)
- [Gamete law equals the allele frequency](../../hardy-weinberg-law/gamete-apply.md)

## Sources

- The [two-sex boundary theorem](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md), statement, supplies the coordinates and homozygote indices. The [random union law](../../unequal-allele-frequencies-in-the-sexes-and-x-li/bind-map-prod-mk-apply.md) orders genotypes maternal allele first.
- The model allows separate viabilities for the two orders of a heterozygote. Its recurrence is derived here.
