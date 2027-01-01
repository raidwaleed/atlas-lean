# Expected AUC at fixed module size

Let $\mu$ be a posterior probability distribution on a finite set $\Omega$ of outcomes, given the observed vertex weights. In each outcome $\omega$, the active module $S_\omega$ is a nonempty proper subset of the $n$ vertices. Assume that $|S_\omega|=m$ whenever $\mu(\omega)>0$, for a fixed integer $1\le m<n$.

Let $r=(r_1,\ldots,r_n)$ be any permutation of the vertices, best first, and let $p(v)=\Pr_\mu(v\in S_\omega)$ be the posterior membership probability of vertex $v$. Write $\operatorname{AUC}(r,S_\omega)$ for the trapezoidal area under the empirical ROC curve with $S_\omega$ as the positive class and score $1-i$ for vertex $r_i$. Then

$$
\mathbb E_\mu[\operatorname{AUC}(r,S_\omega)]
=1-\frac{\displaystyle\sum_{i=1}^n i\,p(r_i)-m(m+1)/2}{m(n-m)}.
$$

## Proof sketch

Alexeev et al. (Lemma 1, proof in Appendix S1): The AUC is the fraction of (module, non-module) pairs in which the module vertex is ranked higher; if $R$ is the sum of the ranks of the $m$ module vertices, the number of misordered pairs is $R - m(m+1)/2$, so $\mathrm{AUC} = 1 - (R - m(m+1)/2)/(m(n-m))$. Linearity of expectation gives $E[R] = \sum_i i\,p(r_i)$, and by the rearrangement inequality this sum is smallest when larger $p(r_i)$ receive smaller ranks.

## Remarks

The source's claims beyond the statement above.

The probabilities $p(r_i)$ are estimated by Markov chain Monte Carlo over connected subgraphs.

## Sources

- N. Alexeev, J. Isomurodov, V. Sukhov, G. Korotkevich and A. Sergushichev, "Markov chain Monte Carlo for active module identification problem", BMC Bioinformatics 21 (Suppl. 6) (2020) 261, <https://doi.org/10.1186/s12859-020-03572-9>, PMCID PMC7672893. Lemma 1 (proof in Appendix S1).
