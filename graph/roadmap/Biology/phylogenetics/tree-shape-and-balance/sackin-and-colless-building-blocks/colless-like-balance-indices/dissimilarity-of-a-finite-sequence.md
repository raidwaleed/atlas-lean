# Dissimilarity of a finite sequence

A *dissimilarity* is a real-valued function $D$ on the finite sequences of real numbers with the following properties. Its value at the empty sequence plays no role.

- For every non-empty sequence, $D(x_1, \dots, x_k) \ge 0$.
- $D$ is invariant under permuting the entries: $D(x_1, \dots, x_k) = D(x_{\sigma(1)}, \dots, x_{\sigma(k)})$ for every sequence and every permutation $\sigma$ of $\{1, \dots, k\}$.
- $D$ vanishes exactly on constant sequences: for every non-empty sequence, $D(x_1, \dots, x_k) = 0$ if and only if $x_1 = \dots = x_k$.

See [Mean deviation from the median, sample variance and sample standard deviation as dissimilarities](three-dissimilarities.md).

## Sources

- A. Mir, L. Rotger and F. Rosselló, "Sound Colless-like balance indices for multifurcating trees", *PLoS ONE* 13(9) (2018) e0203401, Methods, Definition 4, Propositions 6–8, Definition 9, Lemma 10 and Propositions 16–17. <https://doi.org/10.1371/journal.pone.0203401> (PMC6155497)
