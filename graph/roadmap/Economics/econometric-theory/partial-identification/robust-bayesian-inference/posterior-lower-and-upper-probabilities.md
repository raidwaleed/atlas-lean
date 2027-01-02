# Posterior lower and upper probabilities as containment and hitting probabilities

In the setting of [the multiple-prior class](multiple-prior-class.md), with a standard Borel space $(\Theta, \mathfrak{A})$ of structural parameters, let $Y$ be a sample with $0 < \int_\Phi \hat p(Y \mid \phi)\, d\pi_\phi(\phi) < \infty$. Assume:

1. the prior $\pi_\phi$ is a probability measure, absolutely continuous with respect to a $\sigma$-finite measure on $(\Phi, \mathfrak{B})$, with $\pi_\phi(g(\Theta)) = 1$, so that $IS_\theta(\phi)$ and $IS_\eta(\phi)$ are nonempty for $\pi_\phi$-almost every $\phi$;
2. $g$ is measurable and $IS_\theta(\phi)$ is a closed subset of $\Theta$ for $\pi_\phi$-almost every $\phi$;
3. $h$ is measurable and $IS_\eta(\phi) = h(IS_\theta(\phi))$ is a closed subset of $H$ for $\pi_\phi$-almost every $\phi$;
4. there is a set $\Phi_\ast \in \mathfrak{B}$ with $\pi_\phi(\Phi_\ast) = 1$ on which $\mathfrak{B}$ is countably generated and separates the points. With $\Phi_\ast = \Phi$ this holds for every standard Borel space $(\Phi, \mathfrak{B})$ and for every subset $\Phi$ of some $\mathbb{R}^n$ with its Borel sets.

**Theorem.** For every $D \in \mathfrak{D}$,

$$
\pi_{\eta \mid Y *}(D) = \pi_{\phi \mid Y}\bigl(\{\phi : IS_\eta(\phi) \subseteq D\}\bigr), \qquad
\pi^*_{\eta \mid Y}(D) = \pi_{\phi \mid Y}\bigl(\{\phi : IS_\eta(\phi) \cap D \ne \emptyset\}\bigr).
$$

The two sets of $\phi$ on the right need not be in $\mathfrak{B}$. They are measurable for the completion of $\pi_\phi$, and their probabilities are taken in the completion of $\pi_{\phi \mid Y}$.

The source proves its Theorem 1 in its Appendix A along the following route, first for $\eta = \theta$ and a set $A \in \mathfrak{A}$. Assumption 4, the completion in the theorem and in step 1, and the change on a null set in step 3 were added here and not compared with the source.

1. (Lemma A.1, here with the completion in place of $\mathfrak{B}$) $\{\phi : IS_\theta(\phi) \cap A \ne \emptyset\}$ is measurable for the completion of $\pi_\phi$ for every $A \in \mathfrak{A}$, and likewise for $IS_\eta$ and $D \in \mathfrak{D}$, so the probabilities in the theorem are defined.
2. (Lemma A.2) For every $\pi_{\theta \mid \phi} \in \Pi_{\theta \mid \phi}$,

    $$
    \mathbf{1}\{IS_\theta(\phi) \subseteq A\} \le \pi_{\theta \mid \phi}(A)
    $$

    for $\pi_\phi$-almost every $\phi$, because on

    $$
    \Phi_1^A = \{\phi : IS_\theta(\phi) \subseteq A,\ IS_\theta(\phi) \ne \emptyset\}
    $$

    the identified set lies in $A$.

3. (Lemma A.3) The bound is attained: split $g(\Theta)$ into $\Phi_0^A$ (identified set disjoint from $A$), $\Phi_1^A$ and $\Phi_2^A$ (identified set meeting both $A$ and its complement), choose a measurable selection $\xi_A(\phi) \in IS_\theta(\phi) \setminus A$ on $\Phi_2^A$, and replace any member of $\Pi_{\theta \mid \phi}$ by the point mass at $\xi_A(\phi)$ on $\Phi_2^A$. The selection and the new kernel are in general measurable only for the completion of $\pi_\phi$; a change on a $\pi_\phi$-null set makes the kernel a member of $\Pi_{\theta \mid \phi}$.
4. Integrating the attained pointwise lower bound against $\pi_{\phi \mid Y}$ in

    $$
    \pi_{\theta \mid Y}(A) = \int_\Phi \pi_{\theta \mid \phi}(A)\, d\pi_{\phi \mid Y}(\phi)
    $$

    gives the lower probability; the upper probability follows by conjugacy; the case of general $\eta$ follows from

    $$
    \{\phi : IS_\theta(\phi) \subseteq h^{-1}(D)\} = \{\phi : IS_\eta(\phi) \subseteq D\}.
    $$

## Depends on

- [Multiple-prior class of a reduced-form prior](multiple-prior-class.md)
- [Set-identified model with a reduced-form map](set-identified-model.md)
- [Identified sets and point identification](identified-sets-and-point-identification.md)
- [Posterior class of the parameter of interest](posterior-class-of-the-parameter-of-interest.md)
- [Conjugacy of posterior lower and upper probabilities](conjugacy-of-posterior-lower-and-upper-probabilities.md)

## Proof depends on

- [Regular conditional distribution](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md): the conditional priors and the decomposition of the posterior of $\theta$.
- [Borel images and preimages of analytic sets](../../../../MeasureTheory/measures/analytic-and-universal-measurability/borel-images-and-preimages-of-analytic-sets.md): step 1, the parts of these sets in $\Phi_\ast$ as preimages of analytic sets.
- [Analytic sets are universally measurable](../../../../MeasureTheory/measures/analytic-and-universal-measurability/analytic-sets-are-universally-measurable.md): step 1, the completion.
- [Jankov–von Neumann selection theorem](../../../../MeasureTheory/measures/analytic-and-universal-measurability/jankov-von-neumann-selection.md): step 3, the selection.

## Expansion

- Source check: compare assumption 4, the completion and the null sets with the assumptions of the source's Theorem 1 and with its Lemmas A.1 to A.3.

## Sources

- R. Giacomini and T. Kitagawa, "Robust Bayesian inference for set-identified models", *Econometrica* 89(4):1519–1556, 2021, <https://doi.org/10.3982/ECTA16773>: Section 2.3, Assumption 1 and Theorem 1 with footnote 5; Appendix A, Lemmas A.1–A.3 with their proofs and the proof of Theorem 1.
