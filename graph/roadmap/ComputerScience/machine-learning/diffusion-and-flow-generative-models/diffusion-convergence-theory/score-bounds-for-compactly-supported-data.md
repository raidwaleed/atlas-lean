# Score and Hessian bounds along the forward process for compactly supported data

Let $d\ge1$, let $K\subset\mathbb R^d$ be a nonempty compact set with diameter $D$ and radius $R=\max_{y\in K}\|y\|$, and let $q$ be a Borel probability measure with $q(K)=1$. For $t>0$ put $\sigma_t^2=1-e^{-2t}$ and let $q_t$ be the [forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md), the law of $e^{-t}X_0+\sigma_tZ$ with $X_0\sim q$ and $Z\sim\mathcal N(0,I_d)$ independent. For $x\in\mathbb R^d$ let $\pi_{t,x}$ be the probability measure on $K$ with density proportional to $y\mapsto\exp(-\|x-e^{-t}y\|^2/(2\sigma_t^2))$ relative to $q$, with mean $\mu_{t,x}$ and covariance matrix $\Sigma_{t,x}$.

Then $q_t$ has a strictly positive smooth density, also denoted $q_t$, and for all $t>0$ and $x\in\mathbb R^d$:

1. $\nabla\log q_t(x)=-\dfrac{x-e^{-t}\mu_{t,x}}{\sigma_t^2}$, and hence $\|\nabla\log q_t(x)\|\le\dfrac{\|x\|+e^{-t}R}{\sigma_t^2}$;
2. $\nabla^2\log q_t(x)=-\dfrac1{\sigma_t^2}I_d+\dfrac{e^{-2t}}{\sigma_t^4}\,\Sigma_{t,x}$, where $0\preceq\Sigma_{t,x}\preceq\dfrac{D^2}4I_d$; hence $\nabla\log q_t$ is Lipschitz on $\mathbb R^d$ with constant $\dfrac1{\sigma_t^2}+\dfrac{e^{-2t}D^2}{4\sigma_t^4}$.

For $0<t\le1$ one has $\sigma_t^2\ge(1-e^{-2})\,t$, so these bounds are of order $(\|x\|+R)/t$ and $1/t+D^2/t^2$ as $t\downarrow0$.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Mean vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/mean-vector.md)
- [Covariance matrix](../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix.md)
- [Diameter of a set](../../../../Analysis/fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/metric-diameter.md)
- [A gradient at a point in a Hilbert space](../../../../Analysis/real-functions/multivariable-calculus/a-gradient-represents-the-derivative-by-an-inner/a-gradient-at-a-point-in-a-hilbert-space.md)
- [Hessian matrix](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Comparing matrices by a positive semidefinite difference](../../../../LinearAlgebra/positive-definite-matrices/the-l-wner-order-on-matrices/comparing-matrices-by-a-positive-semidefinite-di.md)
- [Standard Gaussian density function](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-pdfreal.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Multivariate Tweedie formula for general priors](../score-matching-and-tweedie/multivariate-tweedie-score-denoiser-identity.md)
- [Popoviciu's inequality for random variables](../../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/popoviciu-inequality-for-random-variables.md)
- [Log-derivatives of a heat evolution as tilted moments](../../../../Analysis/partial-differential-equations/parabolic-equations/heat-semigroup-and-restart/log-derivatives-of-a-heat-evolution-as-tilted-moments.md)
- [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md)
- [Variance of a real random variable](../../../../Probability/moments/variances-and-covariances/variance-of-a-real-random-variable.md)
- [The covariance matrix is positive semidefinite](../../../../Probability/moments/variances-and-covariances/covariance-matrices/pos-semidef-covariance-matrix.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)
- [Hessian entries as second Fréchet derivatives](../../../../Analysis/real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-eq-fderiv-fderiv.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Strict convexity of the exponential](../../../../Analysis/convex-analysis-and-variations/convex-functions/convexity-of-powers-exponentials-and-logarithms/strict-convexity-of-the-exponential.md)
- [Exponential at zero, restricted to real arguments](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/value-of-the-complex-exponential-at-zero.md)
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [The real exponential function is strictly positive](../../../../Biology/biochemistry/molecular-foundations/two-state-unfolding-model/equilibrium-constant-pos.md)
- [Derivative of the real exponential](../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)

## Expansion

Apply the tilted-moment identities to the law of $e^{-t}X_0$ with $s=2kt=\sigma_t^2$. The tilted law is the image of $\pi_{t,x}$ under $y\mapsto e^{-t}y$. Its mean is $e^{-t}\mu_{t,x}$ and its covariance is $e^{-2t}\Sigma_{t,x}$, so

$$
\nabla^2\log q_t(x)=-\frac{I_d}{\sigma_t^2}+\frac{e^{-2t}}{\sigma_t^4}\Sigma_{t,x}.
$$

Bound the posterior variance along each unit direction using the width of the projection of $K$, then apply the real mean value theorem along line segments.

Find the locators of the corresponding bounds in De Bortoli's paper and compare the constants. The listed prerequisites and differentiation under the integral sign suffice for the proof.

## Sources

- V. De Bortoli, *Convergence of denoising diffusion models under the manifold hypothesis*, Transactions on Machine Learning Research (2022), Section 3, <https://openreview.net/forum?id=MhK5aXo3gB> (not read; unverified), for the question of the behaviour of the score near time zero.
- The identities and bounds in this form are derived here.
