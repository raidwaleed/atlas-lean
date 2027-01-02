# Sum and difference change of variables for two copies of torus angles

Let $V$ be a finite set, let $\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$, and give $\mathbb{T}^V$ the uniform probability measure $d\theta$, the product over $v \in V$ of the normalized Lebesgue measures $d\theta_v / 2\pi$. The map

$$
\Phi : \mathbb{T}^V \times \mathbb{T}^V \to \mathbb{T}^V \times \mathbb{T}^V, \qquad \Phi(\varphi, \psi) = (\varphi + \psi,\ \varphi - \psi),
$$

is a surjective continuous group homomorphism. Its kernel consists of the $2^{|V|}$ pairs $(\varphi, \varphi)$ with $\varphi_v \in \{0, \pi\}$ for every $v \in V$. It preserves the product probability measure $d\theta\, d\theta'$: for every Borel function $F : \mathbb{T}^V \times \mathbb{T}^V \to [0, \infty]$, and for every complex-valued $F$ integrable with respect to $d\theta\, d\theta'$,

$$
\int_{\mathbb{T}^V} \int_{\mathbb{T}^V} F(\varphi + \psi,\ \varphi - \psi)\, d\varphi\, d\psi = \int_{\mathbb{T}^V} \int_{\mathbb{T}^V} F(\theta, \theta')\, d\theta\, d\theta'.
$$

For empty $V$ both sides are the value of $F$ at the single point.

## Depends on

None.

## Proof depends on

- [Uniqueness of the volume on a unit torus](../../../MeasureTheory/haar-measure/unit-add-torus-volume/eq-volume-of-is-add-left-invariant.md), applied to the image of $d\varphi\, d\psi$ under $\Phi$ after rescaling each angle by $1/2\pi$; this image is translation invariant because $\Phi$ is a surjective homomorphism

## Expansion

- Credit a published account of the invariance of Haar measure under a surjective continuous homomorphism of compact groups, with an exact locator, or formalize the statement from the linked uniqueness of the volume on a unit torus.

## Sources

- The statement and its proof are derived here.
