# Screen expansion of a null geodesic congruence

Let $k$ be a smooth nowhere-zero null vector field on an open set in a smooth spacetime $(M,g)$ of dimension $n\ge 3$ with Levi-Civita connection $\nabla$. At each point put $L(v)=\nabla_v k$. The **screen**

$$
E_k=k^\perp/\mathbb R k,\qquad h([v],[w])=g(v,w)
$$

is a Euclidean space of dimension $m=n-2$. The rule $B_k[v]=[L(v)]$ on $E_k$ defines an endomorphism exactly when $\nabla_k k$ is proportional to $k$.

Suppose $\nabla_k k=\kappa k$ throughout the open set. The integral curves of $k$ form a null geodesic congruence, affinely parametrized when $\kappa=0$. Its **expansion** $\theta_k=\operatorname{tr} B_k$ satisfies

$$
\theta_k=\operatorname{tr} L-\kappa
        =\sum_{i=1}^{m} g(\nabla_{e_i}k,e_i)
$$

for every orthonormal basis $(e_i)$ of any spacelike $m$-plane in $k^\perp$. When $n=4$ and $k$ is normal to a spacelike immersed surface, this value is the expansion on every orthonormal pair for the induced metric.

For any smooth nowhere-zero real function $f$, the field $fk$ has the same screen and

$$
\kappa_{fk}=f\kappa+df(k),\qquad B_{fk}=f B_k,\qquad \theta_{fk}=f\theta_k,
$$

where $\nabla_{fk}(fk)=\kappa_{fk}(fk)$.

## Depends on

- [Spacetime and its metric connection](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Null tangent vectors](../lorentzian-geometry-and-causal-structure/is-null.md)
- [Spacelike immersions](is-spacelike-immersion.md)
- [Normal vectors](is-normal-at.md)
- [Orthonormal pairs for the induced metric](is-induced-orthonormal-pair.md)
- [Expansion on a pair of tangent vectors](expansion-on-pair.md)

## Proof depends on

- [A null pair through a null vector](../lorentzian-geometry-and-causal-structure/null-pair-through-a-null-vector.md): $k^\perp=\mathbb Rk\oplus W$ with $W$ positive definite of dimension $m=n-2$, so the screen is Euclidean of dimension $m$ and $W\to E_k$ is an isometry.
- [Nondegeneracy of a Lorentzian metric](../lorentzian-geometry-and-causal-structure/nondegenerate.md): the null pair above; and $\kappa$ is smooth: the time orientation $T$ is a smooth field with $g(T,T)<0$, and $g(k,T)\ne0$ everywhere, since otherwise $g\le0$ on the plane spanned by $T$ and the null $k$, against the signature, so $\kappa=g(\nabla_kk,T)/g(k,T)$ is a quotient of smooth functions with nonvanishing denominator.
- [Descent of a bilinear pairing to quotients](../../../LinearAlgebra/bilinear-and-quadratic-forms/descending-a-pairing-to-two-quotient-modules/pairings-that-vanish-on-discarded-directions.md): $g(k,k^\perp)=0$, so $g$ on $k^\perp$ descends to $h$ on $k^\perp/\mathbb Rk$.
- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md): metric compatibility gives $g(\nabla_vk,k)=\tfrac12v(g(k,k))=0$, so $L$ maps $T_xM$ into $k^\perp$.
- [Trace additivity over an invariant subspace](../../../LinearAlgebra/linear-maps-and-duality/trace-on-invariant-subspaces/trace-eq-trace-restrict-add-trace-map-q.md): for the invariant flag $\mathbb Rk\subseteq k^\perp\subseteq T_xM$, $\operatorname{tr}L=\operatorname{tr}(L|_{k^\perp})+0$, as the induced map on $T_xM/k^\perp$ is zero (Mathlib, `map_zero`), and $\operatorname{tr}(L|_{k^\perp})=\kappa+\operatorname{tr}B_k$, as $L$ acts on the line $\mathbb Rk$ as $\kappa$ times the identity, of trace $\kappa\dim\mathbb Rk=\kappa$ (Mathlib, `LinearMap.trace_one`, `map_smul`).
- A spacelike $m$-plane $\Pi\subseteq k^\perp$ meets $\mathbb Rk$ only in $0$, so $\Pi\to E_k$ is an isometric isomorphism, and the trace in an orthonormal basis is $\sum_ih(B_k[e_i],[e_i])=\sum_ig(\nabla_{e_i}k,e_i)$ (Mathlib, `LinearMap.trace_eq_sum_inner`).
- [Expansion on a pair of tangent vectors](expansion-on-pair.md): for $n=4$ and $k$ normal to a spacelike immersed surface, the tangent plane is a spacelike $2$-plane in $k^\perp$, and the expansion on an orthonormal pair is the same sum.
- [Leibniz rule for a covariant derivative](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md): $\nabla_v(fk)=df(v)k+f\nabla_vk$ and $\nabla_{fk}=f\nabla_k$, which give $\kappa_{fk}=f\kappa+df(k)$ and $B_{fk}=fB_k$, and the trace is linear, so $\theta_{fk}=\operatorname{tr}(fB_k)=f\theta_k$ (Mathlib, `map_smul`).
- [Affine reparametrization of integral curves with tangential acceleration](../lorentzian-geometry-and-causal-structure/affine-reparametrization-of-integral-curves-with-tangential-acceleration.md): each integral curve of $k$ is reparametrized to a null geodesic, and is itself one when $\kappa=0$. The spacetime is modelled on the vector space $E$ itself, so it has no boundary and every point is interior; through each point there is a local integral curve of the smooth field $k$, unique near its initial time (Mathlib, `exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless`, `isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless`).

## Expansion

- Formalize the statement, derived here.

## Sources

- ATLAS, `Lorentzian.Spacetime` and `Lorentzian.Spacetime.IsNull`, for the metric, connection and null-vector conventions; `Lorentzian.Spacetime.expansionOnPair` for the surface trace convention. The screen criterion and transformation laws are derived here.
