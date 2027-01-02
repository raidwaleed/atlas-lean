# Affine reparametrization of integral curves with tangential acceleration

Let $(M,g,\nabla)$ be a [spacetime](spacetime.md), $U\subseteq M$ open, $k$ a smooth vector field on $U$, and $\kappa\colon U\to\mathbb R$ continuous with $\nabla_kk=\kappa k$ on $U$. Let $J\subseteq\mathbb R$ be an open interval containing $0$ and $\gamma\colon J\to U$ an integral curve of $k$: $\gamma'(t)=k(\gamma(t))$ for $t\in J$. Put

$$
\psi(t)=\int_0^t\exp\Bigl(\int_0^r\kappa(\gamma(\rho))\,d\rho\Bigr)dr\qquad(t\in J).
$$

Then $\psi$ is a strictly increasing differentiable bijection of $J$ onto an open interval $J'$. With $\varphi=\psi^{-1}$, the curve $u(s)=\varphi'(s)\,k(\gamma(\varphi(s)))$ is a [geodesic velocity curve](is-geodesic-velocity-curve-on.md) on $J'$ with base curve $\gamma\circ\varphi$. If $\kappa=0$ along $\gamma$, then $\psi$ is the identity and $u=k\circ\gamma$. If $k$ is null along $\gamma$, so is $u$.

## Depends on

- [Spacetime](spacetime.md): the metric, its connection and their compatibility.
- [Geodesic velocity curves](is-geodesic-velocity-curve-on.md): geodesic velocity curves.

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): $\psi'(t)=e^{{c(t)}}$ with $c(t)=\int_0^t\kappa(\gamma(\rho))\,d\rho$, and $c'=\kappa\circ\gamma$, for the continuous integrands; with the chain rule for $\exp$ (Mathlib, `HasDerivAt.exp`), $\psi''=(\kappa\circ\gamma)\psi'$.
- $\psi'>0$ (Mathlib, `Real.exp_pos`), so $\psi$ is strictly increasing (Mathlib, `strictMonoOn_of_deriv_pos`) and continuous, and maps the open interval $J$ onto an open interval $J'$ (plain text).
- [Derivative of the inverse on the target](../../../Analysis/calculus-in-normed-spaces/local-inversion/derivative-of-the-inverse.md): the inverse $\varphi$ of the strictly increasing continuous $\psi$ is strictly increasing and maps the open interval $J'$ onto $J$, hence is continuous (Mathlib, `StrictMonoOn.continuousAt_of_image_mem_nhds`); so $\varphi'(s)=1/\psi'(\varphi(s))$, and then $\varphi''=-\psi''(\varphi)\varphi'/\psi'(\varphi)^2=-\kappa(\gamma(\varphi))\varphi'^2$ (Mathlib, `HasDerivAt.inv`, `HasDerivAt.scomp`).
- [Fréchet derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): $F(t)=g(k(\gamma(t)),W(\gamma(t)))$ has derivative $g(\nabla_kk,W)+g(k,\nabla_kW)=\kappa F+g(k,\nabla_kW)$ at $\gamma(t)$, by the compatibility of the spacetime and the chain rule along $\gamma$; and, by the manifold chain rule (Mathlib, `HasMFDerivAt.comp`), the base curve $\gamma\circ\varphi$ has velocity $\varphi'(s)\,\gamma'(\varphi(s))=u(s)$.
- For a vector field $W$ differentiable along the curve, $g(u,W)=\varphi'\,F(\varphi)$ has derivative $(\varphi''+\kappa\varphi'^2)F(\varphi)+\varphi'^2g(k,\nabla_kW)=g(u,\nabla_uW)$, as $\nabla_{\varphi'k}W=\varphi'\nabla_kW$ (Mathlib, `HasDerivAt.mul`, `HasDerivAt.hasDerivWithinAt`); and $g(u,u)=\varphi'^2g(k,k)$ (plain text).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
