# Separatrix criterion for large-amplitude oscillations near a singular Hopf bifurcation

**Ecological model.** One prey $x$ and two competing predators $y,z$ with slow predator dynamics ($0<\zeta\ll1$), in slow time $s$:

$$\zeta\dot x=x\Big(1-x-\frac{y}{\beta_1+x}-\frac{z}{\beta_2+x}\Big),\quad \dot y=y\Big(\frac{x}{\beta_1+x}-c-\alpha_{12}z\Big),\quad \dot z=z\Big(\frac{x}{\beta_2+x}-d-\alpha_{21}y-hz\Big),$$

with $0<\beta_1,\beta_2,c,d,\alpha_{12},\alpha_{21}<1$ and intraspecific predator competition $h>0$ as bifurcation parameter. Near a folded saddle-node of type II, where the coexistence equilibrium crosses the fold curve of the nontrivial prey-nullcline surface (where the fast prey equation loses normal hyperbolicity), a singular Hopf bifurcation produces long chaotic mixed-mode transients that end either in a large excursion or on a stable periodic orbit, with indistinguishable local time series.

**Normal form.** Under non-degeneracy conditions (P1)–(P6) at the type II folded saddle-node point, with $\delta=\sqrt\zeta/\omega=O(\sqrt\zeta)$ and $\tau=s/\delta$, the system is locally equivalent to

$$u'=v+\tfrac12u^2+\delta\big(\alpha u+F_{13}uw+\tfrac16F_{111}u^3\big)+O(\delta^2),\quad v'=-u+O(\delta^2),\quad w'=\delta\big(H_3w+\tfrac12H_{11}u^2\big)+O(\delta^2),$$

where $\alpha=\alpha(h)$ unfolds the Hopf bifurcation and $F_{13},F_{111},H_3,H_{11}$ are explicit in the model parameters. Freezing the slow variable $w=\lambda$ gives the planar fast system $u'=\delta(\alpha+F_{13}\lambda)u+v+\tfrac12u^2+\tfrac{\delta}{6}F_{111}u^3$, $v'=-u$, with a Hopf bifurcation at $\lambda_H(\alpha)=-\alpha/F_{13}+O(\delta)$, supercritical when $F_{111}<0$.

**Type I and Type II oscillations.** A planar orbit starting at $(0,v_\lambda)$, $v_\lambda>0$, is a graph $v=q(u)$ until $u'$ first vanishes, at some $u=U>0$; the graph over $[0,U]$ is its *first arc*. It is continuous on $[0,U]$, but $q'(u)\to-\infty$ as $u\to U$, so the slope is tested before the turn. The orbit is *Type I* (small-amplitude) if $q'$ is monotone on $[0,U)$ and *Type II* (large-amplitude) if $q'$ has two local extrema in $(0,U)$.

**Critical threshold.** The source's display (15) takes the supremum of all heights $v_\lambda>0$ with $q''<0$ on the first arc. That set need not be bounded: if $\delta>0$, $F_{111}<0$ and, for given real $\alpha,F_{13},\lambda$, the orbit from every height $v_\lambda>0$ has a first arc, then the heights with $q''<0$ on the interior of the first arc have no upper bound, so (15) gives no real threshold. The threshold is therefore defined locally here. Let $A_\alpha(\lambda)$ be the set of all $v>0$ such that every height in $(0,v]$ has a first arc with $q''<0$ on its interior. The results below use the hypothesis

**(T)** $A_\alpha(\lambda)$ is nonempty and bounded above, the orbit from $(0,\sup A_\alpha(\lambda))$ has a first arc, and for some $\varepsilon>0$ every orbit from a height $v_\lambda$ with $\sup A_\alpha(\lambda)<v_\lambda<\sup A_\alpha(\lambda)+\varepsilon$ is Type II.

Where (T) holds, the *critical threshold* is the positive real number

$$v^\star_\alpha(\lambda)=\sup A_\alpha(\lambda),$$

and the orbit from $(0,v^\star_\alpha(\lambda))$ is the separatrix $S_{\alpha,\lambda}$ between the two types near this height: orbits from lower heights are Type I, and orbits from heights just above it are Type II. It separates the types only locally in the starting height and does not divide all heights into two types: far above it $q'$ can be monotone again.

**Planar lemmas for the local threshold.** The source states the next two lemmas for the threshold in (15). For the local threshold they are derived here, from the sign of $q''$ at $u^*_0$ on the first arcs that reach it.

**Lemmas.** Assume $F_{13}>0$, $F_{111}<0$, $\alpha>0$, $\lambda_H(\alpha)<\lambda\le0$ and $\delta>0$ small, and restrict to those $(\alpha,\lambda)$ at which (T) holds. Then (i) $S_{\alpha,\lambda}$ is tangent to the inflection curve $g(u,v,\lambda)=0$ at $u^*_0=-1/(\delta F_{111})$; (ii) $v^\star_\alpha(\lambda)$ decreases monotonically in $\lambda$ (and in $\alpha$).

**Type II oscillation in three dimensions (the source's Section 3.3.4).** Let $f_{\lambda,\delta}(u)=\big(\delta(\alpha+F_{13}\lambda)+\tfrac u2+\tfrac\delta6F_{111}u^2\big)u$, so that the planar fast system reads $u'=v+f_{\lambda,\delta}(u)$, $v'=-u$; let $v_-^{\lambda}(u)=\tfrac12\Big(-2f_{\lambda,\delta}(u)+uf'_{\lambda,\delta}(u)-\sqrt{u^2\big(f'_{\lambda,\delta}(u)^2-4\big)}\Big)$ (a branch of the inflection curve $g=0$) and let $u^{\lambda}_1,u^{\lambda}_2$ be the roots of $f'_{\lambda,\delta}(u)=2$. Set

$$\mathcal G=\big\{(u,v_-^{\lambda}(u),\lambda):u^{\lambda}_1\le u\le u^{\lambda}_2,\ \lambda_H(\alpha)\le\lambda<0\big\},\qquad \Omega(\alpha)=\big\{(a,b,c)\in\mathbb R^3:b\le1-a^2/2,\ c\in[\lambda_H(\alpha),0]\big\}.$$

A trajectory $\gamma$ of the three-dimensional normal form with $0<|u(0)|,|v(0)|\ll1$ and $\lambda_c(\alpha)<w(0)<0$ makes a *Type II oscillation* if it exits $\Omega(\alpha)$ and crosses $\mathcal G$ with $\partial\gamma/\partial\mathbf n>0$, where $\mathbf n$ is the outward normal vector to $\mathcal G$. Outward is read here as the side $v>v_-^{\lambda}(u)$, so the crossing enters that side; close to $\mathcal G$, for $u^{\lambda}_1<u<u^{\lambda}_2$, the frozen planar orbits have $q''>0$ there.

**Question on transferring the early-warning criterion.** The following three-dimensional criterion is the source's proposal, its Theorem 3.3, with the local threshold of this page substituted. It is not asserted here that it holds for this threshold.

Assume $F_{13}>0$, $F_{111}<0$, $H_3<0$, $H_{11}<0$. Let $\alpha\in(\alpha_c,\alpha_s]$, let $\delta>0$ be sufficiently small, and let (T) hold at each $\lambda\in[\lambda_c(\alpha),0]$. The question is whether a solution with $0<|u(0)|,|v(0)|\ll1$ and $\lambda_c(\alpha)<w(0)<0$ makes a Type II (large-amplitude) oscillation **if and only if** at some time $\tau^+>0$ it crosses the half-plane $\{u=0\}$ with

$$v(\tau^+)>v^\star_\alpha\big(w(\tau^+)\big)\quad\text{and}\quad \lambda_c(\alpha)<w(\tau^+)\le0.$$

The question has two versions. One is about the polynomial system that remains when the $O(\delta^2)$ terms of the normal form are dropped. The other is about the normal form with these terms; it is only a local equivalence, so these terms are not controlled along a whole large excursion.

Here $\lambda_c(\alpha)$ and $\alpha_c$ come from a closed separatrix. The frozen planar system depends on $\alpha$ and $\lambda$ only through $\mu=\alpha+F_{13}\lambda$. The question supposes that, for the given $\delta$, there is exactly one value $\mu_c>0$ of $\mu$ at which the separatrix closes into a periodic orbit of this system; neither its existence nor its uniqueness is claimed here. Then $\alpha_c=\mu_c$ and $\lambda_c(\alpha)=(\mu_c-\alpha)/F_{13}$, which is negative for $\alpha>\alpha_c$. The number $\alpha_s$ bounds the range where the Hopf cycle stays the unique attractor. The source describes $\alpha_c$ as the largest unfolding value for which planar orbits never meet the singular canard $\Gamma^0$. That cannot be meant for all planar orbits, since the orbit from $(0,1)$ starts on $\Gamma^0$ for every $\alpha$, and the two values are not identified here.

## Expansion

At $\delta=0$ the layer problem $u'=v+u^2/2$, $v'=-u$ is integrable with first integral $(u^2+2v-2)e^v=-k$; the level $k=0$ is the singular canard separating closed orbits from orbits that escape. For small $\delta$ the slowly drifting $w$ acts as a moving parameter. Each helical turn of a trajectory crosses $\{u=0\}$. On intervals where $w$ decreases and (T) holds, the frozen threshold increases, by Lemma (ii). This does not by itself prove monotonicity of a three-dimensional return map or either implication of the proposed crossing criterion. The source's idea is that the first return map is monotone while the trajectory descends with Type I turns, and that a large excursion occurs exactly when a crossing height exceeds the threshold at the current slow level. If the criterion holds, it turns the separatrix into a computable early-warning signal of a regime shift, using normal-form variables.

A good expansion has separate pages for the local threshold with the hypothesis (T), for each of the two planar lemmas, and for the question on the three-dimensional criterion.

## Sources

- S. Sadhu, *Analysis of long-term transients and detection of early warning signs of major population changes in a two-timescale ecosystem*, arXiv:2105.09411 (2021), Section 2 (model), Theorem 3.1 (normal form), Section 3.3, Lemma 3.1, Lemma 3.2 and Theorem 3.3. <https://doi.org/10.48550/arXiv.2105.09411> The local threshold, the hypothesis (T) and the lemmas for this threshold are derived here.
- ATLAS, `library/Domains/Biology/PopulationDynamics/SingularHopfSeparatrix.lean`, `not_bddAbove_concaveHeights`, for the heights in (15) without an upper bound.
