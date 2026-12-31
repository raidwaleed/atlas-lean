/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.HomDensity
import Batteries.Util.ProofWanted

/-!
# Bollobás's piecewise-linear bound for triangle density

For a finite simple graph with at least one vertex, let `x = t(K₂, G)` and `y = t(K₃, G)` be its
edge and triangle homomorphism densities. On each interval `1 - 1/t ≤ x ≤ 1 - 1/(t + 1)`, with
`t ≥ 1` an integer, `y` is at least the chord of `x ↦ 2x² - x` between the two endpoints.

## References

* B. Bollobás, *Relations between sets of complete subgraphs*, Proceedings of the Fifth British
  Combinatorial Conference, Congressus Numerantium XV (1976), 79–84.
* H. Hatami and S. Norine, *Undecidability of linear inequalities in graph homomorphism
  densities*, J. Amer. Math. Soc. 24 (2011), 547–565,
  <https://doi.org/10.1090/S0894-0347-2010-00687-X>.
-/

public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimits

/-- **Bollobás's piecewise-linear bound for triangle density.** Let $G$ be a simple graph on a
finite nonempty vertex set $V$, and let $x = t(K_2, G)$ and $y = t(K_3, G)$ be its edge and
triangle homomorphism densities: the probabilities that a uniformly random map from the vertices
of the complete graph $K_2$, respectively $K_3$, to $V$ is a homomorphism into $G$. Let $t \ge 1$
be an integer with
$$1 - \frac{1}{t} \le x \le 1 - \frac{1}{t + 1}.$$
Then
$$y \ge \frac{3t^2 - t - 2}{t(t + 1)}\, x - \frac{2(t - 1)}{t + 1}.$$
The right-hand side is the straight line through the points $(s, 2s^2 - s)$ at the two endpoints
$s = 1 - 1/t$ and $s = 1 - 1/(t + 1)$. For $t = 1$ the bound reads $y \ge 0$. The hypothesis
`_ht : 1 ≤ t` is the source's: for $t = 0$ (with $1/0 = 0$) the two interval hypotheses read
$1 \le x \le 0$ and cannot both hold, so the statement also holds without it.

Sources: B. Bollobás, *Relations between sets of complete subgraphs*, Proceedings of the Fifth
British Combinatorial Conference (1976); H. Hatami and S. Norine, *Undecidability of linear
inequalities in graph homomorphism densities*, J. Amer. Math. Soc. 24 (2011). -/
theorem_wanted bollobas_triangle_density_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (_ht : 1 ≤ t)
    (hlo : 1 - 1 / (t : ℝ) ≤ homDensity (⊤ : SimpleGraph (Fin 2)) (adjWeight G))
    (hhi : homDensity (⊤ : SimpleGraph (Fin 2)) (adjWeight G) ≤ 1 - 1 / ((t : ℝ) + 1)) :
    (3 * (t : ℝ) ^ 2 - t - 2) / (t * (t + 1)) *
        homDensity (⊤ : SimpleGraph (Fin 2)) (adjWeight G) - 2 * ((t : ℝ) - 1) / (t + 1) ≤
      homDensity (⊤ : SimpleGraph (Fin 3)) (adjWeight G)

end MathlibExt.Combinatorics.SimpleGraph.GraphLimits
