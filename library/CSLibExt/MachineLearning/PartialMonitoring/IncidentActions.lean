/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PartialMonitoring.Cells

/-!
# Loss rows of actions incident to a neighbouring pair

Two neighbouring actions $a, b$ of a partial-monitoring game share a face of their cells. Another
action $c$ whose cell contains that face is incident to the pair. If its loss row is neither
$\ell_a$ nor $\ell_b$, what can it be?

* `Game.loss_sub_dotProduct_eq_zero`: $a$ and $b$ tie on $C_a \cap C_b$.
* `Game.eq_smul_add_of_dotProduct_eq_on_inter`: a vector whose dot product is a constant $r$ on
  $C_a \cap C_b$ is $\beta (\ell_a - \ell_b) + r \mathbf 1$, with $\mathbf 1$ the vector of ones.
* `Game.exists_dotProduct_neg_and_pos`: each of $a$ and $b$ is strictly better than the other at
  some point of its cell.
* `Game.exists_loss_eq_of_mem_incident`: $\ell_c = \alpha \ell_a + (1 - \alpha) \ell_b$ for some
  $0 < \alpha < 1$.
* `Game.cell_eq_inter_of_mem_incident`: $C_c = C_a \cap C_b$.
* `Game.finrank_vectorSpan_cell_of_mem_incident`: the cell $C_c$ has affine dimension $d - 2$.

**Reading.** The three loss rows agree on the common face, so $\ell_c - \ell_a$ and
$\ell_a - \ell_b$ vanish on its directions, which leave a single direction modulo the vector of
ones; hence $\ell_c - \ell_a$ is a multiple of $\ell_a - \ell_b$. The sign of the multiple is read
at points where $a$, or $b$, is strictly better than the other, which exist since their cells are
full-dimensional.

## Conventions

Outcome laws are vectors of $\mathbb R^d$ with nonnegative entries summing to $1$, and
$\langle \cdot, \cdot \rangle$ is the dot product. The affine dimension of a set is the dimension of
the span of the differences of its points, compared in the integers.

## References

* [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1, Lemma 37.8;
  §37.11, Exercises 37.2–37.3)][lattimore2020banditonline], authors’ free online edition.
-/

@[expose] public section

namespace Cslib.MachineLearning.PartialMonitoring

open Matrix MathlibExt.Analysis.Convex.ConstrainedOptimization

namespace Game

variable {k d : ℕ} {Sig : Type}

-- The linear map `x ↦ (⟨v, x⟩, ∑ i, x i)`.
private noncomputable def pairMap (v : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ × ℝ :=
  (Fintype.linearCombination ℝ v).prod (Fintype.linearCombination ℝ fun _ ↦ (1 : ℝ))

-- The two coordinates of `pairMap v x`.
private theorem pairMap_apply (v x : Fin d → ℝ) : pairMap v x = (v ⬝ᵥ x, ∑ i, x i) := by
  simp [pairMap, Fintype.linearCombination_apply, dotProduct, mul_comm]

-- A linear form `⟨w, ·⟩` constant on a set vanishes on the differences of its points.
private theorem dotProduct_eq_zero_of_mem_vectorSpan {s : Set (Fin d → ℝ)} {w : Fin d → ℝ}
    {r : ℝ} (hw : ∀ u ∈ s, w ⬝ᵥ u = r) {z : Fin d → ℝ} (hz : z ∈ vectorSpan ℝ s) :
    w ⬝ᵥ z = 0 := by
  have hle : vectorSpan ℝ s ≤ LinearMap.ker (Fintype.linearCombination ℝ w) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, u', hu', rfl⟩
    have h : w ⬝ᵥ (u - u') = 0 := by rw [dotProduct_sub, hw u hu, hw u' hu', sub_self]
    simpa [Fintype.linearCombination_apply, dotProduct, mul_comm] using h
  simpa [Fintype.linearCombination_apply, dotProduct, mul_comm] using hle hz

-- A subset of the simplex on which `⟨v, ·⟩` vanishes has its differences in the kernel of
-- `pairMap v`.
private theorem vectorSpan_le_ker {s : Set (Fin d → ℝ)} (hs : s ⊆ simplex d) {v : Fin d → ℝ}
    (hv : ∀ u ∈ s, v ⬝ᵥ u = 0) : vectorSpan ℝ s ≤ LinearMap.ker (pairMap v) := by
  intro z hz
  have h1 := dotProduct_eq_zero_of_mem_vectorSpan hv hz
  have h2 := dotProduct_eq_zero_of_mem_vectorSpan (w := fun _ ↦ (1 : ℝ)) (r := 1)
    (fun u hu ↦ by simpa [dotProduct] using (hs hu).2) hz
  rw [LinearMap.mem_ker, pairMap_apply, h1]
  simpa [dotProduct] using h2

-- For a vector with two different entries, `pairMap v` is onto, and its kernel has dimension
-- `d - 2`.
private theorem finrank_ker_pairMap {v : Fin d → ℝ} {i j : Fin d} (hij : v i ≠ v j) :
    (∃ x y : Fin d → ℝ, pairMap v x = (1, 0) ∧ pairMap v y = (0, 1)) ∧
      Module.finrank ℝ (LinearMap.ker (pairMap v)) + 2 = d := by
  classical
  have hne : i ≠ j := fun h ↦ hij (by rw [h])
  have hd : v i - v j ≠ 0 := sub_ne_zero.2 hij
  set x : Fin d → ℝ := (v i - v j)⁻¹ • (Pi.single i 1 - Pi.single j 1) with hx
  set y : Fin d → ℝ := Pi.single i 1 - v i • x with hy
  have hpx : pairMap v x = (1, 0) := by
    rw [pairMap_apply, hx]
    simp only [dotProduct_smul, dotProduct_sub, dotProduct_single, mul_one, smul_eq_mul,
      Pi.smul_apply, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_pi_single',
      Finset.mem_univ, ite_true, sub_self, mul_zero, inv_mul_cancel₀ hd]
  have hpy : pairMap v y = (0, 1) := by
    rw [hy, map_sub, map_smul, hpx, pairMap_apply]
    simp [dotProduct_single, Finset.sum_pi_single']
  clear_value x y
  refine ⟨⟨x, y, hpx, hpy⟩, ?_⟩
  have hrange : LinearMap.range (pairMap v) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun p ↦ ⟨p.1 • x + p.2 • y, ?_⟩
    rw [map_add, map_smul, map_smul, hpx, hpy]
    simp
  have h := LinearMap.finrank_range_add_finrank_ker (pairMap v)
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

/-- **In a partial-monitoring game, two actions $a$ and $b$ tie on the common part of their cells:
$\langle \ell_a - \ell_b, u \rangle = 0$ for every $u \in C_a \cap C_b$.** At such a point each of
the two actions has the least expected loss.

Source: derived here. -/
theorem loss_sub_dotProduct_eq_zero (G : Game k d Sig) {a b : Fin k} {u : Fin d → ℝ}
    (hu : u ∈ G.cell a ∩ G.cell b) : (G.loss a - G.loss b) ⬝ᵥ u = 0 := by
  have h1 := hu.1.2 b
  have h2 := hu.2.2 a
  rw [sub_dotProduct]
  linarith

-- For neighbours, the loss difference `ℓ_a - ℓ_b` has two different entries: otherwise it is a
-- constant that vanishes at a point of the simplex, and equal loss rows are not neighbours.
private theorem exists_ne_of_areNeighbours (G : Game k d Sig) {a b : Fin k}
    (hab : G.AreNeighbours a b) :
    ∃ i j, (G.loss a - G.loss b) i ≠ (G.loss a - G.loss b) j := by
  obtain ⟨u₀, hu₀⟩ := hab.2.2.1
  have h0 := G.loss_sub_dotProduct_eq_zero hu₀
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have hv0 : G.loss a - G.loss b = 0 := by
    funext j
    have hsum : ∑ i, u₀ i = 1 := hu₀.1.1.2
    calc (G.loss a - G.loss b) j = ∑ i, (G.loss a - G.loss b) j * u₀ i := by
          rw [← Finset.mul_sum, hsum, mul_one]
      _ = ∑ i, (G.loss a - G.loss b) i * u₀ i := Finset.sum_congr rfl fun i _ ↦ by rw [hcon i j]
      _ = 0 := h0
  exact G.not_areNeighbours_of_loss_eq (sub_eq_zero.1 hv0) hab

/-- **Let $a, b$ be neighbours in a partial-monitoring game with $d$ outcomes, with cells $C_a$ and
$C_b$ meeting in a nonempty set of affine dimension $d - 2$. If a vector $w \in \mathbb R^d$ has a
constant dot product $\langle w, u \rangle = r$ at every point $u$ of $C_a \cap C_b$, then
$w = \beta (\ell_a - \ell_b) + r \mathbf 1$ for some real $\beta$, where $\mathbf 1$ is the vector
of ones.** The directions of $C_a \cap C_b$ are the vectors orthogonal to $\ell_a - \ell_b$ and to
$\mathbf 1$, since they form a space of dimension $d - 2$; a vector orthogonal to them is a
combination of these two, and the coefficient of $\mathbf 1$ is read at a point of
$C_a \cap C_b$.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.11, Exercises
37.2–37.3)][lattimore2020banditonline], in substance. -/
theorem eq_smul_add_of_dotProduct_eq_on_inter (G : Game k d Sig) {a b : Fin k}
    (hab : G.AreNeighbours a b) {w : Fin d → ℝ} {r : ℝ}
    (hw : ∀ u ∈ G.cell a ∩ G.cell b, w ⬝ᵥ u = r) :
    ∃ β : ℝ, w = β • (G.loss a - G.loss b) + r • fun _ ↦ (1 : ℝ) := by
  obtain ⟨i, j, hij⟩ := G.exists_ne_of_areNeighbours hab
  obtain ⟨⟨x, y, hx, hy⟩, hker⟩ := finrank_ker_pairMap hij
  have hW : vectorSpan ℝ (G.cell a ∩ G.cell b) = LinearMap.ker (pairMap (G.loss a - G.loss b)) := by
    refine Submodule.eq_of_le_of_finrank_eq
      (vectorSpan_le_ker (fun u (hu : u ∈ G.cell a ∩ G.cell b) ↦ hu.1.1)
        fun u hu ↦ G.loss_sub_dotProduct_eq_zero hu) ?_
    have hdim := hab.2.2.2
    omega
  have hdecomp : ∀ z, w ⬝ᵥ z = (w ⬝ᵥ x) * ((G.loss a - G.loss b) ⬝ᵥ z) + (w ⬝ᵥ y) * ∑ i, z i := by
    intro z
    have hz : z - ((G.loss a - G.loss b) ⬝ᵥ z) • x - (∑ i, z i) • y ∈
        LinearMap.ker (pairMap (G.loss a - G.loss b)) := by
      rw [LinearMap.mem_ker, map_sub, map_sub, map_smul, map_smul, hx, hy, pairMap_apply]
      simp
    rw [← hW] at hz
    have h := dotProduct_eq_zero_of_mem_vectorSpan hw hz
    rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at h
    linarith
  have hwt : w = (w ⬝ᵥ x) • (G.loss a - G.loss b) + (w ⬝ᵥ y) • fun _ ↦ (1 : ℝ) := by
    funext l
    have h := hdecomp (Pi.single l 1)
    simp only [dotProduct_single, mul_one, Finset.sum_pi_single', Finset.mem_univ, ite_true] at h
    simpa using h
  -- The coefficient of the vector of ones is the constant value `r`.
  obtain ⟨u₀, hu₀⟩ := hab.2.2.1
  have hr : w ⬝ᵥ y = r := by
    have h := congrArg (· ⬝ᵥ u₀) hwt
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    have hs : (fun _ ↦ (1 : ℝ)) ⬝ᵥ u₀ = 1 := by simpa [dotProduct] using hu₀.1.1.2
    rw [hw u₀ hu₀, G.loss_sub_dotProduct_eq_zero hu₀, hs] at h
    linarith
  exact ⟨w ⬝ᵥ x, hr ▸ hwt⟩

/-- **Let $a, b$ be neighbours in a partial-monitoring game with $d$ outcomes, with cells $C_a$ and
$C_b$ meeting in a nonempty set of affine dimension $d - 2$. Then some point $u$ of $C_a$ has
$\langle \ell_a - \ell_b, u \rangle < 0$ and some point $u'$ of $C_b$ has
$\langle \ell_a - \ell_b, u' \rangle > 0$: each of the two actions is strictly better than the
other somewhere in its cell.** Otherwise a cell of affine dimension $d - 1$ would lie in the set
where the two losses are equal, whose directions form a space of dimension $d - 2$.

Source: derived here. -/
theorem exists_dotProduct_neg_and_pos (G : Game k d Sig) {a b : Fin k}
    (hab : G.AreNeighbours a b) :
    (∃ u ∈ G.cell a, (G.loss a - G.loss b) ⬝ᵥ u < 0) ∧
      ∃ u ∈ G.cell b, 0 < (G.loss a - G.loss b) ⬝ᵥ u := by
  obtain ⟨i, j, hij⟩ := G.exists_ne_of_areNeighbours hab
  obtain ⟨-, hker⟩ := finrank_ker_pairMap hij
  have hstrict : ∀ e, (Module.finrank ℝ (vectorSpan ℝ (G.cell e)) : ℤ) = d - 1 →
      ∃ u ∈ G.cell e, (G.loss a - G.loss b) ⬝ᵥ u ≠ 0 := by
    intro e hde
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hle := Submodule.finrank_mono (vectorSpan_le_ker (fun u (hu : u ∈ G.cell e) ↦ hu.1) hcon)
    omega
  obtain ⟨ua, hua, hva⟩ := hstrict a hab.1.2
  obtain ⟨ub, hub, hvb⟩ := hstrict b hab.2.1.2
  refine ⟨⟨ua, hua, lt_of_le_of_ne ?_ hva⟩, ⟨ub, hub, lt_of_le_of_ne ?_ (Ne.symm hvb)⟩⟩
  · have h := hua.2 b
    rw [sub_dotProduct]
    linarith
  · have h := hub.2 a
    rw [sub_dotProduct]
    linarith

/-- **Let $a, b$ be neighbours in a partial-monitoring game with $d$ outcomes, with cells $C_a$ and
$C_b$ meeting in a nonempty set of affine dimension $d - 2$, and let $c$ be an action incident to
the pair, $C_a \cap C_b \subseteq C_c$, whose loss row $\ell_c$ differs from both $\ell_a$ and
$\ell_b$. Then there is a real $\alpha$ with $0 < \alpha < 1$ such that
$\ell_c = \alpha \ell_a + (1 - \alpha) \ell_b$.**

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1, Lemma
37.8)][lattimore2020banditonline]. -/
theorem exists_loss_eq_of_mem_incident (G : Game k d Sig) {a b c : Fin k}
    (hab : G.AreNeighbours a b) (hc : c ∈ G.incident a b) (hca : G.loss c ≠ G.loss a)
    (hcb : G.loss c ≠ G.loss b) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ G.loss c = α • G.loss a + (1 - α) • G.loss b := by
  -- On the common part, the loss of `c` equals that of `a`.
  have hF : ∀ u ∈ G.cell a ∩ G.cell b, (G.loss c - G.loss a) ⬝ᵥ u = 0 := fun u hu ↦
    G.loss_sub_dotProduct_eq_zero (a := c) (b := a) ⟨hc hu, hu.1⟩
  obtain ⟨β, hwt⟩ := G.eq_smul_add_of_dotProduct_eq_on_inter hab hF
  rw [zero_smul, add_zero] at hwt
  obtain ⟨⟨ua, hua, hva⟩, ⟨ub, hub, hvb⟩⟩ := G.exists_dotProduct_neg_and_pos hab
  -- At `ua` the action `a` is at least as good as `c`, at `ub` the action `b` is.
  have hβle : β ≤ 0 := by
    have h1 := hua.2 c
    have h2 : (G.loss c - G.loss a) ⬝ᵥ ua = β * ((G.loss a - G.loss b) ⬝ᵥ ua) := by
      rw [hwt, smul_dotProduct, smul_eq_mul]
    have h3 : 0 ≤ (G.loss c - G.loss a) ⬝ᵥ ua := by
      rw [sub_dotProduct]
      linarith
    nlinarith
  have hβge : -1 ≤ β := by
    have h1 := hub.2 c
    have hcb' : G.loss c - G.loss b = (G.loss c - G.loss a) + (G.loss a - G.loss b) := by abel
    have h2 : (G.loss c - G.loss b) ⬝ᵥ ub = (β + 1) * ((G.loss a - G.loss b) ⬝ᵥ ub) := by
      rw [hcb', add_dotProduct, hwt, smul_dotProduct, smul_eq_mul]
      ring
    have h3 : 0 ≤ (G.loss c - G.loss b) ⬝ᵥ ub := by
      rw [sub_dotProduct]
      linarith
    nlinarith
  have hβ0 : β ≠ 0 := by
    intro h
    apply hca
    rw [h, zero_smul] at hwt
    exact sub_eq_zero.1 hwt
  have hβ1 : β ≠ -1 := by
    intro h
    apply hcb
    funext i
    have h' := congrFun hwt i
    rw [h] at h'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h'
    linarith
  refine ⟨1 + β, ?_, ?_, ?_⟩
  · have := lt_of_le_of_ne hβge (Ne.symm hβ1)
    linarith
  · have := lt_of_le_of_ne hβle hβ0
    linarith
  · funext i
    have h' := congrFun hwt i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- **Let $a, b$ be neighbours in a partial-monitoring game with $d$ outcomes, with cells $C_a$ and
$C_b$ meeting in a nonempty set of affine dimension $d - 2$, and let $c$ be an action incident to
the pair, $C_a \cap C_b \subseteq C_c$, whose loss row $\ell_c$ differs from both $\ell_a$ and
$\ell_b$. Then the cell of $c$ is the common part of the two cells: $C_c = C_a \cap C_b$.** At a
point of $C_c$, the loss of $c$ is a strict mixture of those of $a$ and $b$ and at most both, so
the three losses are equal there.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1, Lemma
37.8)][lattimore2020banditonline]. -/
theorem cell_eq_inter_of_mem_incident (G : Game k d Sig) {a b c : Fin k}
    (hab : G.AreNeighbours a b) (hc : c ∈ G.incident a b) (hca : G.loss c ≠ G.loss a)
    (hcb : G.loss c ≠ G.loss b) : G.cell c = G.cell a ∩ G.cell b := by
  obtain ⟨α, hα0, hα1, hl⟩ := G.exists_loss_eq_of_mem_incident hab hc hca hcb
  refine Set.Subset.antisymm (fun u hu ↦ ?_) hc
  have hcu : G.loss c ⬝ᵥ u = α * (G.loss a ⬝ᵥ u) + (1 - α) * (G.loss b ⬝ᵥ u) := by
    rw [hl, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have h1 := hu.2 a
  have h2 := hu.2 b
  rw [hcu] at h1 h2
  have hba : G.loss b ⬝ᵥ u - G.loss a ⬝ᵥ u ≤ 0 := by nlinarith
  have hab' : G.loss a ⬝ᵥ u - G.loss b ⬝ᵥ u ≤ 0 := by nlinarith
  have hAB : G.loss b ⬝ᵥ u = G.loss a ⬝ᵥ u := by linarith
  have hca' : G.loss c ⬝ᵥ u = G.loss a ⬝ᵥ u := by
    rw [hcu, hAB]
    ring
  have hcb' : G.loss c ⬝ᵥ u = G.loss b ⬝ᵥ u := by
    rw [hca', hAB]
  exact ⟨⟨hu.1, fun e ↦ hca' ▸ hu.2 e⟩, ⟨hu.1, fun e ↦ hcb' ▸ hu.2 e⟩⟩

/-- **Let $a, b$ be neighbours in a partial-monitoring game with $d$ outcomes, with cells $C_a$ and
$C_b$ meeting in a nonempty set of affine dimension $d - 2$, and let $c$ be an action incident to
the pair, $C_a \cap C_b \subseteq C_c$, whose loss row $\ell_c$ differs from both $\ell_a$ and
$\ell_b$. Then the cell $C_c$ has affine dimension $d - 2$: the span of the differences of its
points has dimension $d - 2$.** The comparison is in the integers.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2.1, Lemma
37.8)][lattimore2020banditonline]. -/
theorem finrank_vectorSpan_cell_of_mem_incident (G : Game k d Sig) {a b c : Fin k}
    (hab : G.AreNeighbours a b) (hc : c ∈ G.incident a b) (hca : G.loss c ≠ G.loss a)
    (hcb : G.loss c ≠ G.loss b) :
    (Module.finrank ℝ (vectorSpan ℝ (G.cell c)) : ℤ) = d - 2 := by
  rw [G.cell_eq_inter_of_mem_incident hab hc hca hcb]
  exact hab.2.2.2

end Game

end Cslib.MachineLearning.PartialMonitoring
