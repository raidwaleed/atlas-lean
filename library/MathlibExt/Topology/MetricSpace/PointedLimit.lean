/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.CohnVossen
public import MathlibExt.Topology.MetricSpace.PointedGromovHausdorff

/-!
# Correspondences and uniqueness for pointed Gromov–Hausdorff limits

For proper length spaces, an approximation on an open ball gives a correspondence on
smaller closed balls. Pointed limits are unique up to a base-point-preserving isometry
when the limit spaces are proper.
-/

open Filter GromovHausdorff Metric Set Topology

namespace PointedLimit

-- Moving each matched pair by at most η in total increases distortion by at most 2η.
private theorem distortion_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x x' u u' : X} {y y' v v' : Y} {δ η : ℝ} (h : |dist u u' - dist v v'| ≤ δ)
    (h₁ : dist x u + dist y v ≤ η) (h₂ : dist x' u' + dist y' v' ≤ η) :
    |dist x x' - dist y y'| ≤ δ + 2 * η := by
  obtain ⟨h₃, h₄⟩ := abs_sub_le_iff.mp h
  exact abs_sub_le_iff.mpr
    ⟨by linarith [dist_triangle4_right x x' u u', dist_triangle4_left y y' v v'],
     by linarith [dist_triangle4_left x x' u u', dist_triangle4_right y y' v v']⟩

/-- Let `X` and `Y` be proper length metric spaces with base points `p` and `q`. For `R > 0`
and `0 < ε < 1`, suppose a map on the open ball of radius `R + 1` about `p` sends `p` to `q`
and distorts distances by at most `ε`. Suppose every point of the open ball of radius
`R + 1 - ε` about `q` is at distance less than `ε` from some value of the map. Then a
relation containing `(p, q)` projects onto exactly the two closed balls of radius `R` and
has distortion at most `7 * ε`. -/
public theorem closedBall_correspondence {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] (hX : IsLengthSpace X) (hY : IsLengthSpace Y)
    (p : X) (q : Y) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) (hε1 : ε < 1)
    (f : ↥(ball p (R + 1)) → Y) (hf : f ⟨p, mem_ball_self (by linarith)⟩ = q)
    (hd : ∀ u v, |dist (f u) (f v) - dist (u : X) (v : X)| ≤ ε)
    (hcov : ball q (R + 1 - ε) ⊆ thickening ε (range f)) :
    ∃ C : X → Y → Prop, C p q ∧ (∀ x, (∃ y, C x y) ↔ x ∈ closedBall p R) ∧
      (∀ y, (∃ x, C x y) ↔ y ∈ closedBall q R) ∧
      ∀ x y x' y', C x y → C x' y' → |dist x x' - dist y y'| ≤ 7 * ε := by
  have hrad (u : ↥(ball p (R + 1))) : |dist q (f u) - dist p u| ≤ ε := by
    simpa only [hf] using hd ⟨p, mem_ball_self (by linarith)⟩ u
  -- Keep the original input u as witness even when it lies outside the closed ball.
  let C (x : X) (y : Y) := x ∈ closedBall p R ∧ y ∈ closedBall q R ∧
    ∃ u : ↥(ball p (R + 1)), dist x (u : X) + dist y (f u) ≤ 3 * ε
  refine ⟨C, ?_, fun x => ⟨fun ⟨_, h⟩ => h.1, ?_⟩, fun y => ⟨fun ⟨_, h⟩ => h.2.1, ?_⟩, ?_⟩
  · refine ⟨mem_closedBall_self hR.le, mem_closedBall_self hR.le,
      ⟨p, mem_ball_self (by linarith)⟩, ?_⟩
    rw [hf, dist_self, dist_self]
    linarith
  · intro hx
    let u : ↥(ball p (R + 1)) := ⟨x, closedBall_subset_ball (lt_add_one R) hx⟩
    have hx' : dist p u ≤ R := by rw [dist_comm]; exact hx
    rcases le_total (dist q (f u)) R with h | h
    · refine ⟨f u, hx, mem_closedBall.mpr ((dist_comm _ _).le.trans h), u, ?_⟩
      simp only [u, dist_self]
      linarith
    obtain ⟨γ, hγ⟩ := hY.exists_isGeodesicSegment (lt_add_one (dist q (f u)))
      (isCompact_closedBall q _)
    refine ⟨γ R, hx, ?_, u, ?_⟩
    · rw [mem_closedBall, dist_comm, hγ.dist_left hR.le h]
    · rw [hγ.dist_right hR.le h, show dist x (u : X) = 0 from dist_self x]
      linarith [(abs_sub_le_iff.mp (hrad u)).1]
  · intro hy
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := mem_thickening_iff.mp
      (hcov (closedBall_subset_ball (by linarith) hy))
    have hy' : dist q y ≤ R := by rw [dist_comm]; exact hy
    rcases le_total (dist p (u : X)) R with h | h
    · refine ⟨u, mem_closedBall.mpr ((dist_comm _ _).le.trans h), hy, u, ?_⟩
      rw [dist_self]
      linarith
    obtain ⟨γ, hγ⟩ := hX.exists_isGeodesicSegment (lt_add_one (dist p (u : X)))
      (isCompact_closedBall p _)
    refine ⟨γ R, ?_, hy, u, ?_⟩
    · rw [mem_closedBall, dist_comm, hγ.dist_left hR.le h]
    · rw [hγ.dist_right hR.le h]
      linarith [(abs_sub_le_iff.mp (hrad u)).2, dist_triangle q y (f u)]
  · rintro x y x' y' ⟨-, -, u, hu⟩ ⟨-, -, v, hv⟩
    have h := hd u v
    rw [abs_sub_comm] at h
    exact (distortion_le h hu hv).trans (by linarith)

section Limits

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] [ProperSpace Y] [ProperSpace Z]

private theorem limit_partner (U : Ultrafilter ℕ) (r : Z) (R : ℝ) (P : ℕ → Z → Prop)
    (h : ∀ᶠ n in U, ∃ z ∈ closedBall r R, P n z) :
    ∃ (z : Z) (v : ℕ → Z), Tendsto v U (𝓝 z) ∧ ∀ᶠ n in U, P n (v n) := by
  have : Nonempty Z := ⟨r⟩
  choose! v hv hP using fun n (hn : ∃ z ∈ closedBall r R, P n z) => hn
  obtain ⟨z, -, hz⟩ := (isCompact_closedBall r R).ultrafilter_le_nhds' (U.map v)
    (Ultrafilter.mem_map.mpr (h.mono hv))
  exact ⟨z, v, hz, h.mono hP⟩

private theorem isometry_of_relations (q : Y) (r : Z) (C : ℕ → Y → Z → Prop) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hqr : ∀ n, C n q r)
    (hY : ∀ (n : ℕ) y, y ∈ ball q n → ∃ z, C n y z)
    (hZ : ∀ (n : ℕ) z, z ∈ ball r n → ∃ y, C n y z)
    (hd : ∀ n y z y' z', C n y z → C n y' z' → |dist y y' - dist z z'| ≤ δ n) :
    ∃ F : Y ≃ᵢ Z, F q = r := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have he (a : ℝ) : ∀ᶠ (n : ℕ) in U, a < n ∧ δ n < 1 :=
    ((tendsto_natCast_atTop_atTop.eventually_gt_atTop a).and
      (hδ.eventually_lt_const zero_lt_one)).filter_mono hU
  -- Use the same ultrafilter for both projections and every radius.
  let L (y : Y) (z : Z) := ∃ (u : ℕ → Y) (v : ℕ → Z),
    Tendsto u U (𝓝 y) ∧ Tendsto v U (𝓝 z) ∧ ∀ᶠ n in U, C n (u n) (v n)
  have hbase : L q r := ⟨_, _, tendsto_const_nhds, tendsto_const_nhds, .of_forall hqr⟩
  have left (y : Y) : ∃ z, L y z := by
    obtain ⟨z, v, hv, hC⟩ := limit_partner U r (dist y q + 1) (fun n z => C n y z) (by
      filter_upwards [he (dist y q)] with n hn
      obtain ⟨z, hz⟩ := hY n y hn.1
      refine ⟨z, mem_closedBall.mpr ?_, hz⟩
      linarith [(abs_sub_le_iff.mp (hd n y z q r hz (hqr n))).2, hn.2])
    exact ⟨z, _, v, tendsto_const_nhds, hv, hC⟩
  have right (z : Z) : ∃ y, L y z := by
    obtain ⟨y, u, hu, hC⟩ := limit_partner U q (dist z r + 1) (fun n y => C n y z) (by
      filter_upwards [he (dist z r)] with n hn
      obtain ⟨y, hy⟩ := hZ n z hn.1
      refine ⟨y, mem_closedBall.mpr ?_, hy⟩
      linarith [(abs_sub_le_iff.mp (hd n y z q r hy (hqr n))).1, hn.2])
    exact ⟨y, u, _, hu, tendsto_const_nhds, hC⟩
  have hdist {y y' : Y} {z z' : Z} (h : L y z) (h' : L y' z') : dist y y' = dist z z' := by
    obtain ⟨u, v, hu, hv, huv⟩ := h
    obtain ⟨u', v', hu', hv', huv'⟩ := h'
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto ((hu.dist hu').sub (hv.dist hv')).abs (hδ.mono_left hU)
    filter_upwards [huv, huv'] with n hn hn' using hd n _ _ _ _ hn hn'
  choose F hF using left
  have hgraph {y : Y} {z : Z} (h : L y z) : F y = z :=
    dist_eq_zero.mp ((hdist (hF y) h).symm.trans (dist_self y))
  have hi : Isometry F := Isometry.of_dist_eq fun y y' => (hdist (hF y) (hF y')).symm
  have hs : Function.Surjective F := fun z => (right z).imp fun _ h => hgraph h
  exact ⟨⟨Equiv.ofBijective F ⟨hi.injective, hs⟩, hi⟩, hgraph hbase⟩

private theorem unique_pointed_limit_of_proper {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)]
    (p : ∀ n, X n) (q : Y) (r : Z) (hq : PointedGHConverges p q) (hr : PointedGHConverges p r) :
    ∃ F : Y ≃ᵢ Z, F q = r := by
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have approx (n : ℕ) : ∃ C : Y → Z → Prop, C q r ∧
      (∀ y ∈ ball q n, ∃ z, C y z) ∧ (∀ z ∈ ball r n, ∃ y, C y z) ∧
      ∀ y z y' z', C y z → C y' z' → |dist y y' - dist z z'| ≤ 4 * ε n := by
    have hR : 0 < (n : ℝ) + 1 := by positivity
    have hsub : (n : ℝ) < n + 1 - ε n := by linarith [(hε n).2]
    obtain ⟨i, ⟨f, hf, hdf, hcovf⟩, g, hg, hdg, hcovg⟩ :=
      ((hq _ hR _ (hε n).1).and (hr _ hR _ (hε n).1)).exists
    -- The maps have the same source ball. Keep its point as a witness to the match.
    refine ⟨fun y z => ∃ u, dist y (f u) + dist z (g u) ≤ ε n, ?_, ?_, ?_, ?_⟩
    · exact ⟨⟨p i, mem_ball_self hR⟩, by simpa [hf, hg] using (hε n).1.le⟩
    · intro y hy
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := mem_thickening_iff.mp (hcovf (ball_subset_ball hsub.le hy))
      exact ⟨g u, u, by simpa using hu.le⟩
    · intro z hz
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := mem_thickening_iff.mp (hcovg (ball_subset_ball hsub.le hz))
      exact ⟨f u, u, by simpa using hu.le⟩
    · rintro y z y' z' ⟨u, hu⟩ ⟨v, hv⟩
      have h : |dist (f u) (f v) - dist (g u) (g v)| ≤ 2 * ε n := by
        obtain ⟨hf₁, hf₂⟩ := abs_sub_le_iff.mp (hdf u v)
        obtain ⟨hg₁, hg₂⟩ := abs_sub_le_iff.mp (hdg u v)
        rw [abs_sub_le_iff]
        constructor <;> linarith
      exact (distortion_le h hu hv).trans (by linarith)
  choose C hqr hY hZ hd using approx
  exact isometry_of_relations q r C (fun n => 4 * ε n)
    (by simpa using hlim.const_mul 4) hqr hY hZ hd

/-- If a sequence of pointed proper length metric spaces converges in the pointed
Gromov–Hausdorff sense to two proper length metric spaces, there is a bijective isometry
between the limits taking one base point to the other. The length hypotheses and properness
of the sequence spaces specify this setting; uniqueness only needs properness of the limits. -/
public theorem unique_pointed_limit {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    [_hX : ∀ n, ProperSpace (X n)] (_hLX : ∀ n, IsLengthSpace (X n))
    (_hLY : IsLengthSpace Y) (_hLZ : IsLengthSpace Z) (p : ∀ n, X n) (q : Y) (r : Z)
    (hq : PointedGHConverges p q) (hr : PointedGHConverges p r) : ∃ F : Y ≃ᵢ Z, F q = r :=
  unique_pointed_limit_of_proper p q r hq hr

end Limits

end PointedLimit
