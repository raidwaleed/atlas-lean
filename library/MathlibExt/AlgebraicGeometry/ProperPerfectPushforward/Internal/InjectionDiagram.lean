/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.RingHom.Flat
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel
import Mathlib.Tactic.Abel

/-!
# Diagrams on finite sets with injections

Complexes of modules on the finite sets with injections, their total complexes and the comparison
with bounded families.

## Main declarations

* `AlternatingCochains.DoubleData.ExactModAt.exists_total`: exactness of total complexes modulo
  negligible elements, in positive indices.
* `SystemModel.SysSeq.perf_tot`: finite projective resolutions of the total complex of a system,
  under conditions on the rings and on the system.
-/

@[expose] public section

/-! ## Total cocycles modulo negligible elements

A double complex with groups `N p i`, where `p : ℕ` is the first index and `i : ℕ` counts the total
degree downwards, with subgroups of negligible elements that both differentials respect. If, in
positive indices `i`, the cohomology for the second differential is exact for the first one modulo
negligible elements, and only finitely many values of `p` occur, then the total complex is exact in
positive indices modulo negligible elements. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

universe w

/- A double complex, indexed by the first degree and downwards by the total degree, whose
differentials anticommute, with subgroups of negligible elements. -/
structure DoubleData where
  /- The groups. -/
  N : ℕ → ℕ → Type w
  [grp : ∀ p i, AddCommGroup (N p i)]
  /- The first differential. -/
  δ : ∀ p i, N p (i + 1) →+ N (p + 1) i
  /- The second differential. -/
  v : ∀ p i, N p (i + 1) →+ N p i
  δ_δ : ∀ p i x, δ (p + 1) i (δ p (i + 1) x) = 0
  v_v : ∀ p i x, v p i (v p (i + 1) x) = 0
  anti : ∀ p i x, δ p i (v p (i + 1) x) + v (p + 1) i (δ p (i + 1) x) = 0
  /- The negligible elements. -/
  Z : ∀ p i, AddSubgroup (N p i)
  Z_δ : ∀ p i, ∀ x ∈ Z p (i + 1), δ p i x ∈ Z (p + 1) i
  Z_v : ∀ p i, ∀ x ∈ Z p (i + 1), v p i x ∈ Z p i

attribute [instance] DoubleData.grp

namespace DoubleData

variable (K : DoubleData.{w})

/- The part of the total differential that raises the first index. -/
def D₁ (i : ℕ) (x : ∀ p, K.N p (i + 1)) : ∀ p, K.N p i
  | 0 => 0
  | p + 1 => K.δ p i (x p)

/- The total differential. -/
def D (i : ℕ) (x : ∀ p, K.N p (i + 1)) : ∀ p, K.N p i := fun p => K.v p i (x p) + K.D₁ i x p

/- The double complex without its last total degree. -/
def shift : DoubleData.{w} where
  N p i := K.N p (i + 1)
  δ p i := K.δ p (i + 1)
  v p i := K.v p (i + 1)
  δ_δ p i := K.δ_δ p (i + 1)
  v_v p i := K.v_v p (i + 1)
  anti p i := K.anti p (i + 1)
  Z p i := K.Z p (i + 1)
  Z_δ p i := K.Z_δ p (i + 1)
  Z_v p i := K.Z_v p (i + 1)

/- The total differential of the double complex without its last total degree. -/
theorem shift_D (i : ℕ) (x : ∀ p, K.N p (i + 2)) : K.shift.D i x = K.D (i + 1) x := by
  funext p
  rcases p with _ | p <;> rfl

/- The total differential is additive. -/
theorem D_add (i : ℕ) (x y : ∀ p, K.N p (i + 1)) : K.D i (x + y) = K.D i x + K.D i y := by
  funext p
  rcases p with _ | p
  · simp only [D, D₁, Pi.add_apply, map_add, add_zero]
  · simp only [D, D₁, Pi.add_apply, map_add]; abel

/- The total differential of the negative. -/
private theorem D_neg (i : ℕ) (x : ∀ p, K.N p (i + 1)) : K.D i (-x) = -K.D i x := by
  funext p
  rcases p with _ | p
  · simp only [D, D₁, Pi.neg_apply, map_neg, add_zero]
  · simp only [D, D₁, Pi.neg_apply, map_neg]; abel

/- The total differential of zero. -/
private theorem D_zero (i : ℕ) : K.D i 0 = 0 := by
  funext p
  rcases p with _ | p <;> simp [D, D₁]

/- The total differential squares to zero. -/
theorem D_D (i : ℕ) (x : ∀ p, K.N p (i + 2)) : K.D i (K.D (i + 1) x) = 0 := by
  funext p
  rcases p with _ | _ | p
  · simp only [D, D₁, add_zero, K.v_v]; rfl
  · simp only [D, D₁, map_add, add_zero, K.v_v, zero_add]
    exact (add_comm (K.v 1 i (K.δ 0 (i + 1) (x 0))) _).trans (K.anti _ _ _)
  · simp only [D, D₁, map_add, K.v_v, zero_add, K.δ_δ, add_zero]
    exact (add_comm (K.v (p + 2) i (K.δ (p + 1) (i + 1) (x (p + 1)))) _).trans (K.anti _ _ _)

private theorem D_single_self (i : ℕ) (p : ℕ) (w : K.N p (i + 1)) :
    K.D i (Pi.single p w) p = K.v p i w := by
  rcases p with _ | p
  · simp [D, D₁]
  · simp only [D, D₁, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (by omega), map_zero, add_zero]

private theorem D_single_succ (i : ℕ) (p : ℕ) (w : K.N p (i + 1)) :
    K.D i (Pi.single p w) (p + 1) = K.δ p i w := by
  simp only [D, D₁, Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (by omega), map_zero, zero_add]

private theorem D_single_of_lt (i : ℕ) {p q : ℕ} (h : q < p) (w : K.N p (i + 1)) :
    K.D i (Pi.single p w) q = 0 := by
  rcases q with _ | q
  · simp only [D, D₁]
    rw [Pi.single_eq_of_ne (by omega), map_zero, add_zero]
  · simp only [D, D₁]
    rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega), map_zero, map_zero, add_zero]

/- In the total degree of index `i + 1`, the cohomology for the second differential is exact for
the first one, modulo negligible elements. -/
structure ExactModAt (i : ℕ) : Prop where
  zero : ∀ (x : K.N 0 (i + 1)), K.v 0 i x ∈ K.Z 0 i →
    (∃ w : K.N 1 (i + 1), K.δ 0 i x + K.v 1 i w ∈ K.Z 1 i) →
      ∃ w : K.N 0 (i + 2), x - K.v 0 (i + 1) w ∈ K.Z 0 (i + 1)
  succ : ∀ p (x : K.N (p + 1) (i + 1)), K.v (p + 1) i x ∈ K.Z (p + 1) i →
    (∃ w : K.N (p + 2) (i + 1), K.δ (p + 1) i x + K.v (p + 2) i w ∈ K.Z (p + 2) i) →
      ∃ (u : K.N p (i + 2)) (w : K.N (p + 1) (i + 2)), K.v p (i + 1) u ∈ K.Z p (i + 1) ∧
        x - K.δ p (i + 1) u - K.v (p + 1) (i + 1) w ∈ K.Z (p + 1) (i + 1)

/- In every positive index, the cohomology for the second differential is exact for the first one,
modulo negligible elements. -/
private def ExactMod : Prop := ∀ i, K.ExactModAt i

variable {K}

/- **The total complex is exact modulo negligible elements.** Suppose that the double complex
satisfies `ExactModAt` at `i` and vanishes for large first degrees. Then a total element of index `i
+ 1` with negligible differential is a differential up to a negligible element. -/
theorem ExactModAt.exists_total {i : ℕ} (h : K.ExactModAt i) {P : ℕ}
    (hP : ∀ p, P ≤ p → Subsingleton (K.N p (i + 1))) (x : ∀ p, K.N p (i + 1))
    (hx : ∀ p, K.D i x p ∈ K.Z p i) :
    ∃ y : ∀ p, K.N p (i + 2), ∀ p, x p - K.D (i + 1) y p ∈ K.Z p (i + 1) := by
  have key : ∀ k : ℕ, ∃ y : ∀ p, K.N p (i + 2), ∀ p < k, x p - K.D (i + 1) y p ∈ K.Z p (i + 1) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun p hp => by omega⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      -- the remaining total cochain has negligible components below `k`
      let x' : ∀ p, K.N p (i + 1) := x + -K.D (i + 1) y
      have hx' : ∀ p, K.D i x' p ∈ K.Z p i := fun p => by
        have e : K.D i x' = K.D i x := by
          rw [D_add, D_neg, D_D, neg_zero, add_zero]
        rw [e]; exact hx p
      have hlt : ∀ p < k, x' p ∈ K.Z p (i + 1) := fun p hp => by
        have := hy p hp; rwa [sub_eq_add_neg] at this
      have hv : K.v k i (x' k) ∈ K.Z k i := by
        have h1 := hx' k
        rcases k with _ | k
        · simpa [D, D₁] using h1
        · exact (add_mem_cancel_right (K.Z_δ _ _ _ (hlt k (by omega)))).mp h1
      have hδ : K.δ k i (x' k) + K.v (k + 1) i (x' (k + 1)) ∈ K.Z (k + 1) i := by
        rw [add_comm (K.δ k i (x' k)) (K.v (k + 1) i (x' (k + 1)))]
        exact hx' (k + 1)
      -- a correction that makes the component `k` negligible
      obtain ⟨z, hz⟩ : ∃ z : ∀ p, K.N p (i + 2), ∀ p < k + 1,
          x' p - K.D (i + 1) z p ∈ K.Z p (i + 1) := by
        rcases k with _ | k
        · obtain ⟨w, hw⟩ := h.zero (x' 0) hv ⟨_, hδ⟩
          refine ⟨Pi.single 0 w, fun p hp => ?_⟩
          obtain rfl : p = 0 := by omega
          rw [D_single_self]; exact hw
        · obtain ⟨u, w, hu, hw⟩ := h.succ k (x' (k + 1)) hv ⟨_, hδ⟩
          refine ⟨Pi.single k u + Pi.single (k + 1) w, fun p hp => ?_⟩
          rw [D_add, Pi.add_apply]
          rcases lt_trichotomy p k with h1 | rfl | h1
          · rw [D_single_of_lt _ _ h1, D_single_of_lt _ _ (by omega), add_zero, sub_zero]
            exact hlt p (by omega)
          · rw [D_single_self, D_single_of_lt _ _ (by omega), add_zero]
            exact sub_mem (hlt p (by omega)) hu
          · obtain rfl : p = k + 1 := by omega
            rw [D_single_succ, D_single_self, ← sub_sub]
            exact hw
      refine ⟨y + z, fun p hp => ?_⟩
      have h1 := hz p hp
      rw [D_add, Pi.add_apply, ← sub_sub]
      simpa [x', sub_eq_add_neg] using h1
  obtain ⟨y, hy⟩ := key P
  refine ⟨y, fun p => ?_⟩
  by_cases hp : p < P
  · exact hy p hp
  · have := hP p (by omega)
    rw [Subsingleton.elim (x p - K.D (i + 1) y p) 0]
    exact zero_mem _

end DoubleData

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## Quasi-isomorphisms of total complexes

A map of double complexes with finitely many nonzero rows that is bijective on the cohomology of
every row in positive indices, and injective on it in index zero, is bijective on the cohomology of
the total complexes in positive indices. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

namespace DoubleData

universe w

/- A map of double complexes. -/
structure Map (K L : DoubleData.{w}) where
  /- The maps. -/
  f : ∀ p i, K.N p i →+ L.N p i
  δ : ∀ p i x, L.δ p i (f p (i + 1) x) = f (p + 1) i (K.δ p i x)
  v : ∀ p i x, L.v p i (f p (i + 1) x) = f p i (K.v p i x)

variable {K L : DoubleData.{w}} (φ : Map K L)

/- The map commutes with the total differentials. -/
theorem Map.D_f (i : ℕ) (x : ∀ p, K.N p (i + 1)) (p : ℕ) :
    L.D i (fun p => φ.f p (i + 1) (x p)) p = φ.f p i (K.D i x p) := by
  rcases p with _ | p
  · simp only [D, D₁, add_zero, φ.v]
  · simp only [D, D₁, φ.v, φ.δ, map_add]

/- The map is bijective on the cohomology of every row in positive indices, and injective on it in
index zero. -/
structure Map.RowQuasiIso : Prop where
  surj : ∀ p i (y : L.N p (i + 1)), L.v p i y = 0 → ∃ x, K.v p i x = 0 ∧ ∃ w,
    φ.f p (i + 1) x = y + L.v p (i + 1) w
  inj₀ : ∀ p (x : K.N p 0), (∃ w, φ.f p 0 x = L.v p 0 w) → ∃ y, K.v p 0 y = x
  inj : ∀ p i (x : K.N p (i + 1)), K.v p i x = 0 → (∃ w, φ.f p (i + 1) x = L.v p (i + 1) w) →
    ∃ y, K.v p (i + 1) y = x

namespace Map

/- The terms of the mapping cone. -/
private def ConeN (_ : Map K L) (p : ℕ) : ℕ → Type w
  | 0 => L.N p 0
  | i + 1 => K.N p i × L.N p (i + 1)

/- The groups of the mapping cone. -/
private instance instAddCommGroupConeN (p i : ℕ) : AddCommGroup (φ.ConeN p i) :=
  match i with
  | 0 => inferInstanceAs (AddCommGroup (L.N p 0))
  | i + 1 => inferInstanceAs (AddCommGroup (K.N p i × L.N p (i + 1)))

/- The first differential of the mapping cone. -/
private def coneδ (p : ℕ) : ∀ i, φ.ConeN p (i + 1) →+ φ.ConeN (p + 1) i
  | 0 => (L.δ p 0).comp (AddMonoidHom.snd (K.N p 0) (L.N p 1))
  | i + 1 => (-(K.δ p i).comp (AddMonoidHom.fst (K.N p (i + 1)) (L.N p (i + 2)))).prod
      ((L.δ p (i + 1)).comp (AddMonoidHom.snd (K.N p (i + 1)) (L.N p (i + 2))))

/- The second differential of the mapping cone. -/
private def coneV (p : ℕ) : ∀ i, φ.ConeN p (i + 1) →+ φ.ConeN p i
  | 0 => (L.v p 0).comp (AddMonoidHom.snd (K.N p 0) (L.N p 1)) +
      (φ.f p 0).comp (AddMonoidHom.fst (K.N p 0) (L.N p 1))
  | i + 1 => (-(K.v p i).comp (AddMonoidHom.fst (K.N p (i + 1)) (L.N p (i + 2)))).prod
      ((L.v p (i + 1)).comp (AddMonoidHom.snd (K.N p (i + 1)) (L.N p (i + 2))) +
        (φ.f p (i + 1)).comp (AddMonoidHom.fst (K.N p (i + 1)) (L.N p (i + 2))))

/- The mapping cone. -/
private def cone : DoubleData.{w} where
  N := φ.ConeN
  δ p i := φ.coneδ p i
  v p i := φ.coneV p i
  δ_δ
    | p, 0, x => L.δ_δ p 0 _
    | p, i + 1, x => Prod.ext (by
        change -K.δ (p + 1) i (-K.δ p (i + 1) x.1) = 0
        rw [map_neg, neg_neg, K.δ_δ]) (L.δ_δ p (i + 1) _)
  v_v
    | p, 0, x => by
      change L.v p 0 (L.v p 1 x.2 + φ.f p 1 x.1) + φ.f p 0 (-K.v p 0 x.1) = 0
      rw [map_add, L.v_v, φ.v, map_neg, zero_add, add_neg_cancel]
    | p, i + 1, x => Prod.ext (by
        change -K.v p i (-K.v p (i + 1) x.1) = 0
        rw [map_neg, neg_neg, K.v_v]) (by
        change L.v p (i + 1) (L.v p (i + 2) x.2 + φ.f p (i + 2) x.1) +
          φ.f p (i + 1) (-K.v p (i + 1) x.1) = 0
        rw [map_add, L.v_v, φ.v, map_neg, zero_add, add_neg_cancel])
  anti
    | p, 0, x => by
      change L.δ p 0 (L.v p 1 x.2 + φ.f p 1 x.1) +
        (L.v (p + 1) 0 (L.δ p 1 x.2) + φ.f (p + 1) 0 (-K.δ p 0 x.1)) = 0
      rw [map_add, φ.δ, map_neg, add_add_add_comm, L.anti, add_neg_cancel, add_zero]
    | p, i + 1, x => Prod.ext (by
        change -K.δ p i (-K.v p (i + 1) x.1) + -K.v (p + 1) i (-K.δ p (i + 1) x.1) = 0
        rw [map_neg, map_neg, neg_neg, neg_neg, K.anti]) (by
        change L.δ p (i + 1) (L.v p (i + 2) x.2 + φ.f p (i + 2) x.1) +
          (L.v (p + 1) (i + 1) (L.δ p (i + 2) x.2) + φ.f (p + 1) (i + 1) (-K.δ p (i + 1) x.1)) = 0
        rw [map_add, φ.δ, map_neg, add_add_add_comm, L.anti, add_neg_cancel, add_zero])
  Z _ _ := ⊥
  Z_δ p i x hx := by rw [(AddSubgroup.mem_bot).mp hx, map_zero]; exact zero_mem _
  Z_v p i x hx := by rw [(AddSubgroup.mem_bot).mp hx, map_zero]; exact zero_mem _

/- If a map satisfies `RowQuasiIso`, the rows of its mapping cone are exact in positive indices. -/
private theorem cone_row_exact (h : φ.RowQuasiIso) (p i : ℕ) (x : φ.ConeN p (i + 1))
    (hx : φ.coneV p i x = 0) : ∃ w, φ.coneV p (i + 1) w = x := by
  obtain ⟨y, z⟩ := x
  -- first a preimage of `y`, then the rest is a cocycle in the target
  obtain ⟨hyz, y', hy'⟩ : L.v p i z + φ.f p i y = 0 ∧ ∃ y', K.v p i y' = y := by
    rcases i with _ | i
    · have hx : L.v p 0 z + φ.f p 0 y = 0 := hx
      exact ⟨hx, h.inj₀ p y ⟨-z, by rw [map_neg]; exact eq_neg_of_add_eq_zero_right hx⟩⟩
    · have h1 : -K.v p i y = 0 := congrArg Prod.fst hx
      have h2 : L.v p (i + 1) z + φ.f p (i + 1) y = 0 := congrArg Prod.snd hx
      exact ⟨h2, h.inj p i y (neg_eq_zero.mp h1)
        ⟨-z, by rw [map_neg]; exact eq_neg_of_add_eq_zero_right h2⟩⟩
  obtain ⟨c, hc, w, hw⟩ := h.surj p i (z + φ.f p (i + 1) y') (by
    rw [map_add, φ.v, hy', hyz])
  refine ⟨(-y' + c, -w), Prod.ext ?_ ?_⟩
  · change -K.v p i (-y' + c) = y
    rw [map_add, hc, map_neg, hy', add_zero, neg_neg]
  · change L.v p (i + 1) (-w) + φ.f p (i + 1) (-y' + c) = z
    rw [map_add, hw, map_neg, map_neg]; abel

private theorem cone_D_zero (x : ∀ p, φ.ConeN p 1) (p : ℕ) :
    φ.cone.D 0 x p = L.D 0 (fun p => (x p).2) p + φ.f p 0 (x p).1 := by
  rcases p with _ | p
  · change L.v 0 0 (x 0).2 + φ.f 0 0 (x 0).1 + 0 = L.v 0 0 (x 0).2 + 0 + _
    rw [add_zero, add_zero]
  · change L.v (p + 1) 0 (x (p + 1)).2 + φ.f (p + 1) 0 (x (p + 1)).1 + L.δ p 0 (x p).2 =
      L.v (p + 1) 0 (x (p + 1)).2 + L.δ p 0 (x p).2 + _
    abel

private theorem cone_D_succ (i : ℕ) (x : ∀ p, φ.ConeN p (i + 2)) (p : ℕ) :
    φ.cone.D (i + 1) x p = (-K.D i (fun p => (x p).1) p,
      L.D (i + 1) (fun p => (x p).2) p + φ.f p (i + 1) (x p).1) := by
  rcases p with _ | p
  · refine Prod.ext ?_ ?_
    · change -K.v 0 i (x 0).1 + 0 = -(K.v 0 i (x 0).1 + 0)
      rw [add_zero, add_zero]
    · change L.v 0 (i + 1) (x 0).2 + φ.f 0 (i + 1) (x 0).1 + 0 = L.v 0 (i + 1) (x 0).2 + 0 + _
      rw [add_zero, add_zero]
  · refine Prod.ext ?_ ?_
    · change -K.v (p + 1) i (x (p + 1)).1 + -K.δ p i (x p).1 =
        -(K.v (p + 1) i (x (p + 1)).1 + K.δ p i (x p).1)
      abel
    · change L.v (p + 1) (i + 1) (x (p + 1)).2 + φ.f (p + 1) (i + 1) (x (p + 1)).1 +
        L.δ p (i + 1) (x p).2 = L.v (p + 1) (i + 1) (x (p + 1)).2 + L.δ p (i + 1) (x p).2 + _
      abel

variable {P : ℕ}

private theorem cone_exact (h : φ.RowQuasiIso) (hK : ∀ p, P ≤ p → ∀ i, Subsingleton (K.N p i))
    (hL : ∀ p, P ≤ p → ∀ i, Subsingleton (L.N p i)) (i : ℕ) (x : ∀ p, φ.ConeN p (i + 1))
    (hx : ∀ p, φ.cone.D i x p = 0) : ∃ y : ∀ p, φ.ConeN p (i + 2), ∀ p,
      φ.cone.D (i + 1) y p = x p := by
  have hE : φ.cone.ExactModAt i := by
    constructor
    · rintro x hx -
      obtain ⟨w, hw⟩ := φ.cone_row_exact h 0 i x hx
      exact ⟨w, (AddSubgroup.mem_bot).mpr (sub_eq_zero.mpr hw.symm)⟩
    · rintro p x hx -
      obtain ⟨w, hw⟩ := φ.cone_row_exact h (p + 1) i x hx
      refine ⟨0, w, (AddSubgroup.mem_bot).mpr (map_zero _), (AddSubgroup.mem_bot).mpr ?_⟩
      rw [map_zero, sub_zero]
      exact sub_eq_zero.mpr hw.symm
  obtain ⟨y, hy⟩ := hE.exists_total (P := P) (fun p hp => by
    have := hK p hp i
    have := hL p hp (i + 1)
    exact inferInstanceAs (Subsingleton (K.N p i × L.N p (i + 1)))) x fun p => by
      rw [hx p]; exact zero_mem _
  exact ⟨y, fun p => (sub_eq_zero.mp ((AddSubgroup.mem_bot).mp (hy p))).symm⟩

/- Let a map satisfy `RowQuasiIso`, and let both double complexes have finitely many nonzero rows.
In positive indices, cocycles of the total complex of the target come from cocycles of the total
complex of the source, up to coboundaries. -/
theorem RowQuasiIso.exists_tot_lift (h : φ.RowQuasiIso)
    (hK : ∀ p, P ≤ p → ∀ i, Subsingleton (K.N p i)) (hL : ∀ p, P ≤ p → ∀ i, Subsingleton (L.N p i))
    (i : ℕ) (y : ∀ p, L.N p (i + 1)) (hy : L.D i y = 0) : ∃ x : ∀ p, K.N p (i + 1), K.D i x = 0 ∧
      ∃ w : ∀ p, L.N p (i + 2), ∀ p, φ.f p (i + 1) (x p) = y p + L.D (i + 1) w p := by
  obtain ⟨z, hz⟩ := φ.cone_exact h hK hL i (fun p => ((0, y p) : K.N p i × L.N p (i + 1)))
    fun p => by
      rcases i with _ | i
      · refine (φ.cone_D_zero _ p).trans ?_
        change L.D 0 y p + φ.f p 0 0 = 0
        rw [map_zero, add_zero]; exact congrFun hy p
      · refine (φ.cone_D_succ i _ p).trans (Prod.ext ?_ ?_)
        · change -K.D i (0 : ∀ p, K.N p (i + 1)) p = 0
          rw [D_zero, Pi.zero_apply, neg_zero]
        · change L.D (i + 1) y p + φ.f p (i + 1) 0 = 0
          rw [map_zero, add_zero]; exact congrFun hy p
  have h1 := fun p => (φ.cone_D_succ i z p).symm.trans (hz p)
  refine ⟨fun p => (z p).1, funext fun p => neg_eq_zero.mp (congrArg Prod.fst (h1 p)),
    fun p => -(z p).2, fun p => ?_⟩
  have h2 : L.D (i + 1) (fun p => (z p).2) p + φ.f p (i + 1) (z p).1 = y p :=
    congrArg Prod.snd (h1 p)
  rw [show L.D (i + 1) (fun p => -(z p).2) p = -L.D (i + 1) (fun p => (z p).2) p from
    congrFun (L.D_neg (i + 1) fun p => (z p).2) p, ← h2]
  abel

/- Under the same conditions, cocycles of the total complex of the source in positive indices that
become coboundaries in the target are coboundaries. -/
theorem RowQuasiIso.exists_tot_eq (h : φ.RowQuasiIso)
    (hK : ∀ p, P ≤ p → ∀ i, Subsingleton (K.N p i)) (hL : ∀ p, P ≤ p → ∀ i, Subsingleton (L.N p i))
    (i : ℕ) (x : ∀ p, K.N p (i + 1)) (hx : K.D i x = 0) (w : ∀ p, L.N p (i + 2))
    (hw : ∀ p, φ.f p (i + 1) (x p) = L.D (i + 1) w p) : ∃ y : ∀ p, K.N p (i + 2),
      K.D (i + 1) y = x := by
  obtain ⟨z, hz⟩ := φ.cone_exact h hK hL (i + 1)
    (fun p => ((x p, -w p) : K.N p (i + 1) × L.N p (i + 2))) fun p => by
      refine (φ.cone_D_succ i _ p).trans (Prod.ext ?_ ?_)
      · change -K.D i x p = 0
        rw [hx, Pi.zero_apply, neg_zero]
      · change L.D (i + 1) (-w) p + φ.f p (i + 1) (x p) = 0
        rw [D_neg, hw, Pi.neg_apply, neg_add_cancel]
  refine ⟨fun p => -(z p).1, funext fun p => ?_⟩
  have h1 : -K.D (i + 1) (fun p => (z p).1) p = x p :=
    congrArg Prod.fst ((φ.cone_D_succ (i + 1) z p).symm.trans (hz p))
  rw [← h1]
  exact congrFun (K.D_neg (i + 1) fun p => (z p).1) p

end Map

end DoubleData

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## Systems over the finite sets with injections

A system of modules over a diagram of rings that is indexed by the finite sets `Fin n` and their
injections has a cochain complex of elements that change sign under permutations. If the rings have
elements of trace one, these elements are the image of a projector. -/

open CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

open AlternatingCochains BoundedFamily ProductCriterion

universe v

/- The finite sets `Fin n`, with injections as arrows. -/
structure Inj where
  /- The number of elements. -/
  n : ℕ

/- The category of the finite sets `Fin n` with injections. -/
instance instCategoryInj : Category.{0} Inj where
  Hom p q := {f : Fin p.n → Fin q.n // Function.Injective f}
  id _ := ⟨id, Function.injective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩

/- Only finitely many injections end at a finite set. -/
instance instFiniteHomInj (q : Inj) : Finite (Σ p : Inj, p ⟶ q) := by
  let F : (Σ p : Inj, p ⟶ q) → Σ k : Fin (q.n + 1), (Fin k → Fin q.n) := fun f =>
    ⟨⟨f.1.n, Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_injective f.2.1 f.2.2)⟩, f.2.1⟩
  refine Finite.of_injective F ?_
  rintro ⟨⟨p⟩, f⟩ ⟨⟨p'⟩, f'⟩ h
  obtain rfl : p = p' := congrArg (fun x => (x.1 : ℕ)) h
  obtain rfl : f = f' := Subtype.ext (by simpa [F] using h)
  rfl

/- A permutation as an arrow. -/
def perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (⟨n⟩ : Inj) ⟶ ⟨n⟩ := ⟨σ, σ.injective⟩

variable {C : RingDiagram.{v} Inj}

namespace SysSeq

/- The system of abelian groups in one degree. -/
def inj (X : SysSeq C) (i : ℕ) : InjSys.{v} where
  M n := (X.X ⟨n⟩).X i
  pull φ hφ := X.map ⟨φ, hφ⟩ i
  pull_id x := X.map_id i x
  pull_pull φ hφ ψ hψ x := X.map_map ⟨φ, hφ⟩ ⟨ψ, hψ⟩ i x

variable (X : SysSeq C)

/- The differential between consecutive finite sets commutes with the one of the complexes. -/
private theorem inj_d_d (n i : ℕ) (x : (X.X ⟨n⟩).X (i + 1)) :
    (X.inj i).d n ((X.X ⟨n⟩).d i x) = (X.X ⟨n + 1⟩).d i ((X.inj (i + 1)).d n x) := by
  refine ((X.inj i).d_apply n _).trans (Eq.trans ?_
    (congrArg ((X.X ⟨n + 1⟩).d i) ((X.inj (i + 1)).d_apply n x)).symm)
  refine Eq.trans ?_ (map_sum ((X.X ⟨n + 1⟩).d i) _ _).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (congrArg _ (X.map_d _ i x)).trans (map_zsmul ((X.X ⟨n + 1⟩).d i) _ _).symm

/- The complex of systems without its last term. -/
def tail : SysSeq C where
  X p := { X := fun i => (X.X p).X (i + 1), d := fun i => (X.X p).d (i + 1),
           d_d := fun i x => (X.X p).d_d (i + 1) x }
  map f i := X.map f (i + 1)
  map_smul f i := X.map_smul f (i + 1)
  map_id i := X.map_id (i + 1)
  map_map f g i := X.map_map f g (i + 1)
  map_d f i := X.map_d f (i + 1)

/- The complex of systems without its last `n` terms. -/
def tailN (X : SysSeq C) : ℕ → SysSeq C
  | 0 => X
  | n + 1 => (X.tailN n).tail

end SysSeq

/- Elements of trace one in the rings of the diagram. -/
structure Trace (C : RingDiagram.{v} Inj) where
  /- The elements. -/
  e : ∀ n, C.C ⟨n⟩
  sum : ∀ n, ∑ σ : Equiv.Perm (Fin n), C.map (perm σ) (e n) = 1

variable (E : Trace C) (X : SysSeq C)

/- The projector to the elements that change sign under permutations. -/
noncomputable def Trace.π (n i : ℕ) : (X.X ⟨n⟩).X i →+ (X.X ⟨n⟩).X i :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
    (X.map (perm σ) i).comp (DistribSMul.toAddMonoidHom ((X.X ⟨n⟩).X i) (E.e n))

/- The projector on an element. -/
theorem Trace.π_apply {n i : ℕ} (x : (X.X ⟨n⟩).X i) : E.π X n i x =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • X.map (perm σ) i (E.e n • x) :=
  AddMonoidHom.finsetSum_apply _ _ _

/- The projector takes values in the elements that change sign. -/
theorem Trace.π_mem {n i : ℕ} (x : (X.X ⟨n⟩).X i) : E.π X n i x ∈ (X.inj i).sgn n := by
  intro τ
  suffices h : X.map (perm τ) i (E.π X n i x) = (Equiv.Perm.sign τ : ℤ) • E.π X n i x from h
  rw [E.π_apply, map_sum, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun σ _ => ?_).trans (Equiv.sum_comp (Equiv.mulLeft τ)
    fun σ => (Equiv.Perm.sign τ : ℤ) • (Equiv.Perm.sign σ : ℤ) • X.map (perm σ) i (E.e n • x))
  rw [map_zsmul, X.map_map, smul_smul, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul,
    ← mul_assoc, Int.units_coe_mul_self, one_mul]
  rfl

/- The projector is the identity on the elements that change sign. -/
theorem Trace.π_eq {n i : ℕ} {x : (X.X ⟨n⟩).X i} (hx : x ∈ (X.inj i).sgn n) :
    E.π X n i x = x := by
  rw [E.π_apply]
  have h : ∀ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • X.map (perm σ) i (E.e n • x) =
      C.map (perm σ) (E.e n) • x := fun σ => by
    have h1 : X.map (perm σ) i x = (Equiv.Perm.sign σ : ℤ) • x := hx σ
    rw [X.map_smul, h1, smul_comm, smul_smul, Int.units_coe_mul_self, one_smul]
  rw [Finset.sum_congr rfl fun σ _ => h σ, ← Finset.sum_smul, E.sum, one_smul]

/- The projector commutes with the differential. -/
theorem Trace.π_d {n i : ℕ} (x : (X.X ⟨n⟩).X (i + 1)) :
    E.π X n i ((X.X ⟨n⟩).d i x) = (X.X ⟨n⟩).d i (E.π X n (i + 1) x) := by
  rw [E.π_apply, E.π_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, ← map_smul ((X.X ⟨n⟩).d i) (E.e n) x, X.map_d]

/- The projector commutes with quasi-isomorphisms of systems. -/
private theorem Trace.π_natural {Y X : SysSeq C} (Q : SysQIso Y X) {n i : ℕ} (x : (Y.X ⟨n⟩).X i) :
    E.π X n i ((Q.q ⟨n⟩).f i x) = (Q.q ⟨n⟩).f i (E.π Y n i x) := by
  rw [E.π_apply, E.π_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, ← map_smul ((Q.q ⟨n⟩).f i) (E.e n) x, Q.natural]

/- Subrings that the maps of the diagram respect. -/
structure SubDiagram (C : RingDiagram.{v} Inj) where
  /- The subrings. -/
  R : ∀ p, Subring (C.C p)
  map_mem : ∀ {p q : Inj} (f : p ⟶ q), ∀ r ∈ R p, C.map f r ∈ R q

variable (S : SubDiagram C) {X} {I : Type*}

/- The maps of a system preserve bounded families. -/
private theorem SubDiagram.bdd_map {p q : Inj} (f : p ⟶ q) {i : ℕ} {x : I → (X.X p).X i}
    (hx : Bdd (S.R p) x) : Bdd (S.R q) fun j => X.map f i (x j) := by
  let g : (X.X p).X i →ₛₗ[C.map f] (X.X q).X i :=
    { toFun := X.map f i
      map_add' := map_add _
      map_smul' := X.map_smul f i }
  exact Bdd.map (S.map_mem f) g hx

/- Signed sums of bounded families are bounded. -/
private theorem bdd_sum {p : Inj} {i : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (x : ι → I → (X.X p).X i) (hx : ∀ k ∈ s, Bdd (S.R p) (x k)) :
    Bdd (S.R p) fun j => ∑ k ∈ s, c k • x k j := by
  have h : (fun j => ∑ k ∈ s, c k • x k j) = ∑ k ∈ s, c k • x k := by
    funext j; simp
  rw [h]
  exact sum_mem (S := (bdd (S.R p) ((X.X p).X i) I)) fun k hk => zsmul_mem (hx k hk) (c k)

/- The differential between consecutive finite sets, with values in the module. -/
def SysSeq.δ (X : SysSeq C) (n i : ℕ) : (X.X ⟨n⟩).X i →+ (X.X ⟨n + 1⟩).X i := (X.inj i).d n

/- The differential between consecutive finite sets preserves bounded families. -/
private theorem SubDiagram.bdd_δ {n i : ℕ} {x : I → (X.X ⟨n⟩).X i} (hx : Bdd (S.R ⟨n⟩) x) :
    Bdd (S.R ⟨n + 1⟩) fun j => X.δ n i (x j) := by
  have h := bdd_sum S (X := X) (Finset.univ : Finset (Fin (n + 1))) (fun k => (-1) ^ (k : ℕ))
    (fun k j => X.map ⟨k.succAbove, Fin.succAbove_right_injective⟩ i (x j))
    fun k _ => S.bdd_map _ hx
  convert h using 2 with j
  exact (X.inj i).d_apply _ _

/- The projector preserves bounded families. -/
theorem SubDiagram.bdd_π {n i : ℕ} {x : I → (X.X ⟨n⟩).X i} (hx : Bdd (S.R ⟨n⟩) x) :
    Bdd (S.R ⟨n⟩) fun j => E.π X n i (x j) := by
  have h := bdd_sum S (X := X) (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => (Equiv.Perm.sign σ : ℤ)) (fun σ j => X.map (perm σ) i (E.e n • x j))
    fun σ _ => S.bdd_map _ (Bdd.map (φ := RingHom.id _) (fun _ h => h)
      (LinearMap.lsmul (C.C ⟨n⟩) ((X.X ⟨n⟩).X i) (E.e n)) hx)
  convert h using 2 with j
  exact E.π_apply X _

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

end

@[expose] public section

/-! ## Comparison of boundedness for complexes of systems

A complex of systems over the finite sets with injections has the *comparison property* for a
diagram of subrings if the following holds in positive indices, at every nonempty finite set. Let a
bounded family of cycles change sign under permutations, and let its differential be bounded over
the subrings, up to boundaries. Then the family is bounded over the subrings, up to boundaries and
the differential of a bounded family of such cycles at the set with one element less. If the rings
have elements of trace one, quasi-isomorphisms of complexes of systems preserve and reflect this
property. -/

open CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

open AlternatingCochains BoundedFamily ProductCriterion

universe v

variable {C : RingDiagram.{v} Inj}

/- Families that are bounded over the subrings, up to boundaries. -/
def SubDiagram.Negl (S : SubDiagram C) (X : SysSeq C) {n i : ℕ} {I : Type v}
    (x : I → (X.X ⟨n⟩).X i) : Prop :=
  ∃ (z : I → (X.X ⟨n⟩).X i) (w : I → (X.X ⟨n⟩).X (i + 1)), Bdd (S.R ⟨n⟩) z ∧
    ∀ j, x j = z j + (X.X ⟨n⟩).d i (w j)

/- The comparison property. -/
def SubDiagram.Comparison (S : SubDiagram C) (X : SysSeq C) : Prop :=
  ∀ (I : Type v) (n i : ℕ) (x : I → (X.X ⟨n + 1⟩).X (i + 1)),
    Bdd (⊤ : Subring (C.C ⟨n + 1⟩)) x → (∀ j, (X.X ⟨n + 1⟩).d i (x j) = 0) →
      (∀ j, x j ∈ (X.inj (i + 1)).sgn (n + 1)) →
        S.Negl X (fun j => X.δ (n + 1) (i + 1) (x j)) →
          ∃ y : I → (X.X ⟨n⟩).X (i + 1), Bdd (⊤ : Subring (C.C ⟨n⟩)) y ∧
            (∀ j, (X.X ⟨n⟩).d i (y j) = 0) ∧ (∀ j, y j ∈ (X.inj (i + 1)).sgn n) ∧
              S.Negl X fun j => x j - X.δ n (i + 1) (y j)

variable {S : SubDiagram C} {X Y : SysSeq C} {I : Type v}

private theorem SubDiagram.Negl.add_d {n i : ℕ} {x : I → (X.X ⟨n⟩).X i} (h : S.Negl X x)
    (w : I → (X.X ⟨n⟩).X (i + 1)) : S.Negl X fun j => x j + (X.X ⟨n⟩).d i (w j) := by
  obtain ⟨z, u, hz, h⟩ := h
  exact ⟨z, fun j => u j + w j, hz, fun j => by beta_reduce; rw [h, map_add, add_assoc]⟩

/- The differential between consecutive finite sets commutes with the one of the complexes. -/
theorem SysSeq.δ_d (X : SysSeq C) (n i : ℕ) (x : (X.X ⟨n⟩).X (i + 1)) :
    X.δ n i ((X.X ⟨n⟩).d i x) = (X.X ⟨n + 1⟩).d i (X.δ n (i + 1) x) := X.inj_d_d n i x

/- The differential squares to zero. -/
theorem SysSeq.δ_δ (X : SysSeq C) (n i : ℕ) (x : (X.X ⟨n⟩).X i) :
    X.δ (n + 1) i (X.δ n i x) = 0 := (X.inj i).d_d n x

/- The differential between consecutive finite sets commutes with quasi-isomorphisms of systems. -/
private theorem SysQIso.f_δ (Q : SysQIso Y X) {n i : ℕ} (x : (Y.X ⟨n⟩).X i) :
    X.δ n i ((Q.q ⟨n⟩).f i x) = (Q.q ⟨n + 1⟩).f i (Y.δ n i x) := by
  refine ((X.inj i).d_apply n _).trans (Eq.trans ?_
    (congrArg ((Q.q ⟨n + 1⟩).f i) ((Y.inj i).d_apply n x)).symm)
  refine Eq.trans ?_ (map_sum ((Q.q ⟨n + 1⟩).f i) _ _).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (congrArg _ (Q.natural _ i x)).trans (map_zsmul ((Q.q ⟨n + 1⟩).f i) _ _).symm

/- Quasi-isomorphisms of systems preserve the elements that change sign. -/
private theorem SysQIso.f_mem_sgn (Q : SysQIso Y X) {n i : ℕ} {x : (Y.X ⟨n⟩).X i}
    (hx : x ∈ (Y.inj i).sgn n) : (Q.q ⟨n⟩).f i x ∈ (X.inj i).sgn n := fun σ =>
  (Q.natural (perm σ) i x).trans ((congrArg _ (hx σ)).trans (map_zsmul ((Q.q ⟨n⟩).f i) _ _))

/- In positive indices, bounded families of cycles lift along quasi-isomorphisms, up to
boundaries. -/
private theorem qIso_exists_bdd_lift {k : Type v}
    [CommRing k]
    {M N : ModSeq k} (q : ModSeq.QIso M N) {R : Subring k} {i : ℕ} {y : I → N.X (i + 1)}
    (hy : Bdd R y) (hc : ∀ j, N.d i (y j) = 0) :
    ∃ (x : I → M.X (i + 1)) (w : I → N.X (i + 2)), Bdd R x ∧ (∀ j, M.d i (x j) = 0) ∧
      ∀ j, y j = q.f (i + 1) (x j) + N.d (i + 1) (w j) := by
  let g : (LinearMap.ker (M.d i) × N.X (i + 2)) →ₗ[k] LinearMap.ker (N.d i) :=
    (((q.f (i + 1)) ∘ₗ (LinearMap.ker (M.d i)).subtype).coprod (N.d (i + 1))).codRestrict _
      fun p => by
        change N.d i (q.f (i + 1) p.1 + N.d (i + 1) p.2) = 0
        rw [map_add, N.d_d, q.comm, show M.d i p.1 = 0 from p.1.2, map_zero, add_zero]
  have hg : Function.Surjective g := fun y => by
    obtain ⟨p, hp, w, hw⟩ := q.surj (i + 1) y.1 y.2
    refine ⟨(⟨p, hp⟩, -w), Subtype.ext ?_⟩
    change q.f (i + 1) p + N.d (i + 1) (-w) = y
    rw [hw, map_neg, add_neg_cancel_right]
  have hy' : Bdd R fun j => (⟨y j, hc j⟩ : LinearMap.ker (N.d i)) :=
    Bdd.of_injective (LinearMap.ker (N.d i)).subtype Subtype.val_injective hy
  obtain ⟨x, hx, h⟩ := hy'.exists_lift g hg
  let p : (LinearMap.ker (M.d i) × N.X (i + 2)) →ₗ[k] M.X (i + 1) :=
    (LinearMap.ker (M.d i)).subtype ∘ₗ LinearMap.fst k _ _
  refine ⟨fun j => (x j).1, fun j => (x j).2, hx.map_linear p, fun j => (x j).1.2,
      fun j => (congrArg Subtype.val (congrFun h j)).symm⟩

/- Quasi-isomorphisms preserve negligible families. -/
private theorem SubDiagram.Negl.map (Q : SysQIso Y X) {n i : ℕ} {x : I → (Y.X ⟨n⟩).X i}
    (h : S.Negl Y x) : S.Negl X fun j => (Q.q ⟨n⟩).f i (x j) := by
  obtain ⟨z, w, hz, h⟩ := h
  refine ⟨fun j => (Q.q ⟨n⟩).f i (z j), fun j => (Q.q ⟨n⟩).f (i + 1) (w j),
    hz.map_linear ((Q.q ⟨n⟩).f i), fun j => ?_⟩
  beta_reduce
  rw [h, map_add, (Q.q ⟨n⟩).comm]

/- In positive indices, quasi-isomorphisms reflect negligible families of cycles. -/
private theorem SubDiagram.Negl.of_map (Q : SysQIso Y X) {n i : ℕ} {x : I → (Y.X ⟨n⟩).X (i + 1)}
    (hx : ∀ j, (Y.X ⟨n⟩).d i (x j) = 0) (h : S.Negl X fun j => (Q.q ⟨n⟩).f (i + 1) (x j)) :
    S.Negl Y x := by
  obtain ⟨z, w, hz, h⟩ := h
  beta_reduce at h
  obtain ⟨z', w', hz', hc, h'⟩ := qIso_exists_bdd_lift (Q.q ⟨n⟩) hz fun j => by
    have h1 : z j = (Q.q ⟨n⟩).f (i + 1) (x j) - (X.X ⟨n⟩).d (i + 1) (w j) := by
      rw [h, add_sub_cancel_right]
    rw [h1, map_sub, (Q.q ⟨n⟩).comm, hx, map_zero, (X.X ⟨n⟩).d_d, sub_zero]
  have key : ∀ j, ∃ q, (Y.X ⟨n⟩).d (i + 1) q = x j - z' j := fun j => by
    refine (Q.q ⟨n⟩).inj (i + 1) _ ?_ ⟨w' j + w j, ?_⟩
    · change (Y.X ⟨n⟩).d i (x j - z' j) = 0
      rw [map_sub, hx, hc, sub_zero]
    · rw [map_sub, h, h', map_add]; abel
  choose q hq using key
  exact ⟨z', q, hz', fun j => by rw [hq, add_sub_cancel]⟩

/- If the rings have elements of trace one, bounded families of cycles that change sign lift along
quasi-isomorphisms in positive indices, up to boundaries. -/
private theorem exists_sgn_lift (E : Trace C) (Q : SysQIso Y X) {n i : ℕ}
    {y : I → (X.X ⟨n⟩).X (i + 1)} (hy : Bdd (⊤ : Subring (C.C ⟨n⟩)) y)
    (hc : ∀ j, (X.X ⟨n⟩).d i (y j) = 0) (hs : ∀ j, y j ∈ (X.inj (i + 1)).sgn n) :
    ∃ (x : I → (Y.X ⟨n⟩).X (i + 1)) (w : I → (X.X ⟨n⟩).X (i + 2)),
      Bdd (⊤ : Subring (C.C ⟨n⟩)) x ∧ (∀ j, (Y.X ⟨n⟩).d i (x j) = 0) ∧
        (∀ j, x j ∈ (Y.inj (i + 1)).sgn n) ∧
          ∀ j, y j = (Q.q ⟨n⟩).f (i + 1) (x j) + (X.X ⟨n⟩).d (i + 1) (w j) := by
  obtain ⟨x, w, hx, hxc, h⟩ := qIso_exists_bdd_lift (Q.q ⟨n⟩) hy hc
  let T : SubDiagram C := ⟨fun _ => ⊤, fun _ _ _ => trivial⟩
  refine ⟨fun j => E.π Y n (i + 1) (x j), fun j => E.π X n (i + 2) (w j), T.bdd_π E hx,
    fun j => ?_, fun j => E.π_mem Y _, fun j => ?_⟩
  · rw [← E.π_d, hxc, map_zero]
  · rw [← E.π_d, ← E.π_natural Q, ← map_add, ← h, E.π_eq X (hs j)]

/- If the rings have elements of trace one, the comparison property passes to the source of a
quasi-isomorphism. -/
theorem SubDiagram.Comparison.of_source (E : Trace C) (Q : SysQIso Y X) (h : S.Comparison X) :
    S.Comparison Y := by
  intro I n i x hx hc hs hδ
  obtain ⟨y, hy, hyc, hys, hn⟩ := h I n i (fun j => (Q.q ⟨n + 1⟩).f (i + 1) (x j))
    (hx.map_linear ((Q.q ⟨n + 1⟩).f (i + 1))) (fun j => by rw [(Q.q _).comm, hc, map_zero])
    (fun j => Q.f_mem_sgn (hs j)) (by simpa only [Q.f_δ] using hδ.map Q)
  obtain ⟨y', w, hy', hyc', hys', e⟩ := exists_sgn_lift E Q hy hyc hys
  refine ⟨y', hy', hyc', hys', SubDiagram.Negl.of_map Q (fun j => ?_) ?_⟩
  · rw [map_sub, hc, ← Y.δ_d, hyc', map_zero, sub_zero]
  · convert hn.add_d fun j => X.δ n (i + 2) (w j) using 2 with j
    rw [e, map_add, X.δ_d, map_sub, Q.f_δ]; abel

/- If the rings have elements of trace one, the comparison property passes to the target of a
quasi-isomorphism. -/
theorem SubDiagram.Comparison.of_target (E : Trace C) (Q : SysQIso Y X) (h : S.Comparison Y) :
    S.Comparison X := by
  intro I n i x hx hc hs hδ
  obtain ⟨x', w, hx', hxc, hxs, e⟩ := exists_sgn_lift E Q hx hc hs
  obtain ⟨y, hy, hyc, hys, hn⟩ := h I n i x' hx' hxc hxs
    (SubDiagram.Negl.of_map Q (fun j => by rw [← Y.δ_d, hxc, map_zero]) (by
      convert hδ.add_d fun j => -X.δ (n + 1) (i + 2) (w j) using 2 with j
      rw [e, map_add, X.δ_d, Q.f_δ, map_neg, add_neg_cancel_right]))
  refine ⟨fun j => (Q.q ⟨n⟩).f (i + 1) (y j), hy.map_linear ((Q.q ⟨n⟩).f (i + 1)),
    fun j => by rw [(Q.q _).comm, hyc, map_zero], fun j => Q.f_mem_sgn (hys j), ?_⟩
  convert (hn.map Q).add_d w using 2 with j
  rw [e, map_sub, Q.f_δ]; abel

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

end

@[expose] public section

/-! ## The double complex of bounded families

Let `X` be a complex of systems over the finite sets with injections that has the comparison
property and is exact in positive indices at the empty set, and let the rings have elements of trace
one. The bounded families of elements that change sign under permutations form a double complex. In
positive indices, its cohomology for the differential of the complexes is then exact for the
differential between the finite sets, modulo the families that are bounded over the subrings. -/

open CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

open AlternatingCochains BoundedFamily ProductCriterion

universe v

variable {C : RingDiagram.{v} Inj}

/- Bounded families of boundaries are the boundaries of bounded families. -/
private theorem exists_bdd_preimage {k : Type v} [CommRing k] (M : ModSeq k) {R : Subring k} {i : ℕ}
    {I : Type v} {y : I → M.X i} (hy : Bdd R y) (h : ∀ j, ∃ w, M.d i w = y j) :
    ∃ w : I → M.X (i + 1), Bdd R w ∧ ∀ j, M.d i (w j) = y j := by
  have hy' : Bdd R fun j => (⟨y j, h j⟩ : LinearMap.range (M.d i)) :=
    Bdd.of_injective (LinearMap.range (M.d i)).subtype Subtype.val_injective hy
  obtain ⟨w, hw, e⟩ := hy'.exists_lift (M.d i).rangeRestrict (M.d i).surjective_rangeRestrict
  exact ⟨w, hw, fun j => congrArg Subtype.val (congrFun e j)⟩

/- The comparison property passes to the complex without its last term. -/
private theorem SubDiagram.Comparison.tailN {S : SubDiagram C} {X : SysSeq C} (h : S.Comparison X) :
    ∀ p, S.Comparison (X.tailN p)
  | 0 => h
  | p + 1 => fun I n i => SubDiagram.Comparison.tailN h p I n (i + 1)

variable (X : SysSeq C)

/- The bounded families of elements that change sign under permutations. -/
private def SysSeq.bddSgn (I : Type v) (n i : ℕ) : AddSubgroup (I → (X.X ⟨n⟩).X i) where
  carrier := {x | Bdd (⊤ : Subring (C.C ⟨n⟩)) x ∧ ∀ j, x j ∈ (X.inj i).sgn n}
  zero_mem' := ⟨bdd_zero _, fun _ => zero_mem ((X.inj i).sgn n)⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, fun j => add_mem (hx.2 j) (hy.2 j)⟩
  neg_mem' hx := ⟨hx.1.neg, fun j => neg_mem (hx.2 j)⟩

/- The subrings that contain everything. -/
def topSub (C : RingDiagram.{v} Inj) : SubDiagram C := ⟨fun _ => ⊤, fun _ _ _ => trivial⟩

/- The differential between consecutive finite sets on bounded families. -/
private def SysSeq.bddδ (I : Type v) (n i : ℕ) : X.bddSgn I n i →+ X.bddSgn I (n + 1) i where
  toFun x := ⟨fun j => X.δ n i (x.1 j), (topSub C).bdd_δ x.2.1, fun j =>
    InjSys.d_mem_sgn (F := X.inj i) (x.2.2 j)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (X.δ n i))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (X.δ n i) _ _)

/- The differential of the complexes preserves the elements that change sign. -/
theorem SysSeq.d_mem_sgn {n i : ℕ} {x : (X.X ⟨n⟩).X (i + 1)} (hx : x ∈ (X.inj (i + 1)).sgn n) :
    (X.X ⟨n⟩).d i x ∈ (X.inj i).sgn n := fun σ =>
  (X.map_d (perm σ) i x).trans ((congrArg _ (hx σ)).trans (map_zsmul ((X.X ⟨n⟩).d i) _ _))

/- The signed differential of the complexes on bounded families. -/
private def SysSeq.bddV (I : Type v) (n i : ℕ) : X.bddSgn I n (i + 1) →+ X.bddSgn I n i where
  toFun x := ⟨fun j => (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (x.1 j),
    zsmul_mem (S := AddSubgroup (I → (X.X ⟨n⟩).X i)) (K := (bdd _ _ I).toAddSubgroup)
      (x.2.1.map_linear ((X.X ⟨n⟩).d i)) _,
    fun j => zsmul_mem (X.d_mem_sgn (x.2.2 j)) _⟩
  map_zero' := Subtype.ext (funext fun _ => by
    change (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i 0 = 0
    rw [map_zero, smul_zero])
  map_add' x y := Subtype.ext (funext fun j => by
    change (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (x.1 j + y.1 j) =
      (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (x.1 j) + (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (y.1 j)
    rw [map_add, smul_add])

/- The double complex of bounded families, with the families bounded over the subrings as
negligible elements. -/
private def SysSeq.bddDouble (S : SubDiagram C) (I : Type v) : DoubleData.{v} where
  N p i := (X.tailN p).bddSgn I p i
  δ p i := (X.tailN p).bddδ I p (i + 1)
  v p i := (X.tailN p).bddV I p i
  δ_δ p i x := Subtype.ext (funext fun j => (X.tailN p).δ_δ p (i + 2) (x.1 j))
  v_v p i x := Subtype.ext (funext fun j => by
    change (-1 : ℤ) ^ p • ((X.tailN p).X ⟨p⟩).d i
      ((-1 : ℤ) ^ p • ((X.tailN p).X ⟨p⟩).d (i + 1) (x.1 j)) = 0
    rw [map_zsmul, ((X.tailN p).X ⟨p⟩).d_d, smul_zero, smul_zero])
  anti p i x := Subtype.ext (funext fun j => by
    change (X.tailN p).δ p (i + 1) ((-1 : ℤ) ^ p • ((X.tailN p).X ⟨p⟩).d (i + 1) (x.1 j)) +
      (-1 : ℤ) ^ (p + 1) • ((X.tailN p).X ⟨p + 1⟩).d (i + 1)
        ((X.tailN p).δ p (i + 2) (x.1 j)) = 0
    rw [map_zsmul, (X.tailN p).δ_d, pow_succ, mul_neg_one, neg_smul, add_neg_cancel])
  Z p i := ((bdd (S.R ⟨p⟩) (((X.tailN p).X ⟨p⟩).X i) I).toAddSubgroup).comap
    ((X.tailN p).bddSgn I p i).subtype
  Z_δ p i x hx := S.bdd_δ hx
  Z_v p i x hx := zsmul_mem (S := AddSubgroup (I → ((X.tailN p).X ⟨p⟩).X i))
    (K := (bdd _ _ I).toAddSubgroup) (hx.map_linear (((X.tailN p).X ⟨p⟩).d i)) _

section Exact

variable {I : Type v}

private theorem bdd_sub {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {R : Subring k}
    {x y : I → M} (hx : Bdd R x) (hy : Bdd R y) : Bdd R fun j => x j - y j := by
  simpa only [sub_eq_add_neg] using! hx.add hy.neg

private theorem bdd_zsmul {k M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {R : Subring k}
    {x : I → M} (hx : Bdd R x) (c : ℤ) : Bdd R fun j => c • x j :=
  zsmul_mem (S := AddSubgroup (I → M)) (K := (bdd R M I).toAddSubgroup) hx c

private theorem sign_sign (n : ℕ) {M : Type*} [AddCommGroup M] (m : M) :
    (-1 : ℤ) ^ n • (-1 : ℤ) ^ n • m = m := by
  rw [smul_smul, ← mul_pow]; simp

variable {S : SubDiagram C} (E : Trace C) {X}

include E

/- Let the rings have elements of trace one. If a family in a positive degree changes sign and its
differential is bounded over the subrings, it has the same differential as a family that changes
sign and is itself bounded over the subrings. -/
private theorem exists_negl_lift {n i : ℕ} {x : I → (X.X ⟨n⟩).X (i + 1)}
    (hs : ∀ j, x j ∈ (X.inj (i + 1)).sgn n)
    (hx : Bdd (S.R ⟨n⟩) fun j => (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (x j)) :
    ∃ x' : I → (X.X ⟨n⟩).X (i + 1), Bdd (S.R ⟨n⟩) x' ∧ (∀ j, x' j ∈ (X.inj (i + 1)).sgn n) ∧
      ∀ j, (X.X ⟨n⟩).d i (x' j) = (X.X ⟨n⟩).d i (x j) := by
  have hx1 : Bdd (S.R ⟨n⟩) fun j => (X.X ⟨n⟩).d i (x j) := by
    simpa only [sign_sign] using bdd_zsmul hx ((-1 : ℤ) ^ n)
  obtain ⟨x', hx', e⟩ := exists_bdd_preimage (X.X ⟨n⟩) hx1 fun j => ⟨x j, rfl⟩
  refine ⟨fun j => E.π X n (i + 1) (x' j), S.bdd_π E hx', fun j => E.π_mem X _, fun j => ?_⟩
  rw [← E.π_d, e, E.π_d, E.π_eq X (hs j)]

private theorem exact_zero (h0 : ∀ i x, (X.X ⟨0⟩).d i x = 0 → ∃ w, (X.X ⟨0⟩).d (i + 1) w = x)
    {i : ℕ} {x : I → (X.X ⟨0⟩).X (i + 1)} (hx : Bdd (⊤ : Subring (C.C ⟨0⟩)) x)
    (hs : ∀ j, x j ∈ (X.inj (i + 1)).sgn 0)
    (hv : Bdd (S.R ⟨0⟩) fun j => (-1 : ℤ) ^ 0 • (X.X ⟨0⟩).d i (x j)) :
    ∃ w : I → (X.X ⟨0⟩).X (i + 2), (Bdd (⊤ : Subring (C.C ⟨0⟩)) w ∧
      ∀ j, w j ∈ (X.inj (i + 2)).sgn 0) ∧
        Bdd (S.R ⟨0⟩) fun j => x j - (-1 : ℤ) ^ 0 • (X.X ⟨0⟩).d (i + 1) (w j) := by
  obtain ⟨x', hx', hs', e⟩ := exists_negl_lift E hs hv
  obtain ⟨w, hw, hw'⟩ := exists_bdd_preimage (X.X ⟨0⟩) (bdd_sub hx (hx'.mono le_top)) fun j =>
    h0 i _ (by rw [map_sub, e, sub_self])
  refine ⟨fun j => E.π X 0 (i + 2) (w j), ⟨(topSub C).bdd_π E hw, fun j => E.π_mem X _⟩, ?_⟩
  convert hx' using 2 with j
  rw [pow_zero, one_smul, ← E.π_d, hw', map_sub, E.π_eq X (hs j), E.π_eq X (hs' j),
    sub_sub_cancel]

private theorem exact_succ (h : S.Comparison X) {n i : ℕ} {x : I → (X.X ⟨n + 1⟩).X (i + 1)}
    (hx : Bdd (⊤ : Subring (C.C ⟨n + 1⟩)) x) (hs : ∀ j, x j ∈ (X.inj (i + 1)).sgn (n + 1))
    (hv : Bdd (S.R ⟨n + 1⟩) fun j => (-1 : ℤ) ^ (n + 1) • (X.X ⟨n + 1⟩).d i (x j))
    {w : I → (X.X ⟨n + 2⟩).X (i + 2)}
    (hδ : Bdd (S.R ⟨n + 2⟩) fun j => X.δ (n + 1) (i + 1) (x j) +
      (-1 : ℤ) ^ (n + 2) • (X.X ⟨n + 2⟩).d (i + 1) (w j)) :
    ∃ (y : I → (X.X ⟨n⟩).X (i + 1)) (u : I → (X.X ⟨n + 1⟩).X (i + 2)),
      (Bdd (⊤ : Subring (C.C ⟨n⟩)) y ∧ ∀ j, y j ∈ (X.inj (i + 1)).sgn n) ∧
        (Bdd (⊤ : Subring (C.C ⟨n + 1⟩)) u ∧ ∀ j, u j ∈ (X.inj (i + 2)).sgn (n + 1)) ∧
          (∀ j, (X.X ⟨n⟩).d i (y j) = 0) ∧ Bdd (S.R ⟨n + 1⟩) fun j => x j -
            X.δ n (i + 1) (y j) - (-1 : ℤ) ^ (n + 1) • (X.X ⟨n + 1⟩).d (i + 1) (u j) := by
  obtain ⟨x', hx', hs', e⟩ := exists_negl_lift E hs hv
  have hx'' := bdd_sub hx (hx'.mono le_top)
  obtain ⟨y, hy, hyc, hys, z, u, hz, hu⟩ := h I n i _ hx''
    (fun j => by rw [map_sub, e, sub_self]) (fun j => sub_mem (hs j) (hs' j))
    ⟨_, fun j => -((-1 : ℤ) ^ (n + 2) • w j), bdd_sub hδ (S.bdd_δ hx'), fun j => by
      beta_reduce; rw [map_sub, map_neg, map_zsmul]; abel⟩
  beta_reduce at hu
  -- a bounded family with the same boundary that changes sign
  obtain ⟨u', hu', e'⟩ := exists_bdd_preimage (X.X ⟨n + 1⟩)
    (bdd_sub (bdd_sub hx'' ((topSub C).bdd_δ hy)) (hz.mono le_top)) fun j =>
      ⟨u j, by rw [hu, add_sub_cancel_left]⟩
  have hys' : ∀ j, X.δ n (i + 1) (y j) ∈ (X.inj (i + 1)).sgn (n + 1) := fun j =>
    InjSys.d_mem_sgn (F := X.inj (i + 1)) (hys j)
  refine ⟨y, fun j => (-1 : ℤ) ^ (n + 1) • E.π X (n + 1) (i + 2) (u' j), ⟨hy, hys⟩,
    ⟨bdd_zsmul ((topSub C).bdd_π E hu') _, fun j => zsmul_mem (E.π_mem X _) _⟩, hyc, ?_⟩
  convert hx'.add (S.bdd_π E hz) using 2 with j
  rw [map_zsmul, sign_sign, ← E.π_d, e', map_sub, map_sub, map_sub, E.π_eq X (hs j),
    E.π_eq X (hs' j), E.π_eq X (hys' j), Pi.add_apply]
  abel

/- **Exactness of the double complex of bounded families**, in the sense of `ExactMod`. It holds if
the rings have elements of trace one, and the complex of systems has the comparison property and is
exact in positive indices at the empty set. -/
private theorem SysSeq.exactMod_bddDouble (h : S.Comparison X)
    (h0 : ∀ i x, (X.X ⟨0⟩).d i x = 0 → ∃ w, (X.X ⟨0⟩).d (i + 1) w = x) (I : Type v) :
    (X.bddDouble S I).ExactMod := by
  intro i
  constructor
  · rintro ⟨x, hx, hs⟩ hv -
    obtain ⟨w, hw, h1⟩ := exact_zero E h0 hx hs hv
    exact ⟨⟨w, hw⟩, h1⟩
  · rintro p ⟨x, hx, hs⟩ hv ⟨⟨w, hw, hws⟩, hδ⟩
    obtain ⟨y, u, hy, hu, hyc, h1⟩ := exact_succ E (h.tailN p) hx hs hv hδ
    refine ⟨⟨y, hy⟩, ⟨u, hu⟩, ?_, h1⟩
    change Bdd (S.R ⟨p⟩) fun j => (-1 : ℤ) ^ p • ((X.tailN p).X ⟨p⟩).d (i + 1) (y j)
    simp only [hyc, smul_zero]
    exact bdd_zero _

end Exact

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

end

@[expose] public section

/-! ## The total complex of the elements that change sign

A complex of systems over the finite sets with injections has a total complex of modules over the
ring of the empty set, made of the elements that change sign under permutations. Suppose that the
rings have elements of trace one, are flat and of finite presentation over the ring of the empty
set, and are zero for the sets of at least `P` elements. Suppose that the modules are finite
projective, and zero in the indices below `P` and above `l`, that the complex is exact in positive
indices at the empty set, and that it has the comparison property for the images of the ring of the
empty set. Then the total complex receives a quasi-isomorphism from a complex of finite projective
modules that is zero above `l`. -/

open CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

/- A family that is bounded over the image of a ring is bounded over this ring. -/
private theorem Bdd.of_range {A S M : Type*} [CommRing A] [CommRing S] (f : A →+* S)
    [AddCommGroup M]
    [Module S M] [Module A M] (h : ∀ (a : A) (m : M), a • m = f a • m) {I : Type*} {x : I → M}
    (hx : Bdd f.range x) : Bdd (⊤ : Subring A) x := by
  classical
  obtain ⟨s, t, hs, hx⟩ := hx
  obtain ⟨s', -, hs'⟩ := Finset.subset_set_image_iff.mp
    (show (s : Set S) ⊆ f '' Set.univ by rw [Set.image_univ]; exact hs)
  refine ⟨s', t, fun _ _ => trivial, fun i => ?_⟩
  suffices h : ∀ y ∈ Submodule.span (Subring.closure (s : Set S)) (t : Set M),
      y ∈ Submodule.span (Subring.closure (s' : Set A)) (t : Set M) from h _ (hx i)
  intro y h1
  induction h1 using Submodule.span_induction with
  | mem m hm => exact Submodule.subset_span hm
  | zero => exact zero_mem _
  | add m n _ _ hm hn => exact add_mem hm hn
  | smul c m _ hm =>
    obtain ⟨b, hb, e⟩ : (c : S) ∈ (Subring.closure (s' : Set A)).map f := by
      rw [RingHom.map_closure, ← Finset.coe_image, hs']; exact c.2
    have h2 := Submodule.smul_mem _ (⟨b, hb⟩ : Subring.closure (s' : Set A)) hm
    rwa [show (⟨b, hb⟩ : Subring.closure (s' : Set A)) • m = c • m from
      (h b m).trans (congrArg (· • m) e)] at h2

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedFamily

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

open AlternatingCochains BoundedFamily ProductCriterion SubringLattice

universe v

/- The arrow from the empty set. -/
def zeroTo (n : ℕ) : (⟨0⟩ : Inj) ⟶ ⟨n⟩ := ⟨Fin.elim0, fun a => a.elim0⟩

/- There is only one arrow from the empty set. -/
private theorem zeroTo_comp {n m : ℕ} (f : (⟨n⟩ : Inj) ⟶ ⟨m⟩) : zeroTo n ≫ f = zeroTo m :=
  Subtype.ext (funext fun a => a.elim0)

variable {C : RingDiagram.{v} Inj}

/- The maps of the diagram respect the images of the ring of the empty set. -/
theorem map_map_zeroTo {n m : ℕ} (f : (⟨n⟩ : Inj) ⟶ ⟨m⟩) (a : C.C ⟨0⟩) :
    C.map f (C.map (zeroTo n) a) = C.map (zeroTo m) a := by
  rw [C.map_map, zeroTo_comp]

/- The images of the ring of the empty set. -/
def baseSub (C : RingDiagram.{v} Inj) : SubDiagram C where
  R p := (C.map (zeroTo p.n)).range
  map_mem f := by rintro _ ⟨a, rfl⟩; exact ⟨a, (map_map_zeroTo f a).symm⟩

variable (X : SysSeq C)

/- The elements that change sign, as a subgroup of the module. -/
def SysSeq.sg (n i : ℕ) : AddSubgroup ((X.X ⟨n⟩).X i) := (X.inj i).sgn n

/- Multiples, by elements of the ring of the empty set, of elements that change sign change sign. -/
theorem SysSeq.smul_mem_sg {n i : ℕ} (a : C.C ⟨0⟩) {x : (X.X ⟨n⟩).X i} (hx : x ∈ X.sg n i) :
    C.map (zeroTo n) a • x ∈ X.sg n i := fun σ => by
  refine (X.map_smul (perm σ) i _ x).trans ?_
  rw [map_map_zeroTo, show X.map (perm σ) i x = (Equiv.Perm.sign σ : ℤ) • x from hx σ]
  exact smul_comm _ _ _

/- The elements that change sign as a module over the ring of the empty set. -/
instance SysSeq.sgnModule (n i : ℕ) : Module (C.C ⟨0⟩) (X.sg n i) where
  smul a x := ⟨C.map (zeroTo n) a • x.1, X.smul_mem_sg a x.2⟩
  one_smul x := Subtype.ext ((congrArg (· • x.1) (map_one _)).trans (one_smul _ _))
  mul_smul a b x := Subtype.ext ((congrArg (· • x.1) (map_mul _ a b)).trans (mul_smul _ _ _))
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul a b x := Subtype.ext ((congrArg (· • x.1) (map_add _ a b)).trans (add_smul _ _ _))
  zero_smul x := Subtype.ext ((congrArg (· • x.1) (map_zero _)).trans (zero_smul _ _))

/- The differential between consecutive finite sets as a signed sum. -/
theorem SysSeq.δ_apply (n i : ℕ) (x : (X.X ⟨n⟩).X i) : X.δ n i x = ∑ k : Fin (n + 1),
    (-1 : ℤ) ^ (k : ℕ) • X.map ⟨k.succAbove, Fin.succAbove_right_injective⟩ i x :=
  (X.inj i).d_apply n x

/- The differential between consecutive finite sets is linear over the ring of the empty set. -/
theorem SysSeq.δ_smul (n i : ℕ) (a : C.C ⟨0⟩) (x : (X.X ⟨n⟩).X i) :
    X.δ n i (C.map (zeroTo n) a • x) = C.map (zeroTo (n + 1)) a • X.δ n i x := by
  rw [X.δ_apply, X.δ_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [X.map_smul, map_map_zeroTo, smul_comm]

/- The differential between consecutive finite sets on elements that change sign. -/
def SysSeq.sgnδ (n i : ℕ) : X.sg n i →ₗ[C.C ⟨0⟩] X.sg (n + 1) i where
  toFun x := ⟨X.δ n i x.1, InjSys.d_mem_sgn (F := X.inj i) x.2⟩
  map_add' x y := Subtype.ext (map_add (X.δ n i) x.1 y.1)
  map_smul' a x := Subtype.ext (X.δ_smul n i a x.1)

/- The signed differential of the complexes on elements that change sign. -/
def SysSeq.sgnV (n i : ℕ) : X.sg n (i + 1) →ₗ[C.C ⟨0⟩] X.sg n i where
  toFun x := ⟨(-1 : ℤ) ^ n • (X.X ⟨n⟩).d i x.1, zsmul_mem (X.d_mem_sgn x.2) _⟩
  map_add' x y := Subtype.ext (by
    change (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (x.1 + y.1) = _
    rw [map_add, smul_add]; rfl)
  map_smul' a x := Subtype.ext (by
    change (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (C.map (zeroTo n) a • x.1) =
      C.map (zeroTo n) a • (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i x.1
    rw [LinearMap.map_smul, smul_comm])

/- The double complex of the elements that change sign. -/
def SysSeq.sgnDouble : DoubleData.{v} where
  N p i := (X.tailN p).sg p i
  δ p i := ((X.tailN p).sgnδ p (i + 1)).toAddMonoidHom
  v p i := ((X.tailN p).sgnV p i).toAddMonoidHom
  δ_δ p i x := Subtype.ext ((X.tailN p).δ_δ p (i + 2) x.1)
  v_v p i x := Subtype.ext (by
    change (-1 : ℤ) ^ p • ((X.tailN p).X ⟨p⟩).d i
      ((-1 : ℤ) ^ p • ((X.tailN p).X ⟨p⟩).d (i + 1) x.1) = 0
    rw [map_zsmul, ((X.tailN p).X ⟨p⟩).d_d, smul_zero, smul_zero])
  anti p i x := Subtype.ext (by
    change (X.tailN p).δ p (i + 1) ((-1 : ℤ) ^ p • ((X.tailN p).X ⟨p⟩).d (i + 1) x.1) +
      (-1 : ℤ) ^ (p + 1) • ((X.tailN p).X ⟨p + 1⟩).d (i + 1)
        ((X.tailN p).δ p (i + 2) x.1) = 0
    rw [map_zsmul, (X.tailN p).δ_d, pow_succ, mul_neg_one, neg_smul, add_neg_cancel])
  Z _ _ := ⊥
  Z_δ p i x hx := (AddSubgroup.mem_bot).mpr ((congrArg _ ((AddSubgroup.mem_bot).mp hx)).trans
    (map_zero ((X.tailN p).sgnδ p (i + 1))))
  Z_v p i x hx := (AddSubgroup.mem_bot).mpr ((congrArg _ ((AddSubgroup.mem_bot).mp hx)).trans
    (map_zero ((X.tailN p).sgnV p i)))

/- The total complex of the elements that change sign. -/
noncomputable def SysSeq.tot : ModSeq (C.C ⟨0⟩) where
  X i := ModuleCat.of (C.C ⟨0⟩) (∀ p : ℕ, (X.tailN p).sg p i)
  d i :=
    { toFun := X.sgnDouble.D i
      map_add' := X.sgnDouble.D_add i
      map_smul' := fun a x => funext fun p => by
        rcases p with _ | p
        · refine (add_zero _).trans ((((X.tailN 0).sgnV 0 i).map_smul a (x 0)).trans ?_)
          exact congrArg (a • ·) (add_zero (((X.tailN 0).sgnV 0 i) (x 0))).symm
        · refine (congrArg₂ (fun u w : (X.tailN (p + 1)).sg (p + 1) i => u + w)
            (((X.tailN (p + 1)).sgnV (p + 1) i).map_smul a (x (p + 1)))
              (((X.tailN p).sgnδ p (i + 1)).map_smul a (x p))).trans ?_
          exact (smul_add a (((X.tailN (p + 1)).sgnV (p + 1) i) (x (p + 1)))
            ((((X.tailN p).sgnδ p (i + 1)) (x p) : (X.tailN (p + 1)).sg (p + 1) i))).symm }
  d_d i x := X.sgnDouble.D_D i x

section Lattice

variable {X} (E : Trace C)

include E in
/- **Lattices for elements that change sign.** Let the rings have elements of trace one, let the
ring of the set of `n` elements be flat and of finite presentation over the ring of the empty set,
and let the module be finite projective. Then its elements that change sign have a lattice for which
a family is bounded if and only if it is bounded in the module. -/
private theorem exists_lattice_sg {n i : ℕ} (hfp : (C.map (zeroTo n)).FinitePresentation)
    (hflat : (C.map (zeroTo n)).Flat) (hK : Module.Finite (C.C ⟨n⟩) ((X.X ⟨n⟩).X i) ∧
      Module.Projective (C.C ⟨n⟩) ((X.X ⟨n⟩).X i)) :
    ∃ Λ : Lattice (C.C ⟨0⟩) (X.sg n i), ∀ {I : Type v} (x : I → X.sg n i),
      Λ.BddFam x ↔ Bdd (⊤ : Subring (C.C ⟨n⟩)) fun j => (x j).1 := by
  let _ : Algebra (C.C ⟨0⟩) (C.C ⟨n⟩) := (C.map (zeroTo n)).toAlgebra
  let _ : Module (C.C ⟨0⟩) ((X.X ⟨n⟩).X i) := Module.compHom _ (C.map (zeroTo n))
  have : IsScalarTower (C.C ⟨0⟩) (C.C ⟨n⟩) ((X.X ⟨n⟩).X i) :=
    ⟨fun a b x => mul_smul (C.map (zeroTo n) a) b x⟩
  have : Algebra.FinitePresentation (C.C ⟨0⟩) (C.C ⟨n⟩) := hfp
  have : Module.Flat (C.C ⟨0⟩) (C.C ⟨n⟩) := hflat
  have := hK.1; have := hK.2
  obtain ⟨Λ, hΛ⟩ := exists_lattice_projective (A := C.C ⟨0⟩) (C.C ⟨n⟩) ((X.X ⟨n⟩).X i)
  have hπ : ∀ (a : C.C ⟨0⟩) x, E.π X n i (a • x) = a • E.π X n i x := fun a x => by
    change E.π X n i (C.map (zeroTo n) a • x) = C.map (zeroTo n) a • E.π X n i x
    rw [E.π_apply, E.π_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_comm (E.e n), X.map_smul, map_map_zeroTo, smul_comm]
  let a : (X.X ⟨n⟩).X i →ₗ[C.C ⟨0⟩] X.sg n i :=
    { toFun := fun x => ⟨E.π X n i x, E.π_mem X x⟩
      map_add' := fun x y => Subtype.ext (map_add (E.π X n i) x y)
      map_smul' := fun c x => Subtype.ext (hπ c x) }
  let b : X.sg n i →ₗ[C.C ⟨0⟩] (X.X ⟨n⟩).X i :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨Λ', hΛ'⟩ := Λ.exists_retract.{v, v, v, v} a b (fun x => Subtype.ext (E.π_eq X x.2))
    ((hΛ _).mpr ((topSub C).bdd_π E ((hΛ _).mp ⟨Λ.s, Λ.fg, le_rfl, fun x => le_ext _ x.2⟩)))
  exact ⟨Λ', fun x => (hΛ' x).trans (hΛ _)⟩

/- Let the factors of a product have lattices, and let them be zero from the index `P` on. Then the
product has a lattice for which a family is bounded if and only if its components before the index
`P` are. -/
private theorem exists_lattice_pi_nat {A : Type v} [CommRing A] {N : ℕ → Type v}
    [∀ p, AddCommGroup (N p)] [∀ p, Module A (N p)] {P : ℕ} (hP : ∀ p, P ≤ p → Subsingleton (N p))
    (Λ : ∀ p, Lattice A (N p)) : ∃ Λ' : Lattice A (∀ p, N p), ∀ {I : Type v} (x : I → ∀ p, N p),
      Λ'.BddFam x ↔ ∀ p < P, (Λ p).BddFam fun j => x j p := by
  obtain ⟨Λ₀, h₀⟩ := exists_lattice_pi.{v, v, v} fun p : Fin P => Λ p
  let a : (∀ p : Fin P, N p) →ₗ[A] ∀ p, N p := LinearMap.pi fun p =>
    if h : p < P then LinearMap.proj (φ := fun p : Fin P => N p) ⟨p, h⟩ else 0
  let b : (∀ p, N p) →ₗ[A] ∀ p : Fin P, N p := LinearMap.pi fun p => LinearMap.proj (p : ℕ)
  have ha : ∀ x (p : Fin P), a x p = x p := fun x p => by
    simp only [a, LinearMap.pi_apply, p.2, dite_true]; rfl
  obtain ⟨Λ', h'⟩ := Λ₀.exists_retract.{v, v, v, v} a b (fun x => funext fun p => by
    by_cases h : p < P
    · exact ha (b x) ⟨p, h⟩
    · have := hP p (not_lt.mp h); exact Subsingleton.elim _ _) (by
    have h1 : (fun x : Λ₀.L => b (a x)) = Subtype.val := funext fun x => funext fun p => ha _ p
    rw [h1]
    exact ⟨Λ₀.s, Λ₀.fg, le_rfl, fun x => le_ext _ x.2⟩)
  refine ⟨Λ', fun x => (h' x).trans ((h₀ _).trans ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p p.2⟩)⟩

/- The terms of the complex without its last terms. -/
theorem SysSeq.tailN_X (X : SysSeq C) (n : ℕ) : ∀ p i : ℕ,
    ((X.tailN p).X ⟨n⟩).X i = (X.X ⟨n⟩).X (i + p)
  | 0, _ => rfl
  | p + 1, i => (SysSeq.tailN_X X n p (i + 1)).trans (by rw [Nat.add_right_comm]; rfl)

private theorem sg_subsingleton {n i : ℕ} (h : Subsingleton ((X.X ⟨n⟩).X i)) :
    Subsingleton (X.sg n i) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/- If only finitely many components of the total complex are nonzero, a family in it is bounded as
soon as its components are bounded over the images of the ring of the empty set. -/
private theorem bdd_tot {P i : ℕ} (hP : ∀ p, P ≤ p → Subsingleton ((X.tailN p).sg p i)) {I : Type v}
    {x : I → ∀ p, (X.tailN p).sg p i} (h : ∀ p, Bdd ((baseSub C).R ⟨p⟩) fun j => (x j p).1) :
    Bdd (⊤ : Subring (C.C ⟨0⟩)) x := by
  classical
  have h1 : ∀ p, Bdd (⊤ : Subring (C.C ⟨0⟩)) fun j => x j p := fun p => by
    let _ : Module (C.C ⟨0⟩) (((X.tailN p).X ⟨p⟩).X i) := Module.compHom _ (C.map (zeroTo p))
    let b : (X.tailN p).sg p i →ₗ[C.C ⟨0⟩] ((X.tailN p).X ⟨p⟩).X i :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Bdd.of_injective b Subtype.val_injective
      (Bdd.of_range (C.map (zeroTo p)) (fun _ _ => rfl) (h p))
  have e : x = ∑ p ∈ Finset.range P,
      (LinearMap.single (C.C ⟨0⟩) (fun p => (X.tailN p).sg p i) p) ∘ fun j => x j p := by
    funext j p
    rw [Finset.sum_apply, Finset.sum_apply]
    by_cases hp : p < P
    · rw [Finset.sum_eq_single p]
      · exact (Pi.single_eq_same (M := fun p => (X.tailN p).sg p i) p (x j p)).symm
      · intro q _ hq
        exact Pi.single_eq_of_ne (M := fun p => (X.tailN p).sg p i) hq.symm (x j q)
      · intro h; exact absurd (Finset.mem_range.mpr hp) h
    · have := hP p (not_lt.mp hp); exact Subsingleton.elim _ _
  rw [e]
  exact Finset.sum_induction _ (Bdd ⊤) (fun _ _ => Bdd.add) (bdd_zero _) fun p _ =>
    (h1 p).map_linear _

/- The components of the differential of the total complex, for families. -/
private theorem bddDouble_D {S : SubDiagram C} {I : Type v} {i : ℕ}
    (x : ∀ p, (X.bddDouble S I).N p (i + 1)) (p : ℕ) (j : I) :
    ((X.bddDouble S I).D i x p).1 j =
      (X.tot.d i (fun p => ⟨(x p).1 j, (x p).2.2 j⟩) p : (X.tailN p).sg p i).1 := by
  rcases p with _ | p <;> rfl

/- A bounded family in the total complex, componentwise. -/
private def comps (S : SubDiagram C) {I : Type v} {i : ℕ} (x : I → ∀ p, (X.tailN p).sg p i)
    (hx : ∀ p, Bdd (⊤ : Subring (C.C ⟨p⟩)) fun j => (x j p).1) (p : ℕ) :
    (X.bddDouble S I).N p i := ⟨fun j => (x j p).1, hx p, fun j => (x j p).2⟩

include E in
/- **Finite projective resolutions of the total complex.** Let the rings have elements of trace one,
be flat and of finite presentation over the ring of the empty set, and vanish for the sets of at
least `P` elements. Let `X` be a complex of systems of finite projective modules that vanishes in
the indices below `P` and above `l`, is exact in positive indices at the empty set, and has the
comparison property for the images of the ring of the empty set. Then its total complex is perfect
in the degrees `0, …, l`. -/
theorem SysSeq.perf_tot (hfp : ∀ n, (C.map (zeroTo n)).FinitePresentation)
    (hflat : ∀ n, (C.map (zeroTo n)).Flat) {P l : ℕ}
    (hP : ∀ n, P ≤ n → Subsingleton (C.C ⟨n⟩))
    (hK : ∀ n i, Module.Finite (C.C ⟨n⟩) ((X.X ⟨n⟩).X i) ∧
      Module.Projective (C.C ⟨n⟩) ((X.X ⟨n⟩).X i))
    (hl : ∀ n i, l < i → Subsingleton ((X.X ⟨n⟩).X i))
    (hlow : ∀ n i, i < P → Subsingleton ((X.X ⟨n⟩).X i))
    (h0 : ∀ i x, (X.X ⟨0⟩).d i x = 0 → ∃ w, (X.X ⟨0⟩).d (i + 1) w = x)
    (h : (baseSub C).Comparison X) : X.tot.Perf l := by
  have hPs : ∀ i p, P ≤ p → Subsingleton ((X.tailN p).sg p i) := fun i p hp => by
    have := hP p hp
    exact sg_subsingleton (Module.subsingleton (C.C ⟨p⟩) _)
  have hK' : ∀ p i, Module.Finite (C.C ⟨p⟩) (((X.tailN p).X ⟨p⟩).X i) ∧
      Module.Projective (C.C ⟨p⟩) (((X.tailN p).X ⟨p⟩).X i) := fun p i => by
    rw [X.tailN_X]; exact hK p _
  choose Λ hΛ using fun p i => exists_lattice_sg (X := X.tailN p) E (hfp p) (hflat p) (hK' p i)
  choose Λ' hΛ' using fun i => exists_lattice_pi_nat (hPs i) fun p => Λ p i
  have hB : ∀ i {I : Type v} (x : I → X.tot.X i), (Λ' i).BddFam x ↔
      ∀ p, Bdd (⊤ : Subring (C.C ⟨p⟩)) fun j => (x j p : (X.tailN p).sg p i).1 := fun i I x => by
    refine (hΛ' i x).trans ⟨fun hx p => ?_, fun hx p _ => (hΛ p i _).mpr (hx p)⟩
    by_cases hp : p < P
    · exact (hΛ p i _).mp (hx p hp)
    · have := hPs i p (not_lt.mp hp)
      convert bdd_zero (I := I) (M := ((X.tailN p).X ⟨p⟩).X i) (⊤ : Subring (C.C ⟨p⟩)) using 2 with
        j
      exact congrArg Subtype.val (Subsingleton.elim (x j p : (X.tailN p).sg p i) 0)
  have hex := X.exactMod_bddDouble E h h0
  refine exists_resolution_of_lattices l X.tot Λ' (fun i => ?_) (fun I i x hx hd => ?_) ?_
    fun i hi => ?_
  · -- the differential preserves the families that lie in the lattices
    refine (hB i _).mpr fun p => ?_
    have hx := (hB (i + 1) _).mp ⟨(Λ' (i + 1)).s, (Λ' (i + 1)).fg, le_rfl,
      fun x : (Λ' (i + 1)).L => le_ext _ x.2⟩
    have h1 := ((X.bddDouble (topSub C) _).D i (comps (topSub C) _ hx) p).2.1
    rwa [show ((X.bddDouble (topSub C) _).D i (comps (topSub C) _ hx) p).1 = _ from
      funext fun j => bddDouble_D _ p j] at h1
  · -- the components have a bounded preimage up to negligible families
    have hx' := (hB (i + 1) x).mp hx
    obtain ⟨y, hy⟩ := (hex I i).exists_total (P := P) (fun p hp => ⟨fun a b =>
      Subtype.ext (funext fun j => by
        have := hP p hp
        have := Module.subsingleton (C.C ⟨p⟩) (((X.tailN p).X ⟨p⟩).X (i + 1))
        exact Subsingleton.elim _ _)⟩) (comps (baseSub C) x hx') fun p => by
          let g : X.tot.X i →ₛₗ[C.map (zeroTo p)] ((X.tailN p).X ⟨p⟩).X i :=
            { toFun := fun t => (t p : (X.tailN p).sg p i).1
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have h1 : Bdd ((baseSub C).R ⟨p⟩) (g ∘ fun j => X.tot.d i (x j)) :=
            Bdd.map (by rintro a -; exact ⟨a, rfl⟩) g hd
          have e : ((X.bddDouble (baseSub C) I).D i (comps (baseSub C) x hx') p).1 =
            g ∘ fun j => X.tot.d i (x j) := funext fun j => bddDouble_D _ p j
          change Bdd ((baseSub C).R ⟨p⟩) ((X.bddDouble (baseSub C) I).D i _ p).1
          rw [e]; exact h1
    refine ⟨fun j p => ⟨(y p).1 j, (y p).2.2 j⟩, (hB (i + 2) _).mpr fun p => (y p).2.1, ?_⟩
    refine bdd_tot (hPs (i + 1)) fun p => ?_
    have h1 : Bdd ((baseSub C).R ⟨p⟩) fun j => (x j p : (X.tailN p).sg p (i + 1)).1 -
      ((X.bddDouble (baseSub C) I).D (i + 1) y p).1 j := hy p
    convert h1 using 2 with j
    rw [bddDouble_D]; rfl
  · refine ⟨fun a b => funext fun p => ?_⟩
    by_cases hp : p < P
    · have h1 : Subsingleton (((X.tailN p).X ⟨p⟩).X 0) := by
        rw [X.tailN_X]; exact hlow p _ (by omega)
      exact (sg_subsingleton h1).elim _ _
    · exact (hPs 0 p (not_lt.mp hp)).elim _ _
  · refine ⟨fun a b => funext fun p => ?_⟩
    have h1 : Subsingleton (((X.tailN p).X ⟨p⟩).X i) := by
      rw [X.tailN_X]; exact hl p _ (by omega)
    exact (sg_subsingleton h1).elim _ _

end Lattice

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

end
