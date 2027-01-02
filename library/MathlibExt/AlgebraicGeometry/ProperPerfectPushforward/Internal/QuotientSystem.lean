/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedSystem
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.InjectionDiagram
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.BoundedStage
public import MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Systems away from the diagonals

The quotient of a system by its diagonals, and the perfection of its total complex.

## Main declarations

* `AlternatingCochains.ModCpx.comparison_awaySeq`, `AlternatingCochains.ModCpx.perf_awaySeq`: the
  comparison of boundedness conditions, and perfection, away from the diagonals.
* `SystemModel.SysSeq.exists_tot_model`: let zero terms be added at the end of a perfect complex of
  systems with the comparison property. Under conditions on the rings and on the complex, the total
  complex of the result is perfect, up to quasi-isomorphism.
-/

@[expose] public section

/-! ## Systems away from the diagonals

A system of rings with a diagonal has quotients by the functions supported on the diagonals, which
are functorial for injections. A complex of systems of modules has quotients over these rings. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

open SystemModel ProductCriterion BoundedFamily

universe u w

namespace RingSys.Diagonal

variable {S : RingSys.{u}} (Δ : S.Diagonal)

/- Injections respect the functions supported on the diagonals. -/
theorem pull_mem {n m : ℕ} {φ : Fin n → Fin m} (hφ : Function.Injective φ) {b : S.B n}
    (hb : b ∈ Δ.J n) : S.pull φ b ∈ Δ.J m := by
  have h : Δ.J n ≤ (Δ.J m).comap (S.pull φ) := Ideal.span_le.mpr (by
    rintro _ ⟨i, j, hij, rfl⟩
    exact Ideal.subset_span ⟨_, _, fun h => hij (hφ h), Δ.pull_pair φ i j⟩)
  exact h hb

/- The rings of functions away from the diagonals, as a diagram for the injections. -/
noncomputable def away : RingDiagram.{max u w} Inj where
  C p := ULift.{w} (S.B p.n ⧸ Δ.J p.n)
  map f := (ULift.ringEquiv.symm.toRingHom.comp (Ideal.quotientMap (Δ.J _) (S.pull f.1)
    fun _ hx => Δ.pull_mem f.2 hx)).comp ULift.ringEquiv.toRingHom
  map_id {p} x := by
    obtain ⟨x⟩ := x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun y => ULift.up (Ideal.Quotient.mk (Δ.J p.n) y)) (S.pull_id x)
  map_map {p q r} f g x := by
    obtain ⟨x⟩ := x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun y => ULift.up (Ideal.Quotient.mk (Δ.J r.n) y)) (S.pull_pull f.1 g.1 x)

/- The class of a function away from the diagonals. -/
noncomputable def cl (n : ℕ) : S.B n →+* (Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩ :=
  ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk (Δ.J n))

/- Every function away from the diagonals is the class of a function. -/
theorem cl_surjective (n : ℕ) : Function.Surjective (cl.{u, w} Δ n) :=
  ULift.ringEquiv.symm.surjective.comp Ideal.Quotient.mk_surjective

/- The class of a function vanishes if and only if the function is supported on the diagonals. -/
theorem cl_eq_zero {n : ℕ} {b : S.B n} : cl.{u, w} Δ n b = 0 ↔ b ∈ Δ.J n :=
  ⟨fun h => Ideal.Quotient.eq_zero_iff_mem.mp (congrArg ULift.down h),
    fun h => congrArg ULift.up (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

private theorem χ_mul_χ : Δ.χ * Δ.χ = Δ.χ := by
  have h := Δ.sub_mem Δ.χ 1 Δ.one
  have key : ∀ x ∈ Ideal.span (Set.range fun b => S.coord (0 : Fin 2) b - S.coord 1 b),
      Δ.χ * x = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨b, rfl⟩ := hx; exact Δ.mul b
    | zero => exact mul_zero _
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have h1 := key _ h
  rwa [map_one, mul_sub, mul_one, sub_eq_zero] at h1

/- A function that is one away from the diagonals and vanishes on them. -/
noncomputable def off (n : ℕ) : S.B n :=
  ∏ q : Fin n × Fin n, if q.1 = q.2 then 1 else 1 - Δ.pair q.1 q.2

/- The function `off` annihilates the functions supported on the diagonals. -/
theorem off_mul {n : ℕ} {b : S.B n} (hb : b ∈ Δ.J n) : Δ.off n * b = 0 := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    rw [off, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j)), ite_eq_right hij,
      mul_right_comm]
    have h : (1 - Δ.pair i j) * Δ.pair i j = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero, Diagonal.pair, ← map_mul, Δ.χ_mul_χ]
    rw [h, zero_mul]
  | zero => exact mul_zero _
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]

/- The function `off` is one away from the diagonals. -/
private theorem off_sub_one_mem (n : ℕ) : Δ.off n - 1 ∈ Δ.J n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, off, map_prod]
  refine Finset.prod_eq_one fun q _ => ?_
  split_ifs with h
  · exact map_one _
  · have h1 : Δ.pair q.1 q.2 ∈ Δ.J n := Ideal.subset_span ⟨_, _, h, rfl⟩
    rw [map_sub, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr h1, sub_zero]

/- The function `off` dies along maps with a repeated value. -/
private theorem pull_off {n m : ℕ} {φ : Fin n → Fin m} (hφ : ¬ Function.Injective φ) :
    S.pull φ (Δ.off n) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, φ i = φ j ∧ i ≠ j := by
    simpa [Function.Injective] using hφ
  rw [off, map_prod, Finset.prod_eq_zero (Finset.mem_univ (i, j))]
  rw [ite_eq_right hne, map_sub, map_one, Δ.pull_pair, hij, Δ.pair_self, sub_self]

/- The function `off` is invariant under permutations. -/
private theorem pull_perm_off {n : ℕ} (σ : Equiv.Perm (Fin n)) : S.pull σ (Δ.off n) = Δ.off n := by
  rw [off, map_prod]
  refine (Finset.prod_congr rfl fun q _ => ?_).trans
    (Equiv.prod_comp (σ.prodCongr σ) fun q : Fin n × Fin n =>
      if q.1 = q.2 then (1 : S.B n) else 1 - Δ.pair q.1 q.2)
  by_cases h : q.1 = q.2
  · rw [ite_eq_left h, ite_eq_left (by simp [h]), map_one]
  · rw [ite_eq_right h, ite_eq_right (by simpa using h), map_sub, map_one, Δ.pull_pair]
    rfl

/- The elements of trace one away from the diagonals. -/
noncomputable def trace : Trace (Δ.away : RingDiagram.{max u w} Inj) where
  e n := cl Δ n (Δ.exists_trace n).choose
  sum n := by
    have h := (Δ.exists_trace n).choose_spec.2
    rw [← cl_eq_zero.{u, w}, map_sub, map_one, sub_eq_zero, map_sum] at h
    exact h

end RingSys.Diagonal

namespace ModCpx

open RingSys

variable {S : RingSys.{u}} (Δ : S.Diagonal) (D : ModCpx.{u, max u w} S)

/- The cochains modulo the multiples of functions supported on the diagonals. -/
abbrev Away (i n : ℕ) : Type (max u w) :=
  (D.Y i).M n ⧸ (Δ.J n • ⊤ : Submodule (S.B n) ((D.Y i).M n))

/- The quotient is a module over the functions away from the diagonals. -/
noncomputable instance instModuleAway (i : ℕ) (p : Inj) :
    Module ((Δ.away : RingDiagram.{max u w} Inj).C p) (D.Away Δ i p.n) :=
  inferInstanceAs (Module (ULift.{w} (S.B p.n ⧸ Δ.J p.n)) (D.Away Δ i p.n))

/- The same at a finite set. -/
noncomputable instance instModuleAwayMk (i n : ℕ) :
    Module ((Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩) (D.Away Δ i n) :=
  inferInstanceAs (Module (ULift.{w} (S.B n ⧸ Δ.J n)) (D.Away Δ i n))

/- The action of a class on a class. -/
theorem cl_smul {i n : ℕ} (b : S.B n) (x : D.Away Δ i n) : Δ.cl.{u, w} n b • x = b • x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/- Lifts of classes: multiplication by the function `off`. -/
noncomputable def sec (i n : ℕ) : D.Away Δ i n →ₗ[S.B n] (D.Y i).M n :=
  Submodule.liftQ _ (LinearMap.lsmul (S.B n) _ (Δ.off n)) (Submodule.smul_le.mpr fun b hb x _ => by
    change Δ.off n • b • x = 0
    rw [smul_smul, Δ.off_mul hb, zero_smul])

/- The lift of the class of a cochain. -/
private theorem sec_mk {i n : ℕ} (x : (D.Y i).M n) :
    D.sec Δ i n (Submodule.Quotient.mk x) = Δ.off n • x := rfl

/- The lift is a lift. -/
theorem mk_sec {i n : ℕ} (x : D.Away Δ i n) : Submodule.Quotient.mk (D.sec Δ i n x) = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [sec_mk, Submodule.Quotient.eq]
  have h := Submodule.smul_mem_smul (Δ.off_sub_one_mem n) (Submodule.mem_top (x := x))
  rwa [sub_smul, one_smul] at h

/- The differential on classes. -/
noncomputable def awayD (i n : ℕ) :
    D.Away Δ (i + 1) n →ₗ[(Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩] D.Away Δ i n where
  toFun := Submodule.mapQ _ _ (D.d i n) (Submodule.smul_le.mpr fun b hb x _ => by
    change D.d i n (b • x) ∈ (Δ.J n • ⊤ : Submodule (S.B n) ((D.Y i).M n))
    rw [map_smul]; exact Submodule.smul_mem_smul hb trivial)
  map_add' := map_add _
  map_smul' c x := by
    obtain ⟨b, rfl⟩ := Δ.cl_surjective n c
    rw [cl_smul, map_smul, RingHom.id_apply, cl_smul]

/- The differential of the class of a cochain. -/
theorem awayD_mk {i n : ℕ} (x : (D.Y (i + 1)).M n) :
    D.awayD Δ i n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (D.d i n x) := rfl

/- The lift commutes with the differential. -/
theorem d_sec {i n : ℕ} (x : D.Away Δ (i + 1) n) :
    D.d i n (D.sec Δ (i + 1) n x) = D.sec Δ i n (D.awayD Δ i n x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [awayD_mk, sec_mk, sec_mk, map_smul]

/- The maps of the system on classes. -/
noncomputable def awayMap (i : ℕ) {n m : ℕ} (f : (⟨n⟩ : Inj) ⟶ ⟨m⟩) :
    D.Away Δ i n →+ D.Away Δ i m :=
  (Submodule.mapQ (Δ.J n • ⊤) (Δ.J m • ⊤) ((D.Y i).pullₛₗ f.1) (Submodule.smul_le.mpr
    fun b hb x _ => by
      change (D.Y i).pull f.1 (b • x) ∈ (Δ.J m • ⊤ : Submodule (S.B m) ((D.Y i).M m))
      rw [(D.Y i).pull_smul]
      exact Submodule.smul_mem_smul (Δ.pull_mem f.2 hb) trivial)).toAddMonoidHom

/- The maps of the system on the class of a cochain. -/
private theorem awayMap_mk {i n m : ℕ} (f : (⟨n⟩ : Inj) ⟶ ⟨m⟩) (x : (D.Y i).M n) :
    D.awayMap Δ i f (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((D.Y i).pull f.1 x) := rfl

/- The complex of systems away from the diagonals. -/
noncomputable def awaySeq : SysSeq (Δ.away : RingDiagram.{max u w} Inj) where
  X p :=
    { X := fun i => ModuleCat.of _ (D.Away Δ i p.n)
      d := fun i => D.awayD Δ i p.n
      d_d := fun i x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact congrArg Submodule.Quotient.mk (D.d_d i p.n x) }
  map f i := D.awayMap Δ i f
  map_smul f i c x := by
    obtain ⟨b, rfl⟩ := Δ.cl_surjective _ c
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk ((D.Y i).pull_smul f.1 b x)
  map_id i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk ((D.Y i).pull_id x)
  map_map f g i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk ((D.Y i).pull_pull f.1 g.1 x)
  map_d f i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk (D.d_pull i f.1 x).symm

end ModCpx

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## The comparison property away from the diagonals

Let `D` be a complex of systems of modules that satisfies the condition on diagonals. Then the
elements that change sign under permutations away from the diagonals are the classes of the
alternating cochains, and every such class contains exactly one of them. If the homology systems of
`D` also have exact complexes of bounded families next to every nonempty second block, the complex
of systems away from the diagonals has the comparison property for the images of the ring of the
empty set. -/

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

open SystemModel ProductCriterion BoundedFamily

universe u w

variable {S : RingSys.{u}} {Δ : S.Diagonal}

/- Functions supported on the diagonals annihilate the alternating cochains of a system that
satisfies the condition on diagonals. -/
theorem ModSys.IsDiagonal.smul_eq_zero_of_mem_alt {M : ModSys.{u, w} S} (h : M.IsDiagonal Δ)
    {n : ℕ} {x : M.M n} (hx : x ∈ M.alt n) {b : S.B n} (hb : b ∈ Δ.J n) : b • x = 0 := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i, j, hij, rfl⟩ := hb
    refine h n i j x (hx.1 n _ fun hinj => hij ?_)
    refine hinj ?_
    rw [Function.update_self, Function.update_of_ne hij]; rfl
  | zero => exact zero_smul _ _
  | add b c _ _ hb hc => rw [add_smul, hb, hc, add_zero]
  | smul c b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]

namespace ModCpx

variable (D : ModCpx.{u, max u w} S)

/- The lift of an element that changes sign is alternating. -/
theorem sec_mem_alt {i n : ℕ} {x : D.Away Δ i n} (hx : x ∈ ((D.awaySeq Δ).inj i).sgn n) :
    D.sec Δ i n x ∈ (D.Y i).alt n := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨fun m φ hφ => ?_, fun σ => ?_⟩
  · rw [sec_mk, (D.Y i).pull_smul, Δ.pull_off hφ, zero_smul]
  · have h1 : D.awayMap Δ i (perm σ) (Submodule.Quotient.mk y) =
      (Equiv.Perm.sign σ : ℤ) • (Submodule.Quotient.mk y : D.Away Δ i n) := hx σ
    rw [awayMap_mk] at h1
    have h2 := congrArg (D.sec Δ i n) h1
    rw [map_zsmul, sec_mk] at h2
    rw [sec_mk, (D.Y i).pull_smul, Δ.pull_perm_off]
    exact h2

/- Under the condition on diagonals, an alternating cochain is the lift of its class. -/
theorem sec_mk_of_alt (hD : ∀ i, (D.Y i).IsDiagonal Δ) {i n : ℕ} {x : (D.Y i).M n}
    (hx : x ∈ (D.Y i).alt n) : D.sec Δ i n (Submodule.Quotient.mk x) = x := by
  have h := (hD i).smul_eq_zero_of_mem_alt hx (Δ.off_sub_one_mem n)
  rwa [sub_smul, one_smul, sub_eq_zero] at h

/- The class of an alternating cochain changes sign. -/
theorem mk_mem_sgn {i n : ℕ} {x : (D.Y i).M n} (hx : x ∈ (D.Y i).alt n) :
    (Submodule.Quotient.mk x : D.Away Δ i n) ∈ ((D.awaySeq Δ).inj i).sgn n := fun σ =>
  congrArg Submodule.Quotient.mk (hx.2 σ)

/- The differential of the class of a cochain. -/
private theorem δ_mk {i n : ℕ} (x : (D.Y i).M n) : (D.awaySeq Δ).δ n i (Submodule.Quotient.mk x) =
    (Submodule.Quotient.mk ((D.Y i).d n x) : D.Away Δ i (n + 1)) := by
  refine ((D.awaySeq Δ).δ_apply n i _).trans ?_
  rw [FinSys.d_apply]
  refine Eq.trans ?_ (map_sum (Submodule.mkQ (Δ.J (n + 1) • ⊤ :
    Submodule (S.B (n + 1)) ((D.Y i).M (n + 1)))) _ _).symm
  exact Finset.sum_congr rfl fun k _ => rfl

/- Under the condition on diagonals, the lift of the differential of an element that changes sign is
the differential of its lift. -/
theorem sec_δ (hD : ∀ i, (D.Y i).IsDiagonal Δ) {i n : ℕ} {x : D.Away Δ i n}
    (hx : x ∈ ((D.awaySeq Δ).inj i).sgn n) :
    D.sec Δ i (n + 1) ((D.awaySeq Δ).δ n i x) = (D.Y i).d n (D.sec Δ i n x) := by
  refine Eq.trans ?_ (D.sec_mk_of_alt hD (d_mem_alt (D.sec_mem_alt hx)))
  refine congrArg _ (Eq.trans ?_ (D.δ_mk _))
  exact congrArg _ (D.mk_sec Δ x).symm

/- The class map, as a semilinear map. -/
noncomputable def mkₛₗ (i n : ℕ) : (D.Y i).M n →ₛₗ[Δ.cl.{u, w} n] D.Away Δ i n where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {I : Type*}

/- Bounded families of classes have bounded lifts. -/
private theorem bdd_sec {i n : ℕ} {R : Subring (S.B n)} {x : I → D.Away Δ i n}
    (hx : Bdd (R.map (Δ.cl.{u, w} n)) x) : Bdd R fun j => D.sec Δ i n (x j) := by
  classical
  obtain ⟨s, t, hs, hx⟩ := hx
  obtain ⟨s', hs', rfl⟩ := Finset.subset_set_image_iff.mp hs
  obtain ⟨t', -, rfl⟩ := Finset.subset_set_image_iff.mp
    (show (t : Set (D.Away Δ i n)) ⊆ D.mkₛₗ i n '' Set.univ from fun y _ => by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨y, trivial, rfl⟩)
  rw [Finset.coe_image, Finset.coe_image] at hx
  obtain ⟨y, hy, e⟩ := exists_bdd_lift (D.mkₛₗ i n) hs' hx
  have h1 := hy.map_linear (LinearMap.lsmul (S.B n) ((D.Y i).M n) (Δ.off n))
  convert h1 using 2 with j
  rw [← e]; rfl

/- Bounded families of cochains have bounded classes. -/
private theorem bdd_mk {i n : ℕ} {x : I → (D.Y i).M n}
    (hx : Bdd (S.pull (Fin.elim0 : Fin 0 → Fin n)).range x) :
    Bdd ((baseSub Δ.away).R ⟨n⟩) fun j => (Submodule.Quotient.mk (x j) : D.Away Δ i n) :=
  Bdd.map (by rintro _ ⟨a, rfl⟩; exact ⟨Δ.cl 0 a, rfl⟩) (D.mkₛₗ i n) hx

private theorem baseSub_le (n : ℕ) : (baseSub (Δ.away : RingDiagram.{max u w} Inj)).R ⟨n⟩ ≤
    (S.pull (Fin.elim0 : Fin 0 → Fin n)).range.map (Δ.cl.{u, w} n) := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := Δ.cl_surjective 0 a
  exact ⟨_, ⟨a, rfl⟩, rfl⟩

private theorem top_le (n : ℕ) : (⊤ : Subring ((Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩)) ≤
    (⊤ : Subring (S.B n)).map (Δ.cl.{u, w} n) := by
  rintro a -
  obtain ⟨a, rfl⟩ := Δ.cl_surjective n a
  exact ⟨a, trivial, rfl⟩

/- The trace projector, on classes. -/
private theorem π_mk {i n : ℕ} (x : (D.Y i).M n) :
    (Δ.trace.π (D.awaySeq Δ) n i (Submodule.Quotient.mk x : D.Away Δ i n) : D.Away Δ i n) =
      Submodule.Quotient.mk (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        (D.Y i).pull σ ((Δ.exists_trace n).choose • x)) := by
  refine (Δ.trace.π_apply (D.awaySeq Δ) _).trans ?_
  refine Eq.trans ?_ (map_sum (Submodule.mkQ (Δ.J n • ⊤ :
    Submodule (S.B n) ((D.Y i).M n))) _ _).symm
  exact Finset.sum_congr rfl fun σ _ => rfl

private theorem sign_smul_sign {n : ℕ} (σ : Equiv.Perm (Fin n)) {M : Type*} [AddCommGroup M]
    (m : M) : (Equiv.Perm.sign σ : ℤ) • (Equiv.Perm.sign σ : ℤ) • m = m := by
  rw [smul_smul, Int.units_coe_mul_self, one_smul]

/- Under the condition on diagonals, the trace projector on the class of a cycle with alternating
homology class does not change the homology class. -/
private theorem exists_π_mk (hD : ∀ i, (D.Y i).IsDiagonal Δ) {i n : ℕ} (z : D.Cy i n)
    (hz : D.cls i z ∈ (D.homSys i).alt n) : ∃ w : D.Away Δ (i + 2) n,
      (Δ.trace.π (D.awaySeq Δ) n (i + 1) (Submodule.Quotient.mk z.1 : D.Away Δ (i + 1) n) :
        D.Away Δ (i + 1) n) = Submodule.Quotient.mk z.1 + D.awayD Δ (i + 1) n w := by
  let e := (Δ.exists_trace n).choose
  let z' : D.Cy i n := ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • D.pullCy i σ (e • z)
  -- the projector on homology
  have h1 : D.cls i z' = D.cls i z := by
    have h2 := (D.homSys_isDiagonal i (hD (i + 1))).smul_eq_zero_of_mem_alt hz
      (Δ.exists_trace n).choose_spec.2
    rw [sub_smul, one_smul, sub_eq_zero, Finset.sum_smul] at h2
    refine (map_sum (D.Bo i n).mkQ _ _).trans (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h2)
    refine (map_zsmul (D.Bo i n).mkQ _ _).trans ?_
    have h3 : (D.homSys i).pull σ (e • D.cls i z) =
        (Equiv.Perm.sign σ : ℤ) • S.pull σ e • D.cls i z := by
      rw [(D.homSys i).pull_smul, hz.2 σ, smul_comm]
    exact (congrArg ((Equiv.Perm.sign σ : ℤ) • ·) h3).trans (sign_smul_sign σ _)
  obtain ⟨w, hw⟩ := (D.cls_eq_zero i (z := z' - z)).mp
    ((map_sub (D.Bo i n).mkQ z' z).trans (sub_eq_zero.mpr h1))
  have hz' : z'.1 = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
      (D.Y (i + 1)).pull σ (e • z.1) := by
    refine (map_sum (D.Cy i n).subtype _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact map_zsmul (D.Cy i n).subtype _ _
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  rw [awayD_mk, hw]
  refine (D.π_mk z.1).trans ?_
  rw [← hz']
  exact congrArg Submodule.Quotient.mk (add_sub_cancel z.1 z'.1).symm

private theorem cls_add {i n : ℕ} (a b : D.Cy i n) : D.cls i (a + b) = D.cls i a + D.cls i b :=
  map_add (D.Bo i n).mkQ a b

private theorem cls_sub {i n : ℕ} (a b : D.Cy i n) : D.cls i (a - b) = D.cls i a - D.cls i b :=
  map_sub (D.Bo i n).mkQ a b

/- The two differentials commute. -/
private theorem d_d' {i n : ℕ} (x : (D.Y (i + 1)).M n) :
    D.d i (n + 1) ((D.Y (i + 1)).d n x) = (D.Y i).d n (D.d i n x) := by
  rw [FinSys.d_apply, FinSys.d_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, D.d_pull]

/- The class of an alternating cycle is alternating. -/
private theorem cls_mem_alt {i n : ℕ} {z : D.Cy i n} (hz : z.1 ∈ (D.Y (i + 1)).alt n) :
    D.cls i z ∈ (D.homSys i).alt n := by
  refine ⟨fun m φ hφ => ?_, fun σ => ?_⟩
  · rw [pull_cls, show D.pullCy i φ z = 0 from Subtype.ext (hz.1 m φ hφ)]
    exact map_zero (D.Bo i m).mkQ
  · have h : D.pullCy i σ z = (Equiv.Perm.sign σ : ℤ) • z :=
      Subtype.ext ((hz.2 σ).trans (map_zsmul (D.Cy i n).subtype (Equiv.Perm.sign σ : ℤ) z).symm)
    rw [pull_cls, h]
    exact map_zsmul (D.Bo i n).mkQ _ _

/- The differential of the homology system on classes. -/
private theorem d_cls {i n : ℕ} (z : D.Cy i n) (y : D.Cy i (n + 1))
    (h : (D.Y (i + 1)).d n z.1 = y.1) : (D.homSys i).d n (D.cls i z) = D.cls i y := by
  rw [FinSys.d_apply]
  refine Eq.trans ?_ (congrArg (D.cls i) (Subtype.ext h) : D.cls i
    ⟨(D.Y (i + 1)).d n z.1, h ▸ y.2⟩ = D.cls i y)
  have e : (⟨(D.Y (i + 1)).d n z.1, h ▸ y.2⟩ : D.Cy i (n + 1)) =
      ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) • D.pullCy i k.succAbove z := by
    refine Subtype.ext (((D.Y (i + 1)).d_apply n z.1).trans ?_)
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (map_sum (D.Cy i (n + 1)).subtype _ _).symm
    exact (map_zsmul (D.Cy i (n + 1)).subtype ((-1 : ℤ) ^ (k : ℕ))
      (D.pullCy i k.succAbove z)).symm
  rw [e]
  refine Eq.trans ?_ (map_sum (D.Bo i (n + 1)).mkQ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (map_zsmul (D.Bo i (n + 1)).mkQ _ _).symm

/- The differential between consecutive finite sets, with values in the quotient. -/
private noncomputable def awayδ (i n : ℕ) : D.Away Δ i n →+ D.Away Δ i (n + 1) :=
  (D.awaySeq Δ).δ n i

private theorem sub_awayδ {i n : ℕ} {x a c : D.Away Δ (i + 1) (n + 1)} {p b : D.Away Δ (i + 1) n}
    {w₀ : D.Away Δ (i + 2) n} {w₂ : D.Away Δ (i + 2) (n + 1)}
    (h₁ : p = b + D.awayD Δ (i + 1) n w₀) (h₂ : D.awayδ (i + 1) n b = a)
    (h₃ : D.awayD Δ (i + 1) (n + 1) w₂ = a - x - c) :
    x - D.awayδ (i + 1) n p =
      -c + D.awayD Δ (i + 1) (n + 1) (-w₂ - D.awayδ (i + 2) n w₀) := by
  have h : D.awayδ (i + 1) n (D.awayD Δ (i + 1) n w₀) =
      D.awayD Δ (i + 1) (n + 1) (D.awayδ (i + 2) n w₀) := (D.awaySeq Δ).δ_d n (i + 1) w₀
  rw [h₁, map_add, h₂, h, map_sub, map_neg, h₃]
  abel

/- **The comparison property away from the diagonals** holds for a complex of systems that satisfy
the condition on diagonals, if the complexes of bounded families in its homology systems are exact
next to every nonempty second block. -/
theorem comparison_awaySeq (hD : ∀ i, (D.Y i).IsDiagonal Δ)
    (hex : ∀ (I : Type (max u w)) i q, ExactSeq ((D.homSys i).blockSys I (Fin (q + 1))).d) :
    (baseSub Δ.away).Comparison (D.awaySeq Δ) := by
  intro I n i x hx hc hs hδ
  -- alternating lifts of the cycles
  let x' : I → D.Cy i (n + 1) := fun j => ⟨D.sec Δ (i + 1) (n + 1) (x j), by
    refine (D.d_sec Δ _).trans ?_
    exact (congrArg _ (hc j)).trans (map_zero _)⟩
  have hx' : Bdd (⊤ : Subring (S.B (n + 1))) fun j => D.cls i (x' j) :=
    (Bdd.of_injective (D.Cy i (n + 1)).subtype Subtype.val_injective
      (D.bdd_sec (hx.mono (top_le _)))).map_linear (D.Bo i (n + 1)).mkQ
  have halt : ∀ j, D.cls i (x' j) ∈ (D.homSys i).alt (n + 1) := fun j =>
    D.cls_mem_alt (D.sec_mem_alt (hs j))
  -- the differential of the lifts is negligible in homology
  obtain ⟨z, w, hz, hw⟩ := hδ
  let z' : I → D.Cy i (n + 2) := fun j =>
    ⟨D.sec Δ (i + 1) (n + 2) (z j), by
      have h1 : D.awayD Δ i (n + 2) (z j) = 0 := by
        have h2 : z j = (D.awaySeq Δ).δ (n + 1) (i + 1) (x j) -
            ((D.awaySeq Δ).X ⟨n + 2⟩).d (i + 1) (w j) := eq_sub_of_add_eq (hw j).symm
        have h3 : ((D.awaySeq Δ).X ⟨n + 2⟩).d i (z j) = 0 := by
          rw [h2, map_sub, ← (D.awaySeq Δ).δ_d, hc, map_zero, ((D.awaySeq Δ).X _).d_d, sub_zero]
        exact h3
      refine (D.d_sec Δ _).trans ((congrArg _ h1).trans (map_zero _))⟩
  have hδx : ∀ j, (D.homSys i).d (n + 1) (D.cls i (x' j)) = D.cls i (z' j) := fun j => by
    let y : D.Cy i (n + 2) := z' j + ⟨D.d (i + 1) (n + 2) (D.sec Δ (i + 2) (n + 2) (w j)),
      D.d_d i (n + 2) _⟩
    have h1 : (D.Y (i + 1)).d (n + 1) (x' j).1 = y.1 := by
      refine (D.sec_δ hD (hs j)).symm.trans ((congrArg _ (hw j)).trans ?_)
      refine (map_add (D.sec Δ (i + 1) (n + 2)) (z j) _).trans (congrArg (_ + ·) ?_)
      exact (D.d_sec Δ (w j)).symm
    rw [D.d_cls (x' j) y h1]
    refine (D.cls_add _ _).trans ((congrArg (D.cls i (z' j) + ·) ?_).trans (add_zero _))
    exact (D.cls_eq_zero i).mpr ⟨_, rfl⟩
  have hd : Bdd (S.pull (Fin.elim0 : Fin 0 → Fin (n + 2))).range
      fun j => (D.homSys i).d (n + 1) (D.cls i (x' j)) := by
    simp only [hδx]
    exact (Bdd.of_injective (D.Cy i (n + 2)).subtype Subtype.val_injective
      (D.bdd_sec (hz.mono (baseSub_le _)))).map_linear (D.Bo i (n + 2)).mkQ
  obtain ⟨y, hy, hya, hyx⟩ := (D.homSys i).exists_sub_bdd (I := I)
    (D.homSys_isDiagonal i (hD (i + 1))) (hex I i) n (fun j => D.cls i (x' j)) hx' halt hd
  -- cycles in the classes, and the difference of the classes
  obtain ⟨ζ, hζ, hζ'⟩ := hy.exists_lift (D.Bo i n).mkQ (Submodule.mkQ_surjective _)
  have hζy : ∀ j, D.cls i (ζ j) = y j := fun j => congrFun hζ' j
  choose w₀ hw₀ using fun j => D.exists_π_mk hD (ζ j) (by rw [hζy]; exact hya j)
  obtain ⟨z₂, hz₂, hz₂'⟩ := hyx.exists_lift (D.Bo i (n + 1)).mkQ (Submodule.mkQ_surjective _)
  let dζ : I → D.Cy i (n + 1) := fun j => ⟨(D.Y (i + 1)).d n (ζ j).1, by
    refine (D.d_d' _).trans ((congrArg _ (ζ j).2).trans (map_zero _))⟩
  have hw₂ : ∀ j, ∃ w₂, D.d (i + 1) (n + 1) w₂ = (dζ j - x' j - z₂ j).1 := fun j => by
    refine (D.cls_eq_zero i).mp ?_
    have h1 : D.cls i (z₂ j) = (D.homSys i).d n (y j) - D.cls i (x' j) := congrFun hz₂' j
    rw [D.cls_sub, D.cls_sub, h1, ← hζy, D.d_cls (ζ j) (dζ j) rfl, sub_self]
  choose w₂ hw₂ using hw₂
  have hcyc : ∀ {m : ℕ} (c : D.Cy i m),
      ((D.awaySeq Δ).X ⟨m⟩).d i (Submodule.Quotient.mk c.1 : D.Away Δ (i + 1) m) = 0 := fun c =>
    congrArg Submodule.Quotient.mk c.2
  let b : I → ((D.awaySeq Δ).X ⟨n⟩).X (i + 1) := fun j =>
    (Submodule.Quotient.mk (ζ j).1 : D.Away Δ (i + 1) n)
  refine ⟨fun j => Δ.trace.π (D.awaySeq Δ) n (i + 1) (b j), (topSub _).bdd_π _ ?_, fun j => ?_,
    fun j => Δ.trace.π_mem _ _,
    fun j => -(Submodule.Quotient.mk (z₂ j).1 : D.Away Δ (i + 1) (n + 1)),
    fun j => -(Submodule.Quotient.mk (w₂ j) : D.Away Δ (i + 2) (n + 1)) -
      D.awayδ (i + 2) n (w₀ j), ?_, fun j => ?_⟩
  · exact Bdd.map (fun _ _ => trivial) (D.mkₛₗ (i + 1) n) (hζ.map_linear (D.Cy i n).subtype)
  · refine (Δ.trace.π_d (D.awaySeq Δ) (b j)).symm.trans ?_
    rw [show ((D.awaySeq Δ).X ⟨n⟩).d i (b j) = 0 from hcyc (ζ j), map_zero]
  · exact (D.bdd_mk (hz₂.map_linear (D.Cy i (n + 1)).subtype)).neg
  · refine D.sub_awayδ (hw₀ j) (D.δ_mk (ζ j).1) ?_
    rw [awayD_mk, hw₂]
    have h3 : (Submodule.Quotient.mk (x' j).1 : D.Away Δ (i + 1) (n + 1)) = x j := D.mk_sec Δ _
    rw [← h3]; rfl

end ModCpx

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end

@[expose] public section

/-! ## Complexes of systems with additional zero terms

Zero terms at the end of a complex of systems make room for the shifts in its total complex. Let the
rings have elements of trace one, and let them be zero for the sets of at least `P` elements.

A map of complexes of systems that is bijective on homology except in the last degree gives a
quasi-isomorphism of the total complexes if, in both complexes, every element of index `p` that
changes sign at the set of `p` elements is zero.

Suppose that the rings are also flat and of finite presentation over the ring of the empty set. Let
a complex of systems be zero at the empty set and in its last term, be perfect at every finite set,
with one bound for the degrees, and have the comparison property for the images of the ring of the
empty set. Add `P` zero terms at its end. Then quasi-isomorphisms join the total complex of the
result to a perfect complex. -/

open CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion

universe v

variable {k : Type v} [CommRing k]

/- The terms of a complex with a zero term at the end. -/
def ModSeq.padX (M : ModSeq k) : ℕ → ModuleCat.{v} k
  | 0 => ModuleCat.of k PUnit
  | i + 1 => M.X i

/- The differentials of a complex with a zero term at the end. -/
def ModSeq.padD (M : ModSeq k) : ∀ i, M.padX (i + 1) →ₗ[k] M.padX i
  | 0 => 0
  | i + 1 => M.d i

/- A complex with a zero term at the end. -/
def ModSeq.pad (M : ModSeq k) : ModSeq k where
  X := M.padX
  d := M.padD
  d_d
    | 0, _ => rfl
    | i + 1, x => M.d_d i x

/- The map of complexes with a zero term at the end. -/
private def ModSeq.QIso.padF {P M : ModSeq k} (q : ModSeq.QIso P M) : ∀ i, P.padX i →ₗ[k] M.padX i
  | 0 => 0
  | i + 1 => q.f i

/- Quasi-isomorphisms of complexes with a zero term at the end. -/
private def ModSeq.QIso.pad {P M : ModSeq k} (q : ModSeq.QIso P M) : ModSeq.QIso P.pad M.pad where
  f := q.padF
  comm
    | 0, _ => rfl
    | i + 1, x => q.comm i x
  surj
    | 0, _, _ => ⟨PUnit.unit, trivial, 0, rfl⟩
    | 1, y, _ => by
      obtain ⟨p, -, w, hw⟩ := q.surj 0 y trivial
      exact ⟨p, rfl, w, hw⟩
    | i + 2, y, hy => q.surj (i + 1) y hy
  inj
    | 0, _, _, _ => ⟨0, rfl⟩
    | 1, p, _, h => q.inj 0 p trivial h
    | i + 2, p, hp, h => q.inj (i + 1) p hp h

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

open AlternatingCochains BoundedFamily ProductCriterion

universe v

section Pad

variable {Φ : Type} [Category.{0} Φ] {C : RingDiagram.{v} Φ}

/- The maps of a complex of systems with a zero term at the end. -/
def SysSeq.padMap (X : SysSeq C) {p q : Φ} (f : p ⟶ q) : ∀ i, (X.X p).padX i →+ (X.X q).padX i
  | 0 => 0
  | i + 1 => X.map f i

/- A complex of systems with a zero term at the end. -/
def SysSeq.pad (X : SysSeq C) : SysSeq C where
  X p := (X.X p).pad
  map f := X.padMap f
  map_smul f
    | 0, _, _ => rfl
    | i + 1, c, x => X.map_smul f i c x
  map_id
    | 0, _ => rfl
    | i + 1, x => X.map_id i x
  map_map f g
    | 0, _ => rfl
    | i + 1, x => X.map_map f g i x
  map_d f
    | 0, _ => rfl
    | i + 1, x => X.map_d f i x

/- Quasi-isomorphisms of complexes of systems with a zero term at the end. -/
private def SysQIso.pad {Y X : SysSeq C} (Q : SysQIso Y X) : SysQIso Y.pad X.pad where
  q p := (Q.q p).pad
  natural f
    | 0, _ => rfl
    | i + 1, x => Q.natural f i x

/- A complex of systems with `m` zero terms at the end. -/
def SysSeq.padN (X : SysSeq C) : ℕ → SysSeq C
  | 0 => X
  | m + 1 => (X.padN m).pad

/- Quasi-isomorphisms of complexes of systems with zero terms at the end. -/
private def SysQIso.padN {Y X : SysSeq C} (Q : SysQIso Y X) : ∀ m, SysQIso (Y.padN m) (X.padN m)
  | 0 => Q
  | m + 1 => (Q.padN m).pad

/- The last terms of a padded complex vanish. -/
theorem SysSeq.padN_subsingleton (X : SysSeq C) (p : Φ) :
    ∀ m i, i < m → Subsingleton (((X.padN m).X p).X i)
  | m + 1, 0, _ => (inferInstance : Subsingleton PUnit)
  | m + 1, i + 1, h => SysSeq.padN_subsingleton X p m i (by omega)

/- A property of modules that holds for the zero module passes to padded complexes. -/
private theorem SysSeq.padN_prop (X : SysSeq C) (p : Φ) {Q : ModuleCat.{v} (C.C p) → Prop}
    (h0 : Q (ModuleCat.of _ PUnit)) (h : ∀ i, Q ((X.X p).X i)) : ∀ m i, Q (((X.padN m).X p).X i)
  | 0, i => h i
  | _ + 1, 0 => h0
  | m + 1, i + 1 => SysSeq.padN_prop X p h0 h m i

/- If a complex vanishes above the index `l`, the complex with `m` more zero terms vanishes above
`l + m`. -/
private theorem SysSeq.padN_subsingleton_of_lt (X : SysSeq C) (p : Φ) {l : ℕ}
    (h : ∀ i, l < i → Subsingleton ((X.X p).X i)) :
    ∀ m i, l + m < i → Subsingleton (((X.padN m).X p).X i)
  | 0, i, hi => h i hi
  | m + 1, 0, hi => by omega
  | m + 1, i + 1, hi => SysSeq.padN_subsingleton_of_lt X p h m i (by omega)

/- Exactness at an object passes to padded complexes. -/
private theorem SysSeq.padN_exact (X : SysSeq C) (p : Φ)
    (h0 : ∀ x : (X.X p).X 0, ∃ w, (X.X p).d 0 w = x)
    (h : ∀ i x, (X.X p).d i x = 0 → ∃ w, (X.X p).d (i + 1) w = x) :
    ∀ m, (∀ x : ((X.padN m).X p).X 0, ∃ w, ((X.padN m).X p).d 0 w = x) ∧
      ∀ i x, ((X.padN m).X p).d i x = 0 → ∃ w, ((X.padN m).X p).d (i + 1) w = x
  | 0 => ⟨h0, h⟩
  | m + 1 => by
    have ih := SysSeq.padN_exact X p h0 h m
    refine ⟨fun x => ⟨0, rfl⟩, ?_⟩
    rintro (_ | i) x hx
    · exact ih.1 x
    · exact ih.2 i x hx

end Pad

variable {C : RingDiagram.{v} Inj}

/- If the last terms of a complex are zero, the comparison property passes to the complex with
another zero term at the end. -/
private theorem SubDiagram.Comparison.pad {S : SubDiagram C} {X : SysSeq C} (h : S.Comparison X)
    (h0 : ∀ n, Subsingleton ((X.X ⟨n⟩).X 0)) : S.Comparison X.pad := by
  rintro I n (_ | i) x hx hc hs hδ
  · have := h0 (n + 1)
    refine ⟨0, bdd_zero _, fun _ => map_zero _, fun _ => zero_mem _, 0, 0, bdd_zero _, fun j => ?_⟩
    exact Subsingleton.elim (α := (X.X ⟨n + 1⟩).X 0) _ _
  · exact h I n i x hx hc hs hδ

/- If the last terms of a complex are zero, the comparison property passes to the padded
complexes. -/
private theorem SubDiagram.Comparison.padN {S : SubDiagram C} {X : SysSeq C} (h : S.Comparison X)
    (h0 : ∀ n, Subsingleton ((X.X ⟨n⟩).X 0)) : ∀ m, S.Comparison (X.padN m)
  | 0 => h
  | 1 => h.pad h0
  | m + 2 => (h.padN h0 (m + 1)).pad fun n => X.padN_subsingleton ⟨n⟩ (m + 1) 0 (by omega)

/- Maps of complexes of systems that are bijective on homology except in the last degree. -/
structure SysMap (Y X : SysSeq C) where
  /- The maps. -/
  f : ∀ p i, (Y.X p).X i →ₗ[C.C p] (X.X p).X i
  comm : ∀ p i x, (X.X p).d i (f p (i + 1) x) = f p i ((Y.X p).d i x)
  natural : ∀ {p r : Inj} (g : p ⟶ r) (i : ℕ) x, X.map g i (f p i x) = f r i (Y.map g i x)
  surj : ∀ p i y, (X.X p).d i y = 0 → ∃ x, (Y.X p).d i x = 0 ∧ ∃ w,
    f p (i + 1) x = y + (X.X p).d (i + 1) w
  inj : ∀ p i x, (Y.X p).d i x = 0 → (∃ w, f p (i + 1) x = (X.X p).d (i + 1) w) →
    ∃ y, (Y.X p).d (i + 1) y = x

/- A quasi-isomorphism of complexes of systems is bijective on homology. -/
private def SysQIso.toSysMap {Y X : SysSeq C} (Q : SysQIso Y X) : SysMap Y X where
  f p i := (Q.q p).f i
  comm p i x := (Q.q p).comm i x
  natural g i x := Q.natural g i x
  surj p i y hy := (Q.q p).surj (i + 1) y hy
  inj p i x hx h := (Q.q p).inj (i + 1) x hx h

/- The map of the complexes without the last term. -/
private def SysMap.tail {Y X : SysSeq C} (Q : SysMap Y X) : SysMap Y.tail X.tail where
  f p i := Q.f p (i + 1)
  comm p i x := Q.comm p (i + 1) x
  natural g i x := Q.natural g (i + 1) x
  surj p i y hy := Q.surj p (i + 1) y hy
  inj p i x hx h := Q.inj p (i + 1) x hx h

/- The map of the complexes without the last terms. -/
private def SysMap.tailN {Y X : SysSeq C} (Q : SysMap Y X) : ∀ m, SysMap (Y.tailN m) (X.tailN m)
  | 0 => Q
  | m + 1 => (Q.tailN m).tail

namespace SysMap

variable {Y X : SysSeq C} (Q : SysMap Y X)

/- The map on elements that change sign. -/
private def sg (n i : ℕ) : Y.sg n i →ₗ[C.C ⟨0⟩] X.sg n i where
  toFun x := ⟨Q.f ⟨n⟩ i x.1, fun σ => (Q.natural (perm σ) i x.1).trans
    ((congrArg _ (x.2 σ)).trans (map_zsmul (Q.f ⟨n⟩ i) _ _))⟩
  map_add' x y := Subtype.ext (map_add (Q.f ⟨n⟩ i) x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul (Q.f ⟨n⟩ i) (C.map (zeroTo n) a) x.1)

/- The map commutes with the differential between consecutive finite sets. -/
private theorem sg_δ (n i : ℕ) (x : Y.sg n i) :
    X.sgnδ n i (Q.sg n i x) = Q.sg (n + 1) i (Y.sgnδ n i x) := by
  refine Subtype.ext ?_
  change X.δ n i (Q.f ⟨n⟩ i x.1) = Q.f ⟨n + 1⟩ i (Y.δ n i x.1)
  rw [X.δ_apply, Y.δ_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, Q.natural]

/- The map commutes with the signed differential of the complexes. -/
private theorem sg_v (n i : ℕ) (x : Y.sg n (i + 1)) : X.sgnV n i (Q.sg n (i + 1) x) =
    Q.sg n i (Y.sgnV n i x) := by
  refine Subtype.ext ?_
  change (-1 : ℤ) ^ n • (X.X ⟨n⟩).d i (Q.f ⟨n⟩ (i + 1) x.1) =
    Q.f ⟨n⟩ i ((-1 : ℤ) ^ n • (Y.X ⟨n⟩).d i x.1)
  rw [map_zsmul, Q.comm]

/- The map of double complexes. -/
private def double : DoubleData.Map Y.sgnDouble X.sgnDouble where
  f p i := ((Q.tailN p).sg p i).toAddMonoidHom
  δ p i x := (Q.tailN p).sg_δ p (i + 1) x
  v p i x := (Q.tailN p).sg_v p i x

private theorem sgnV_eq_zero {Z : SysSeq C} {n i : ℕ} {x : Z.sg n (i + 1)} (h : Z.sgnV n i x = 0) :
    (Z.X ⟨n⟩).d i x.1 = 0 := by
  have h1 : (-1 : ℤ) ^ n • (Z.X ⟨n⟩).d i x.1 = 0 := congrArg Subtype.val h
  have h2 := congrArg ((-1 : ℤ) ^ n • ·) h1
  simpa only [smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, smul_zero] using h2

private theorem exists_sgnV {Z : SysSeq C} (E : Trace C) {n i : ℕ} (w : (Z.X ⟨n⟩).X (i + 1)) :
    ∃ w' : Z.sg n (i + 1), (Z.sgnV n i w').1 = E.π Z n i ((Z.X ⟨n⟩).d i w) := by
  refine ⟨(-1 : ℤ) ^ n • ⟨E.π Z n (i + 1) w, E.π_mem Z w⟩, ?_⟩
  rw [map_zsmul]
  change (-1 : ℤ) ^ n • (-1 : ℤ) ^ n • (Z.X ⟨n⟩).d i (E.π Z n (i + 1) w) = _
  rw [smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, E.π_d]

private theorem π_f (E : Trace C) {n i : ℕ} (x : (Y.X ⟨n⟩).X i) :
    E.π X n i (Q.f ⟨n⟩ i x) = Q.f ⟨n⟩ i (E.π Y n i x) := by
  rw [E.π_apply, E.π_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, ← map_smul (Q.f ⟨n⟩ i) (E.e n) x, Q.natural]

private theorem sg_surj (E : Trace C) {n i : ℕ} (y : X.sg n (i + 1)) (hy : X.sgnV n i y = 0) :
    ∃ x, Y.sgnV n i x = 0 ∧ ∃ w, Q.sg n (i + 1) x = y + X.sgnV n (i + 1) w := by
  obtain ⟨x, hx, w, hw⟩ := Q.surj ⟨n⟩ i y.1 (sgnV_eq_zero hy)
  obtain ⟨w', hw'⟩ := exists_sgnV E w
  refine ⟨⟨E.π Y n (i + 1) x, E.π_mem Y x⟩, Subtype.ext ?_, w', Subtype.ext ?_⟩
  · change (-1 : ℤ) ^ n • (Y.X ⟨n⟩).d i (E.π Y n (i + 1) x) = 0
    rw [← E.π_d, hx, map_zero, smul_zero]
  · change Q.f ⟨n⟩ (i + 1) (E.π Y n (i + 1) x) = y.1 + (X.sgnV n (i + 1) w').1
    rw [hw', ← Q.π_f, hw, map_add, E.π_eq X y.2]

private theorem sg_inj (E : Trace C) {n i : ℕ} (x : Y.sg n (i + 1)) (hx : Y.sgnV n i x = 0)
    (h : ∃ w, Q.sg n (i + 1) x = X.sgnV n (i + 1) w) : ∃ y, Y.sgnV n (i + 1) y = x := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨y, hy⟩ := Q.inj ⟨n⟩ i x.1 (sgnV_eq_zero hx) ⟨(-1 : ℤ) ^ n • w.1, by
    rw [map_zsmul]; exact congrArg Subtype.val hw⟩
  obtain ⟨w', hw'⟩ := exists_sgnV E y
  exact ⟨w', Subtype.ext (by rw [hw', hy, E.π_eq Y x.2])⟩

/- If the rings have elements of trace one, and the groups of index zero of the source are zero, the
map of double complexes is bijective on the cohomology of every row in positive indices, and
injective on it in index zero. -/
private theorem rowQuasiIso (E : Trace C) (h0 : ∀ p, Subsingleton ((Y.tailN p).sg p 0)) :
    Q.double.RowQuasiIso where
  surj p _ y hy := (Q.tailN p).sg_surj E y hy
  inj₀ p _ _ := ⟨0, (h0 p).elim _ _⟩
  inj p _ x hx h := (Q.tailN p).sg_inj E x hx h

include Q in
/- **Quasi-isomorphisms of total complexes.** -/
private theorem nonempty_qiso_tot (E : Trace C) {P : ℕ} (hP : ∀ n, P ≤ n → Subsingleton (C.C ⟨n⟩))
    (hY : ∀ p, Subsingleton ((Y.tailN p).sg p 0)) (hX : ∀ p, Subsingleton ((X.tailN p).sg p 0)) :
    Nonempty (ModSeq.QIso Y.tot X.tot) := by
  have hs : ∀ (Z : SysSeq C) p, P ≤ p → ∀ i, Subsingleton ((Z.tailN p).sg p i) := fun Z p hp i => by
    have := hP p hp
    have := Module.subsingleton (C.C ⟨p⟩) (((Z.tailN p).X ⟨p⟩).X i)
    exact ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  have hq := Q.rowQuasiIso E hY
  let F : ∀ i, Y.tot.X i →ₗ[C.C ⟨0⟩] X.tot.X i := fun i =>
    LinearMap.pi fun p => (Q.tailN p).sg p i ∘ₗ LinearMap.proj p
  refine ⟨⟨F, fun i x => funext fun p => Q.double.D_f i x p, ?_, ?_⟩⟩
  · rintro (_ | i) y hy
    · exact ⟨0, trivial, 0, funext fun p => (hX p).elim _ _⟩
    · obtain ⟨x, hx, w, hw⟩ := DoubleData.Map.RowQuasiIso.exists_tot_lift (P := P) Q.double hq
        (hs Y) (hs X) i y hy
      exact ⟨x, hx, w, funext hw⟩
  · rintro (_ | i) x hx ⟨w, hw⟩
    · exact ⟨0, funext fun p => (hY p).elim _ _⟩
    · exact DoubleData.Map.RowQuasiIso.exists_tot_eq (P := P) Q.double hq (hs Y) (hs X) i x hx w
        fun p => congrFun hw p

end SysMap

/- If the rings vanish for the sets of at least `P` elements, the groups of index zero of the double
complex of a complex with `P` more zero terms vanish. -/
theorem SysSeq.sg_padN_subsingleton (X : SysSeq C) {P : ℕ}
    (hP : ∀ n, P ≤ n → Subsingleton (C.C ⟨n⟩)) (p : ℕ) :
    Subsingleton (((X.padN P).tailN p).sg p 0) := by
  suffices h : Subsingleton ((((X.padN P).tailN p).X ⟨p⟩).X 0) from
    ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  rcases lt_or_ge p P with hp | hp
  · rw [SysSeq.tailN_X]; exact X.padN_subsingleton ⟨p⟩ P _ (by omega)
  · have := hP p hp
    exact Module.subsingleton (C.C ⟨p⟩) _

/- **The total complex is perfect.** Let the rings have elements of trace one, be flat and of finite
presentation over the ring of the empty set, and be zero for the sets of at least `P` elements. Let
`X` be a complex of systems that is perfect in the degrees `0, …, l` at every finite set, is zero at
the empty set and in its last term, and has the comparison property for the images of the ring of
the empty set. Add `P` zero terms at the end of `X`. Then a zigzag of quasi-isomorphisms joins the
total complex of the result to a complex of finite projective modules in the degrees
`0, …, l + P`. -/
theorem SysSeq.exists_tot_model (E : Trace C) (hfp : ∀ n, (C.map (zeroTo n)).FinitePresentation)
    (hflat : ∀ n, (C.map (zeroTo n)).Flat) {P l : ℕ}
    (hP : ∀ n, P ≤ n → Subsingleton (C.C ⟨n⟩)) (X : SysSeq C) (hX : ∀ p, (X.X p).Perf l)
    (hX₀ : ∀ n, Subsingleton ((X.X ⟨n⟩).X 0)) (h₀ : ∀ i, Subsingleton ((X.X ⟨0⟩).X i))
    (h : (baseSub C).Comparison X) :
    ∃ T T' : ModSeq (C.C ⟨0⟩), Nonempty (ModSeq.QIso T (X.padN P).tot) ∧
      Nonempty (ModSeq.QIso T T') ∧ T'.Perf (l + P) := by
  obtain ⟨Y, K, ⟨Q⟩, ⟨Q'⟩, hK, hKl⟩ := exists_model l X hX
  -- exactness at the empty set
  have hY₀ : (∀ x : (Y.X ⟨0⟩).X 0, ∃ w, (Y.X ⟨0⟩).d 0 w = x) ∧
      ∀ i x, (Y.X ⟨0⟩).d i x = 0 → ∃ w, (Y.X ⟨0⟩).d (i + 1) w = x := by
    refine ⟨fun x => (Q.q ⟨0⟩).inj 0 x trivial ⟨0, (h₀ 0).elim _ _⟩, fun i x hx =>
      (Q.q ⟨0⟩).inj (i + 1) x hx ⟨0, (h₀ (i + 1)).elim _ _⟩⟩
  have hK₀ : (∀ x : (K.X ⟨0⟩).X 0, ∃ w, (K.X ⟨0⟩).d 0 w = x) ∧
      ∀ i x, (K.X ⟨0⟩).d i x = 0 → ∃ w, (K.X ⟨0⟩).d (i + 1) w = x := by
    refine ⟨fun x => ?_, fun i x hx => ?_⟩
    · obtain ⟨y, -, w, hw⟩ := (Q'.q ⟨0⟩).surj 0 x trivial
      obtain ⟨y, rfl⟩ := hY₀.1 y
      exact ⟨(Q'.q ⟨0⟩).f 1 y - w, by rw [map_sub, (Q'.q ⟨0⟩).comm, hw, add_sub_cancel_right]⟩
    · obtain ⟨y, hy, w, hw⟩ := (Q'.q ⟨0⟩).surj (i + 1) x hx
      obtain ⟨y, rfl⟩ := hY₀.2 i y hy
      exact ⟨(Q'.q ⟨0⟩).f (i + 2) y - w, by
        rw [map_sub, (Q'.q ⟨0⟩).comm, hw, add_sub_cancel_right]⟩
  refine ⟨(Y.padN P).tot, (K.padN P).tot,
    (Q.padN P).toSysMap.nonempty_qiso_tot E hP (Y.sg_padN_subsingleton hP)
      (X.sg_padN_subsingleton hP),
    (Q'.padN P).toSysMap.nonempty_qiso_tot E hP (Y.sg_padN_subsingleton hP)
      (K.sg_padN_subsingleton hP), ?_⟩
  refine SysSeq.perf_tot E hfp hflat hP (fun n i => ?_) (fun n => K.padN_subsingleton_of_lt ⟨n⟩
    (hKl ⟨n⟩) P) (fun n => K.padN_subsingleton ⟨n⟩ P) (K.padN_exact ⟨0⟩ hK₀.1 hK₀.2 P).2 ?_
  · exact K.padN_prop ⟨n⟩ (Q := fun M => Module.Finite (C.C ⟨n⟩) M ∧ Module.Projective (C.C ⟨n⟩) M)
      ⟨(inferInstance : Module.Finite (C.C ⟨n⟩) PUnit.{v + 1}),
        (inferInstance : Module.Projective (C.C ⟨n⟩) PUnit.{v + 1})⟩ (hK ⟨n⟩) P i
  · exact ((h.padN hX₀ P).of_source E (Q.padN P)).of_target E (Q'.padN P)

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.SystemModel

end

@[expose] public section

/-! ## Perfection away from the diagonals

The functions away from the diagonals form a direct factor of the ring of all functions. Hence flat
algebras of finite presentation and perfect complexes stay so away from the diagonals. -/

open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion

universe v

/- **Perfection over a direct factor.** -/
private theorem Perf.of_factor {R C : Type v} [CommRing R] [CommRing C] [Algebra R C]
    (s : C →ₗ[R] R)
    (hs : ∀ c, algebraMap R C (s c) = c) {M : ModSeq R} {N : ModSeq C} {l : ℕ} (h : M.Perf l)
    (μ : ∀ i, M.X i →+ N.X i) (σ : ∀ i, N.X i →+ M.X i)
    (hμ : ∀ i (r : R) x, μ i (r • x) = algebraMap R C r • μ i x) (hμσ : ∀ i x, μ i (σ i x) = x)
    (hσμ : ∀ i x, σ i (μ i x) = s 1 • x) (hμd : ∀ i x, μ i (M.d i x) = N.d i (μ (i + 1) x))
    (hσd : ∀ i x, σ i (N.d i x) = M.d i (σ (i + 1) x)) : N.Perf l := by
  obtain ⟨K, hK, hl, ⟨q⟩⟩ := h
  have hsurj : Function.Surjective (algebraMap R C) := fun c => ⟨s c, hs c⟩
  have he : algebraMap R C (s 1) = 1 := hs 1
  -- the base change, and its elements
  let K' : ModSeq C :=
    { X := fun i => ModuleCat.of C (C ⊗[R] K.X i)
      d := fun i => (K.d i).baseChange C
      d_d := fun i z => by
        change (K.d i).baseChange C ((K.d (i + 1)).baseChange C z) = 0
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          show K.d i ∘ₗ K.d (i + 1) = 0 from LinearMap.ext fun x => K.d_d i x,
          LinearMap.baseChange_zero]
        rfl }
  have hel : ∀ i (z : C ⊗[R] K.X i), ∃ x, (1 : C) ⊗ₜ[R] x = z := fun i z => by
    induction z with
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, TensorProduct.tmul_add _ _ _⟩
    | tmul c x =>
      obtain ⟨r, rfl⟩ := hsurj c
      refine ⟨r • x, ?_⟩
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  have hz : ∀ i (x : K.X i), (1 : C) ⊗ₜ[R] x = 0 → s 1 • x = 0 := fun i x hx => by
    have h1 := congrArg (TensorProduct.lid R (K.X i) ∘ s.rTensor (K.X i)) hx
    simpa using h1
  have h1e : ∀ i (x : K.X i), (1 : C) ⊗ₜ[R] (s 1 • x) = 1 ⊗ₜ[R] x := fun i x => by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, he, mul_one]
  -- the map to `N`
  let _ : ∀ i, Module R (N.X i) := fun i => Module.compHom _ (algebraMap R C)
  have : ∀ i, IsScalarTower R C (N.X i) := fun i => ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let g : ∀ i, C ⊗[R] K.X i →ₗ[C] N.X i := fun i =>
    LinearMap.liftBaseChange C
      ({ toFun := fun x => μ i (q.f i x)
         map_add' := fun x y => by rw [map_add, map_add]
         map_smul' := fun r x => by rw [map_smul, hμ]; rfl } : K.X i →ₗ[R] N.X i)
  have hg : ∀ i x, g i (1 ⊗ₜ x) = μ i (q.f i x) := fun i x =>
    (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)
  refine ⟨K', fun i => ?_, fun i hi => ?_, ⟨⟨g, fun i z => ?_, ?_, ?_⟩⟩⟩
  · have := (hK i).1; have := (hK i).2
    exact ⟨(inferInstance : Module.Finite C (C ⊗[R] K.X i)),
      (inferInstance : Module.Projective C (C ⊗[R] K.X i))⟩
  · have := hl i hi
    exact (inferInstance : Subsingleton (C ⊗[R] K.X i))
  · obtain ⟨x, rfl⟩ := hel _ z
    change N.d i (g (i + 1) (1 ⊗ₜ x)) = g i ((K.d i).baseChange C (1 ⊗ₜ x))
    rw [LinearMap.baseChange_tmul, hg, hg, ← hμd, q.comm]
  · -- surjectivity on homology
    intro i y hy
    have hc : M.Cyc i (σ i y) := by
      rcases i with _ | i
      · trivial
      · change M.d i (σ (i + 1) y) = 0
        rw [← hσd, show N.d i y = 0 from hy, map_zero]
    obtain ⟨p, hp, w, hw⟩ := q.surj i _ hc
    refine ⟨(1 : C) ⊗ₜ[R] p, ?_, μ (i + 1) w, ?_⟩
    · rcases i with _ | i
      · trivial
      · change (K.d i).baseChange C (1 ⊗ₜ p) = 0
        rw [LinearMap.baseChange_tmul, show K.d i p = 0 from hp, TensorProduct.tmul_zero]
    · rw [hg, hw, map_add, hμσ, hμd]
  · -- injectivity on homology
    intro i z hzc ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := hel i z
    rw [hg] at hw
    obtain ⟨p, hp⟩ := q.inj i (s 1 • x) (by
      rcases i with _ | i
      · trivial
      · change K.d i (s 1 • x) = 0
        rw [map_smul]
        refine hz i _ ?_
        have h2 : (K.d i).baseChange C (1 ⊗ₜ x) = 0 := hzc
        rwa [LinearMap.baseChange_tmul] at h2) ⟨σ (i + 1) w, by
          rw [map_smul, ← hσμ, hw, hσd]⟩
    refine ⟨(1 : C) ⊗ₜ[R] p, ?_⟩
    change (K.d i).baseChange C (1 ⊗ₜ p) = 1 ⊗ₜ x
    rw [LinearMap.baseChange_tmul, hp, h1e]

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.ProductCriterion

namespace MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

open SystemModel ProductCriterion

universe u w

namespace RingSys.Diagonal

variable {S : RingSys.{u}} (Δ : S.Diagonal)

/- The ring of functions away from the diagonals is zero if all functions are supported on them. -/
theorem away_subsingleton {n : ℕ} (h : Δ.J n = ⊤) :
    Subsingleton ((Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_one (Δ.cl.{u, w} n), eq_comm, Δ.cl_eq_zero, h]
  trivial

private theorem J_zero : Δ.J 0 = ⊥ :=
  Ideal.span_eq_bot.mpr fun _ ⟨i, _⟩ => i.elim0

/- The class map for the empty set is bijective. -/
theorem cl_zero_bijective : Function.Bijective (Δ.cl.{u, w} 0) :=
  ⟨(injective_iff_map_eq_zero _).mpr fun x hx => by
    simpa [Δ.J_zero] using Δ.cl_eq_zero.mp hx, Δ.cl_surjective 0⟩

/- Lifts of functions away from the diagonals: multiplication by the function `off`. -/
private noncomputable def secB (n : ℕ) : (Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩ →+ S.B n :=
  (Submodule.liftQ (Δ.J n) (LinearMap.lsmul (S.B n) (S.B n) (Δ.off n)) fun _ hb =>
    Δ.off_mul hb).toAddMonoidHom.comp ULift.ringEquiv.toRingHom.toAddMonoidHom

/- The lift of a class. -/
private theorem secB_cl {n : ℕ} (b : S.B n) : Δ.secB n (Δ.cl.{u, w} n b) = Δ.off n * b := rfl

/- The lift is a lift. -/
private theorem cl_secB {n : ℕ} (c : (Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩) :
    Δ.cl.{u, w} n (Δ.secB n c) = c := by
  obtain ⟨b, rfl⟩ := Δ.cl_surjective n c
  rw [secB_cl, map_mul, show Δ.cl.{u, w} n (Δ.off n) = 1 by
    rw [← sub_eq_zero, ← map_one (Δ.cl n), ← map_sub, Δ.cl_eq_zero]; exact Δ.off_sub_one_mem n,
    one_mul]

private theorem cl_flat (n : ℕ) : (Δ.cl.{u, w} n).Flat := by
  let _ := (Δ.cl.{u, w} n).toAlgebra
  let i : (Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩ →ₗ[S.B n] S.B n :=
    { toFun := Δ.secB n
      map_add' := map_add _
      map_smul' := fun b c => by
        obtain ⟨c, rfl⟩ := Δ.cl_surjective n c
        rw [Algebra.smul_def, show algebraMap _ _ b = Δ.cl.{u, w} n b from rfl, ← map_mul, secB_cl,
          secB_cl, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
  exact Module.Flat.of_retract i (Algebra.linearMap (S.B n) _) (LinearMap.ext Δ.cl_secB)

private theorem cl_finitePresentation (n : ℕ) : (Δ.cl.{u, w} n).FinitePresentation := by
  refine RingHom.FinitePresentation.of_surjective _ (Δ.cl_surjective n) ?_
  have h : RingHom.ker (Δ.cl.{u, w} n) = Δ.J n := Ideal.ext fun _ => Δ.cl_eq_zero
  rw [h]
  refine Submodule.fg_span (Set.Finite.subset (Set.finite_range fun q : Fin n × Fin n =>
    Δ.pair q.1 q.2) ?_)
  rintro _ ⟨i, j, -, rfl⟩
  exact ⟨(i, j), rfl⟩

private theorem away_map_zeroTo (n : ℕ) : (Δ.away : RingDiagram.{max u w} Inj).map (zeroTo n) =
    ((Δ.cl.{u, w} n).comp (S.pull Fin.elim0)).comp
      (RingEquiv.ofBijective _ Δ.cl_zero_bijective.{u, w}).symm.toRingHom := by
  refine RingHom.ext fun c => ?_
  obtain ⟨b, rfl⟩ := (RingEquiv.ofBijective _ Δ.cl_zero_bijective.{u, w}).surjective c
  change _ = Δ.cl n (S.pull Fin.elim0 ((RingEquiv.ofBijective _ Δ.cl_zero_bijective.{u, w}).symm _))
  rw [RingEquiv.symm_apply_apply]
  rfl

/- The functions away from the diagonals are flat if all functions are. -/
theorem away_flat {n : ℕ} (h : (S.pull (Fin.elim0 : Fin 0 → Fin n)).Flat) :
    ((Δ.away : RingDiagram.{max u w} Inj).map (zeroTo n)).Flat := by
  rw [away_map_zeroTo]
  exact (RingHom.Flat.of_bijective (RingEquiv.bijective _)).comp (h.comp (Δ.cl_flat n))

/- The functions away from the diagonals are finitely presented if all functions are. -/
theorem away_finitePresentation {n : ℕ}
    (h : (S.pull (Fin.elim0 : Fin 0 → Fin n)).FinitePresentation) :
    ((Δ.away : RingDiagram.{max u w} Inj).map (zeroTo n)).FinitePresentation := by
  rw [away_map_zeroTo]
  exact ((Δ.cl_finitePresentation n).comp h).comp
    (RingHom.FinitePresentation.of_bijective (RingEquiv.bijective _))

end RingSys.Diagonal

namespace ModCpx

variable {S : RingSys.{u}} (Δ : S.Diagonal) (D : ModCpx.{u, max u w} S)

/- The complex at a finite set, over a lift of the ring to a larger universe. -/
def seq (n : ℕ) : ModSeq (ULift.{w} (S.B n)) where
  X i := ModuleCat.of _ ((D.Y i).M n)
  d i :=
    { toFun := D.d i n
      map_add' := map_add _
      map_smul' := fun c x => map_smul (D.d i n) c.down x }
  d_d i x := D.d_d i n x

/- **Perfection away from the diagonals.** If the complex of the modules of `n` elements is
perfect, so is its quotient by the functions supported on the diagonals. -/
theorem perf_awaySeq {n l : ℕ} (h : (D.seq n).Perf l) : ((D.awaySeq Δ).X ⟨n⟩).Perf l := by
  let _ : Algebra (ULift.{w} (S.B n)) ((Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩) :=
    ((Δ.cl.{u, w} n).comp ULift.ringEquiv.toRingHom).toAlgebra
  let s : (Δ.away : RingDiagram.{max u w} Inj).C ⟨n⟩ →ₗ[ULift.{w} (S.B n)] ULift.{w} (S.B n) :=
    { toFun := fun c => ⟨Δ.secB n c⟩
      map_add' := fun a b => congrArg ULift.up (map_add (Δ.secB n) a b)
      map_smul' := fun b c => by
        obtain ⟨c, rfl⟩ := Δ.cl_surjective n c
        refine congrArg ULift.up ?_
        rw [Algebra.smul_def, show algebraMap _ _ b = Δ.cl.{u, w} n b.down from rfl, ← map_mul,
          RingSys.Diagonal.secB_cl]
        exact mul_left_comm _ _ _ }
  let μ : ∀ i, (D.Y i).M n →+ D.Away Δ i n := fun i =>
    (Submodule.mkQ (Δ.J n • ⊤ : Submodule (S.B n) ((D.Y i).M n))).toAddMonoidHom
  refine Perf.of_factor s (fun c => Δ.cl_secB c) h μ
    (fun i => (D.sec Δ i n).toAddMonoidHom) (fun i r x => ?_) (fun i x => D.mk_sec Δ x)
    (fun i x => ?_) (fun i x => rfl) fun i x => (D.d_sec Δ x).symm
  · exact (D.cl_smul Δ r.down (μ i x)).symm
  · have e : Δ.secB n 1 = Δ.off n := by
      rw [← map_one (Δ.cl.{u, w} n), RingSys.Diagonal.secB_cl, mul_one]
    exact congrArg (· • (show (D.Y i).M n from x)) e.symm

end ModCpx

end MathlibExt.AlgebraicGeometry.ProperPerfectPushforward.Internal.AlternatingCochains

end
