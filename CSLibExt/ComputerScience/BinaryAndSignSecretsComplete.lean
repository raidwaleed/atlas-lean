/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.LWEWithSecretDistribution
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.ZMod.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Equivalence of Binary and Sign LWE Secrets for Odd Moduli

This file proves `binaryAndSignSecretsEquivalent` (Micciancio, *Theory of Computing* 2018,
Lemmas 2.12–2.13): for every odd modulus $q \ge 3$, positive dimension $n$, positive sample
count $m$, and residue error distribution $\chi$ on $\mathbb{Z}_q$, the affine maps
$\varphi(A, b) = (2^{-1} A, b - (2^{-1} A) u)$ and $\psi(A, b) = (2 A, b + A u)$
(where $u = (1, \dots, 1)$) establish an exact, error-preserving, advantage-preserving,
uniformly polynomial-time equivalence between binary-secret LWE and sign-secret LWE.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open scoped Matrix

abbrev BinarySignSample (q n m : ℕ) :=
  Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)

def binaryToSign {q n m : ℕ} (p : BinarySignSample q n m) : BinarySignSample q n m :=
  let halfA := (2 : ZMod q)⁻¹ • p.1
  (halfA, p.2 - halfA *ᵥ (fun _ => 1))

def signToBinary {q n m : ℕ} (p : BinarySignSample q n m) : BinarySignSample q n m :=
  ((2 : ZMod q) • p.1, p.2 + p.1 *ᵥ (fun _ => 1))

def binarySignSampleData {q n m : ℕ} (p : BinarySignSample q n m) :
    ℕ × ℕ × ℕ × List (List ℕ) × List ℕ :=
  (q, n, m, List.ofFn (fun i => List.ofFn (fun j => (p.1 i j).val)),
    List.ofFn (fun i => (p.2 i).val))

section AlgebraAndPMF

private lemma two_mul_inv_eq_one {q : ℕ} (hqodd : Odd q) :
    (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 q := hqodd.coprime_two_left
  exact ZMod.mul_inv_of_unit (2 : ZMod q) (ZMod.isUnit_iff_coprime 2 q |>.mpr hcop)

private lemma inv_mul_two_eq_one {q : ℕ} (hqodd : Odd q) :
    (2 : ZMod q)⁻¹ * (2 : ZMod q) = 1 := by
  rw [mul_comm, two_mul_inv_eq_one hqodd]

private lemma binaryToSign_signToBinary {q n m : ℕ} (hqodd : Odd q)
    (p : BinarySignSample q n m) :
    binaryToSign (signToBinary p) = p := by
  rcases p with ⟨A, b⟩
  have hinv := inv_mul_two_eq_one hqodd
  simp only [binaryToSign, signToBinary, smul_smul, hinv, one_smul, add_sub_cancel_right]

private lemma signToBinary_binaryToSign {q n m : ℕ} (hqodd : Odd q)
    (p : BinarySignSample q n m) :
    signToBinary (binaryToSign p) = p := by
  rcases p with ⟨A, b⟩
  have hmul := two_mul_inv_eq_one hqodd
  simp only [binaryToSign, signToBinary, smul_smul, hmul, one_smul, sub_add_cancel]

private lemma binaryToSign_bijective {q n m : ℕ} (hqodd : Odd q) :
    Function.Bijective (binaryToSign (q := q) (n := n) (m := m)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨signToBinary, signToBinary_binaryToSign hqodd, binaryToSign_signToBinary hqodd⟩

private lemma signToBinary_bijective {q n m : ℕ} (hqodd : Odd q) :
    Function.Bijective (signToBinary (q := q) (n := n) (m := m)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨binaryToSign, binaryToSign_signToBinary hqodd, signToBinary_binaryToSign hqodd⟩

private lemma sigma_tau {q n : ℕ} (hqodd : Odd q) (s : Fin n → ZMod q) :
    let u : Fin n → ZMod q := fun _ => 1
    (2 : ZMod q) • ((2 : ZMod q)⁻¹ • (s + u)) - u = s := by
  have hmul := two_mul_inv_eq_one hqodd
  simp only [smul_smul, hmul, one_smul, add_sub_cancel_right]

private lemma tau_sigma {q n : ℕ} (hqodd : Odd q) (s : Fin n → ZMod q) :
    let u : Fin n → ZMod q := fun _ => 1
    (2 : ZMod q)⁻¹ • (((2 : ZMod q) • s - u) + u) = s := by
  have hinv := inv_mul_two_eq_one hqodd
  simp only [sub_add_cancel, smul_smul, hinv, one_smul]

private lemma uniformOfFintype_map_bijective {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {f : α → β} (hf : Function.Bijective f) :
    (uniformOfFintype α).map f = uniformOfFintype β := by
  classical
  ext y
  obtain ⟨x, rfl⟩ := hf.2 y
  rw [PMF.map_apply, tsum_eq_single x]
  · simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_of_bijective hf]
  · intro x' hx'
    simp only [hf.1.ne hx'.symm, ↓reduceIte]

private lemma uniformOfFinset_map_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} (hs : s.Nonempty) {f : α → β} (hinj : Set.InjOn f s) :
    (uniformOfFinset s hs).map f = uniformOfFinset (s.image f) (hs.image f) := by
  classical
  ext y
  rw [PMF.map_apply]
  by_cases hy : y ∈ s.image f
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [tsum_eq_single x]
    · simp only [Cslib.Probability.PMF.uniformOfFinset_apply, hx, ↓reduceIte,
        Finset.mem_image_of_mem f hx, Finset.card_image_of_injOn hinj]
    · intro x' hx'
      by_cases hx's : x' ∈ s
      · have hne : f x' ≠ f x := fun h => hx' (hinj hx's hx h)
        simp [hne.symm]
      · simp [Cslib.Probability.PMF.uniformOfFinset_apply, hx's]
  · simp only [Cslib.Probability.PMF.uniformOfFinset_apply, hy, ↓reduceIte]
    refine (tsum_congr fun x => ?_).trans tsum_zero
    by_cases hxs : x ∈ s
    · have hne : y ≠ f x := fun h => hy (Finset.mem_image.mpr ⟨x, hxs, h.symm⟩)
      simp [hne]
    · simp [hxs]

private lemma integerIID_map_comp {n : ℕ} (χ : PMF ℤ) (g : ℤ → ℤ) :
    (integerIID n χ).map (fun s i => g (s i)) = integerIID n (χ.map g) := by
  induction n with
  | zero =>
    ext s
    rw [PMF.map_apply, tsum_eq_single Fin.elim0]
    · simp only [integerIID, PMF.pure_apply, Subsingleton.elim s Fin.elim0,
        Subsingleton.elim (fun i : Fin 0 => g (Fin.elim0 i)) Fin.elim0, ↓reduceIte]
    · intro t ht
      exact absurd (Subsingleton.elim t Fin.elim0) ht
  | succ n ih =>
    simp only [integerIID, PMF.map_bind, PMF.bind_map, Function.comp_def]
    congr 1
    funext z
    rw [← ih, PMF.map_comp, PMF.map_comp]
    congr 1
    funext s
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

private lemma binarySecrets_map_toSign (n : ℕ) :
    (binarySecrets n).map (fun s i => 2 * s i - 1) = signSecrets n := by
  unfold binarySecrets signSecrets
  rw [integerIID_map_comp (g := fun x => 2 * x - 1)]
  congr 1
  have hinj : Set.InjOn (fun x : ℤ => 2 * x - 1) ({0, 1} : Finset ℤ) := by
    intro a _ b _ h; dsimp only at h; omega
  rw [uniformOfFinset_map_injOn (by simp) hinj]
  have hset : ({0, 1} : Finset ℤ).image (fun x : ℤ => 2 * x - 1) = {-1, 1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, by norm_num⟩
      · exact ⟨1, Or.inr rfl, by norm_num⟩
  ext x
  simp [Cslib.Probability.PMF.uniformOfFinset_apply, hset]

private lemma modularSecrets_binary_map_sigma (q n : ℕ) :
    let u : Fin n → ZMod q := fun _ => 1
    let σ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q) • s - u
    (modularSecrets q (binarySecrets n)).map σ = modularSecrets q (signSecrets n) := by
  intro u σ
  rw [← binarySecrets_map_toSign n]
  simp only [modularSecrets, PMF.map_comp]
  congr 1
  funext s i
  simp [σ, u, reduceSecret]

private lemma modularSecrets_sign_map_tau {q n : ℕ} (hqodd : Odd q) :
    let u : Fin n → ZMod q := fun _ => 1
    let τ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q)⁻¹ • (s + u)
    (modularSecrets q (signSecrets n)).map τ = modularSecrets q (binarySecrets n) := by
  intro u τ
  rw [← modularSecrets_binary_map_sigma q n, PMF.map_comp]
  have hcomp : (τ ∘ fun s => (2 : ZMod q) • s - u) = id := by
    funext s
    exact tau_sigma hqodd s
  rw [hcomp, PMF.map_id]

private lemma coupling_binaryToSign {q n m : ℕ} (hqodd : Odd q)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    let u : Fin n → ZMod q := fun _ => 1
    let σ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q) • s - u
    binaryToSign (A, A *ᵥ s + e) =
      ((2 : ZMod q)⁻¹ • A, ((2 : ZMod q)⁻¹ • A) *ᵥ σ s + e) := by
  intro u σ
  have hmul := two_mul_inv_eq_one hqodd
  simp only [binaryToSign, Prod.mk.injEq, true_and]
  simp only [σ, u, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec,
    smul_smul, hmul, one_smul]
  abel

private lemma coupling_signToBinary {q n m : ℕ} (hqodd : Odd q)
    (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    let u : Fin n → ZMod q := fun _ => 1
    let τ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q)⁻¹ • (s + u)
    signToBinary (A, A *ᵥ s + e) =
      ((2 : ZMod q) • A, ((2 : ZMod q) • A) *ᵥ τ s + e) := by
  intro u τ
  have hinv := inv_mul_two_eq_one hqodd
  simp only [signToBinary, Prod.mk.injEq, true_and]
  simp only [τ, u, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec,
    smul_add, smul_smul, hinv, one_smul]
  abel

private lemma secretJoint_map_binaryToSign {q n m : ℕ} [NeZero q] (hqodd : Odd q)
    (χ : PMF (ZMod q)) :
    let u : Fin n → ZMod q := fun _ => 1
    let σ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q) • s - u
    (secretJoint (m := m) (modularSecrets q (binarySecrets n)) χ).map
        (fun ω => (binaryToSign ω.1, σ ω.2)) =
      secretJoint (m := m) (modularSecrets q (signSecrets n)) χ := by
  intro u σ
  have hA_bij : Function.Bijective
      (fun A : Matrix (Fin m) (Fin n) (ZMod q) => (2 : ZMod q)⁻¹ • A) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun A => (2 : ZMod q) • A, ?_, ?_⟩
    · intro A; simp [smul_smul, two_mul_inv_eq_one hqodd]
    · intro A; simp [smul_smul, inv_mul_two_eq_one hqodd]
  have hA_unif : (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).map
      (fun A => (2 : ZMod q)⁻¹ • A) = uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q)) :=
    uniformOfFintype_map_bijective hA_bij
  unfold secretJoint
  conv_rhs => rw [← hA_unif, ← modularSecrets_binary_map_sigma q n]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext A
  congr 1
  funext s
  rw [PMF.map_comp]
  congr 1
  funext e
  simp only [Function.comp_apply, Prod.mk.injEq]
  exact ⟨coupling_binaryToSign hqodd A s e, rfl⟩

private lemma secretJoint_map_signToBinary {q n m : ℕ} [NeZero q] (hqodd : Odd q)
    (χ : PMF (ZMod q)) :
    let u : Fin n → ZMod q := fun _ => 1
    let τ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q)⁻¹ • (s + u)
    (secretJoint (m := m) (modularSecrets q (signSecrets n)) χ).map
        (fun ω => (signToBinary ω.1, τ ω.2)) =
      secretJoint (m := m) (modularSecrets q (binarySecrets n)) χ := by
  intro u τ
  have hA_bij : Function.Bijective
      (fun A : Matrix (Fin m) (Fin n) (ZMod q) => (2 : ZMod q) • A) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun A => (2 : ZMod q)⁻¹ • A, ?_, ?_⟩
    · intro A; simp [smul_smul, inv_mul_two_eq_one hqodd]
    · intro A; simp [smul_smul, two_mul_inv_eq_one hqodd]
  have hA_unif : (uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q))).map
      (fun A => (2 : ZMod q) • A) = uniformOfFintype (Matrix (Fin m) (Fin n) (ZMod q)) :=
    uniformOfFintype_map_bijective hA_bij
  unfold secretJoint
  conv_rhs => rw [← hA_unif, ← modularSecrets_sign_map_tau hqodd]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext A
  congr 1
  funext s
  rw [PMF.map_comp]
  congr 1
  funext e
  simp only [Function.comp_apply, Prod.mk.injEq]
  exact ⟨coupling_signToBinary hqodd A s e, rfl⟩

private lemma secretLaw_map_binaryToSign {q n m : ℕ} [NeZero q] (hqodd : Odd q)
    (χ : PMF (ZMod q)) :
    (secretLaw (m := m) (modularSecrets q (binarySecrets n)) χ).map binaryToSign =
      secretLaw (m := m) (modularSecrets q (signSecrets n)) χ := by
  rw [secretLaw, secretLaw, ← secretJoint_map_binaryToSign hqodd χ, PMF.map_comp, PMF.map_comp]
  rfl

private lemma secretLaw_map_signToBinary {q n m : ℕ} [NeZero q] (hqodd : Odd q)
    (χ : PMF (ZMod q)) :
    (secretLaw (m := m) (modularSecrets q (signSecrets n)) χ).map signToBinary =
      secretLaw (m := m) (modularSecrets q (binarySecrets n)) χ := by
  rw [secretLaw, secretLaw, ← secretJoint_map_signToBinary hqodd χ, PMF.map_comp, PMF.map_comp]
  rfl

private lemma secretAdvantage_binaryToSign {q n m : ℕ} [NeZero q] (hqodd : Odd q)
    (χ : PMF (ZMod q)) (S : Type) [Fintype S] [Nonempty S]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) :
    secretAdvantage (modularSecrets q (binarySecrets n)) χ
        (fun A b c => D (binaryToSign (A, b)).1 (binaryToSign (A, b)).2 c) =
      secretAdvantage (modularSecrets q (signSecrets n)) χ D := by
  unfold secretAdvantage
  congr 1
  · unfold secretReal
    rw [← secretLaw_map_binaryToSign hqodd χ]
    congr 1
    funext c
    rw [PMF.map_comp]
    rfl
  · unfold Cslib.Crypto.PublicKey.Assumptions.lweRand
    let φ : (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) × S) →
        (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) × S) :=
      fun ω => ((binaryToSign (ω.1, ω.2.1)).1, (binaryToSign (ω.1, ω.2.1)).2, ω.2.2)
    have hφ : Function.Bijective φ := by
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun ω => ((signToBinary (ω.1, ω.2.1)).1, (signToBinary (ω.1, ω.2.1)).2, ω.2.2), ?_, ?_⟩
      · intro ⟨A, b, c⟩
        have h := signToBinary_binaryToSign hqodd (A, b)
        simp only [φ, Prod.mk.eta, h]
      · intro ⟨A, b, c⟩
        have h := binaryToSign_signToBinary hqodd (A, b)
        simp only [φ, Prod.mk.eta, h]
    have hU := uniformOfFintype_map_bijective hφ
    conv_rhs => rw [← hU, PMF.map_comp]
    rfl

private lemma secretAdvantage_signToBinary {q n m : ℕ} [NeZero q] (hqodd : Odd q)
    (χ : PMF (ZMod q)) (S : Type) [Fintype S] [Nonempty S]
    (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool) :
    secretAdvantage (modularSecrets q (signSecrets n)) χ
        (fun A b c => D (signToBinary (A, b)).1 (signToBinary (A, b)).2 c) =
      secretAdvantage (modularSecrets q (binarySecrets n)) χ D := by
  unfold secretAdvantage
  congr 1
  · unfold secretReal
    rw [← secretLaw_map_signToBinary hqodd χ]
    congr 1
    funext c
    rw [PMF.map_comp]
    rfl
  · unfold Cslib.Crypto.PublicKey.Assumptions.lweRand
    let ψ : (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) × S) →
        (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) × S) :=
      fun ω => ((signToBinary (ω.1, ω.2.1)).1, (signToBinary (ω.1, ω.2.1)).2, ω.2.2)
    have hψ : Function.Bijective ψ := by
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun ω => ((binaryToSign (ω.1, ω.2.1)).1, (binaryToSign (ω.1, ω.2.1)).2, ω.2.2), ?_, ?_⟩
      · intro ⟨A, b, c⟩
        have h := binaryToSign_signToBinary hqodd (A, b)
        simp only [ψ, Prod.mk.eta, h]
      · intro ⟨A, b, c⟩
        have h := signToBinary_binaryToSign hqodd (A, b)
        simp only [ψ, Prod.mk.eta, h]
    have hU := uniformOfFintype_map_bijective hψ
    conv_rhs => rw [← hU, PMF.map_comp]
    rfl

end AlgebraAndPMF

section PolyToolkit

open MetaMathlibExt BitstringEncoding ComplexityTheory Function TM2Program
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan

private lemma length_bitEncode_list_bool (l : List Bool) :
    (bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    change (delimit [b] ++ bitEncode t).length = 3 * (t.length + 1)
    simp only [delimit, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private lemma isPolyTime_congr {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (h : ∀ x, f x = g x) : IsPolyTime g :=
  (funext h) ▸ hf

private lemma polyIterateRaw {step : List Bool → List Bool} (hstep : IsPolyTime step)
    (c : ℕ) (hc : ∀ s, (step s).length ≤ s.length + c) :
    IsPolyTime (fun s : List Bool => step^[3 * s.length + 1] s) := by
  have h := IsPolyTime.iterate hstep (3 * c) (fun s => by
    rw [length_bitEncode_list_bool, length_bitEncode_list_bool]
    have := hc s
    omega)
  simpa only [length_bitEncode_list_bool] using h

private lemma polyId : IsPolyTime (id : List Bool → List Bool) := by
  have h : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ih]
  exact h ▸ polyScan _ _ _

private lemma polyConst (w : List Bool) : IsPolyTime (fun _ : List Bool => w) := by
  have h : scan (fun (_ : Unit) (_ : Bool) => ((), [])) (fun _ => w) () = fun _ => w := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, ih]
  exact h ▸ polyScan _ _ _

private lemma polyTail : IsPolyTime (List.tail : List Bool → List Bool) := by
  have h : scan (fun (first : Bool) (b : Bool) => (false, if first then [] else [b]))
      (fun _ => []) true = List.tail := by
    funext x
    cases x with
    | nil => rfl
    | cons b x =>
      simp only [scan, ↓reduceIte, List.nil_append, List.tail_cons]
      induction x with
      | nil => rfl
      | cons c xs ih => simp [scan, ih]
  exact h ▸ polyScan _ _ _

private lemma polyHeadD_false : IsPolyTime (fun x : List Bool => x.headD false) :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

private lemma polyHeadD (d : Bool) : IsPolyTime (fun x : List Bool => x.headD d) := by
  let f : List Bool → List Bool :=
    scan (fun (first : Bool) (b : Bool) => (false, if first then [b] else []))
      (fun first => if first then [d] else []) true
  have hf : ∀ x : List Bool, f x = [x.headD d] := by
    intro x
    cases x with
    | nil => rfl
    | cons b xs =>
      have hrest : ∀ ys : List Bool,
          scan (fun (first : Bool) (c : Bool) => (false, if first then [c] else []))
            (fun first => if first then [d] else []) false ys = [] := by
        intro ys
        induction ys with
        | nil => rfl
        | cons c ys ih => simp [scan, ih]
      simp [f, scan, hrest]
  have hp : IsPolyTime (f ∘ id) := polyScan _ _ _
  have hcomp := (polyScan (fun (first : Bool) (b : Bool) => (false, if first then [b] else []))
      (fun first => if first then [d] else []) true).comp polyHeadD_false
  convert hcomp using 1
  funext x
  simp [Function.comp_apply, show scan _ _ true x = f x from rfl, hf x]

private lemma polyIsEmpty : IsPolyTime (fun x : List Bool => x.isEmpty) := by
  let f : List Bool → List Bool :=
    scan (fun (first : Bool) (_ : Bool) => (false, if first then [false] else []))
      (fun first => if first then [true] else []) true
  have hf : ∀ x : List Bool, f x = [x.isEmpty] := by
    intro x
    cases x with
    | nil => rfl
    | cons b xs =>
      have hrest : ∀ ys : List Bool,
          scan (fun (first : Bool) (_ : Bool) => (false, if first then [false] else []))
            (fun first => if first then [true] else []) false ys = [] := by
        intro ys
        induction ys with
        | nil => rfl
        | cons c ys ih => simp [scan, ih]
      simp [f, scan, hrest]
  have hcomp := (polyScan (fun (first : Bool) (_ : Bool) => (false, if first then [false] else []))
      (fun first => if first then [true] else []) true).comp polyHeadD_false
  convert hcomp using 1
  funext x
  simp [Function.comp_apply, show scan _ _ true x = f x from rfl, hf x]

private lemma polyBoolNot {f : List Bool → Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun x => !(f x)) := by
  have hnot : IsPolyTime (fun b : Bool => !b) := by
    have hp : IsPolyTime (scan (fun (_ : Unit) (b : Bool) => ((), [!b])) (fun _ => []) ()) :=
      polyScan _ _ _
    exact polyEncoded (α := Bool) (β := Bool) hp (fun b => by cases b <;> rfl)
  exact hf.comp hnot

private lemma polyBoolAnd {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) :=
  IsPolyTime.combine Bool.and hf hg

private lemma polyBoolOr {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x || g x) :=
  IsPolyTime.combine Bool.or hf hg

private lemma polyBoolXor {f g : List Bool → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => xor (f x) (g x)) :=
  IsPolyTime.combine Bool.xor hf hg

private def selectStep : Fin 10 → Bool → Fin 10 × List Bool
  | 0, _ => (1, [])
  | 1, true => (2, [])
  | 1, false => (5, [])
  | 2, _ => (3, [])
  | 3, true => (4, [])
  | 3, false => (7, [])
  | 4, b => (3, [b])
  | 5, _ => (6, [])
  | 6, true => (8, [])
  | 6, false => (9, [])
  | 7, _ => (7, [])
  | 8, _ => (6, [])
  | 9, b => (9, [b])

private def selectBranch : List Bool → List Bool :=
  scan selectStep (fun _ => []) 0

private lemma selectBranch_eq (c : Bool) (u v : List Bool) :
    selectBranch (delimit [c] ++ delimit u ++ v) = if c then u else v := by
  have h7 : ∀ xs, scan selectStep (fun _ => []) 7 xs = [] := by
    intro xs; induction xs with | nil => rfl | cons b xs ih => simp [scan, selectStep, ih]
  have h9 : ∀ xs, scan selectStep (fun _ => []) 9 xs = xs := by
    intro xs; induction xs with | nil => rfl | cons b xs ih => simp [scan, selectStep, ih]
  have h3 : ∀ xs ys, scan selectStep (fun _ => []) 3 (delimit xs ++ ys) = xs := by
    intro xs ys; induction xs with
    | nil => simp [delimit, scan, selectStep, h7]
    | cons b xs ih => simp [delimit, scan, selectStep, ih]
  have h6 : ∀ xs ys, scan selectStep (fun _ => []) 6 (delimit xs ++ ys) = ys := by
    intro xs ys; induction xs with
    | nil => simp [delimit, scan, selectStep, h9]
    | cons b xs ih => simp [delimit, scan, selectStep, ih]
  cases c <;> simp [selectBranch, delimit, scan, selectStep, h3, h6]

private lemma polyIf {cond : List Bool → Bool} {t e : List Bool → List Bool}
    (hc : IsPolyTime cond) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if cond x then t x else e x) := by
  have hpack : IsPolyTime (fun x => delimit [cond x] ++ delimit (t x) ++ e x) :=
    polyAppend (polyAppend ((hc.comp isPolyTime_singleton).comp polyDelimit) (ht.comp polyDelimit))
      he
  have hsel : IsPolyTime selectBranch := polyScan _ _ _
  have hcomp := hpack.comp hsel
  convert hcomp using 1
  funext x
  exact (selectBranch_eq (cond x) (t x) (e x)).symm

private lemma polyPack2 {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => delimit (f x) ++ g x) :=
  polyAppend (hf.comp polyDelimit) hg

private lemma polyCons {hb : List Bool → Bool} {hs : List Bool → List Bool}
    (h1 : IsPolyTime hb) (h2 : IsPolyTime hs) :
    IsPolyTime (fun x => hb x :: hs x) := by
  have := polyAppend (h1.comp isPolyTime_singleton) h2
  simpa using this

private def splitStep' (left right : Bool) : Option Bool → Bool → Option Bool × List Bool
  | none, b => (none, if right then [b] else [])
  | some false, b => (if b then some true else none, [])
  | some true, b => (some false, if left then [b] else [])

private def fld (left right : Bool) : List Bool → List Bool :=
  scan (splitStep' left right) (fun _ => []) (some false)

private lemma polyFld (left right : Bool) : IsPolyTime (fld left right) :=
  polyScan _ _ _

private lemma fld_delimit (left right : Bool) (p r : List Bool) :
    fld left right (delimit p ++ r) = (if left then p else []) ++ (if right then r else []) := by
  have tail : scan (splitStep' left right) (fun _ => []) none r = if right then r else [] := by
    induction r with
    | nil => cases right <;> rfl
    | cons b r ih => cases right <;> simp_all [scan, splitStep']
  induction p with
  | nil => simpa [fld, delimit, scan, splitStep'] using tail
  | cons b p ih => cases left <;> simp_all [fld, delimit, scan, splitStep']

private lemma length_fld_pair (s : List Bool) :
    2 * (fld true false s).length + (fld false true s).length ≤ s.length := by
  have hgen : ∀ (q : Option Bool) (s : List Bool),
      2 * (scan (splitStep' true false) (fun _ => []) q s).length +
        (scan (splitStep' false true) (fun _ => []) q s).length ≤
      s.length + (if q = some true then 1 else 0) := by
    intro q s
    induction s generalizing q with
    | nil => cases q <;> simp [scan]
    | cons b s ih =>
      cases q with
      | none =>
        have h := ih none
        simp only [scan, splitStep', List.length_append, List.length_cons,
          List.length_nil, reduceCtorEq, ↓reduceIte] at h ⊢
        omega
      | some f =>
        cases f with
        | false =>
          cases b with
          | false =>
            have h := ih none
            simp only [scan, splitStep', List.length_append, List.length_cons,
              List.length_nil, reduceCtorEq, ↓reduceIte] at h ⊢
            omega
          | true =>
            have h := ih (some true)
            simp only [scan, splitStep', List.length_append, List.length_cons,
              List.length_nil, ↓reduceIte] at h ⊢
            omega
        | true =>
          have h := ih (some false)
          simp only [scan, splitStep', List.length_append, List.length_cons,
            List.length_nil, Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at h ⊢
          omega
  simpa [fld] using hgen (some false) s

-- Reversing a bitstring in polynomial time via `polyIterateRaw`.
private def revStep (s : List Bool) : List Bool :=
  let a := fld true false s
  let b := fld false true s
  if a.isEmpty then delimit a ++ b
  else delimit a.tail ++ (a.headD false :: b)

private lemma polyRevStep : IsPolyTime revStep := by
  have ha := polyFld true false
  have hb := polyFld false true
  exact polyIf (ha.comp polyIsEmpty) (polyPack2 ha hb)
    (polyPack2 (ha.comp polyTail) (polyCons (ha.comp (polyHeadD false)) hb))

private lemma revStep_length (s : List Bool) : (revStep s).length ≤ s.length + 1 := by
  have hfp := length_fld_pair s
  unfold revStep
  dsimp only
  split_ifs with he
  · simp only [List.length_append, length_delimit]; omega
  · cases ha : fld true false s with
    | nil => simp [ha] at he
    | cons c cs =>
      simp only [ha, List.tail_cons, List.headD_cons, List.length_append,
        length_delimit, List.length_cons] at hfp ⊢
      omega

private lemma revStep_iterate (a b : List Bool) (k : ℕ) (hk : a.length ≤ k) :
    revStep^[k] (delimit a ++ b) = delimit [] ++ (a.reverse ++ b) := by
  induction a generalizing b k with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have h1 : revStep (delimit [] ++ b) = delimit [] ++ b := by
        simp [revStep, fld_delimit]
      rw [h1, ih (Nat.zero_le _)]
  | cons c cs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      have h1 : revStep (delimit (c :: cs) ++ b) = delimit cs ++ (c :: b) := by
        simp [revStep, fld_delimit]
      rw [h1, ih (c :: b) k (by simpa using hk)]
      simp

private lemma polyReverse : IsPolyTime (List.reverse : List Bool → List Bool) := by
  have hinit : IsPolyTime (fun x : List Bool => delimit x ++ []) := polyPack2 polyId (polyConst [])
  have hiter := polyIterateRaw polyRevStep 1 revStep_length
  have hcomp := (hinit.comp hiter).comp (polyFld false true)
  convert hcomp using 1
  funext x
  simp only [Function.comp_apply]
  have hk : x.length ≤ 3 * (delimit x ++ []).length + 1 := by simp; omega
  rw [revStep_iterate x [] _ hk, fld_delimit]
  simp

private def stripLeadingFalse : List Bool → List Bool :=
  scan (fun (drop : Bool) (b : Bool) =>
    if drop then (if b then (false, [true]) else (true, [])) else (false, [b]))
    (fun _ => []) true

private def stripTrailingFalse (x : List Bool) : List Bool :=
  (stripLeadingFalse x.reverse).reverse

private lemma polyStripTrailingFalse : IsPolyTime stripTrailingFalse :=
  (polyReverse.comp (polyScan _ _ _)).comp polyReverse

private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsVal bs

private lemma bitsVal_encodePosNum (p : PosNum) :
    bitsVal (Computability.encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [Computability.encodePosNum, bitsVal, Bool.toNat_false, zero_add, ih]
    change 2 * (p : ℕ) = (p : ℕ) + (p : ℕ)
    omega
  | bit1 p ih =>
    simp only [Computability.encodePosNum, bitsVal, Bool.toNat_true, ih]
    change 1 + 2 * (p : ℕ) = (p : ℕ) + (p : ℕ) + 1
    omega

private lemma bitsVal_encodeNat (n : ℕ) :
    bitsVal (Computability.encodeNat n) = n := by
  change bitsVal (Computability.encodeNum (n : Num)) = n
  cases hn : (n : Num) with
  | zero =>
    have : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    subst this; rfl
  | pos p =>
    have : n = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) hn
      simpa using this
    rw [this]
    exact bitsVal_encodePosNum p

private lemma bitsVal_append (x y : List Bool) :
    bitsVal (x ++ y) = bitsVal x + 2 ^ x.length * bitsVal y := by
  induction x with
  | nil => simp [bitsVal]
  | cons b xs ih =>
    simp only [List.cons_append, bitsVal, ih, List.length_cons, pow_succ]
    ring

private lemma bitsVal_lt_two_pow (x : List Bool) :
    bitsVal x < 2 ^ x.length := by
  induction x with
  | nil => simp [bitsVal]
  | cons b xs ih =>
    cases b <;> simp only [bitsVal, Bool.toNat_false, Bool.toNat_true, List.length_cons,
      pow_succ] <;> omega

private lemma stripLeadingFalse_false (xs : List Bool) :
    scan (fun (drop : Bool) (b : Bool) =>
      if drop then (if b then (false, [true]) else (true, [])) else (false, [b]))
      (fun _ => []) false xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [scan, ih]

private lemma stripLeadingFalse_no_leading (x : List Bool) :
    (stripLeadingFalse x).head? ≠ some false := by
  induction x with
  | nil => simp [stripLeadingFalse, scan]
  | cons b xs ih =>
    cases b with
    | false => simpa [stripLeadingFalse, scan] using ih
    | true => simp [stripLeadingFalse, scan, stripLeadingFalse_false]

private lemma bitsVal_stripTrailingFalse (x : List Bool) :
    bitsVal (stripTrailingFalse x) = bitsVal x := by
  suffices h : ∀ y : List Bool, bitsVal (stripLeadingFalse y).reverse = bitsVal y.reverse by
    simpa [stripTrailingFalse] using h x.reverse
  intro y
  induction y with
  | nil => rfl
  | cons b ys ih =>
    cases b with
    | false =>
      simp only [stripLeadingFalse, scan, ↓reduceIte, List.reverse_cons,
        bitsVal_append, bitsVal, Bool.toNat_false, mul_zero, add_zero] at ih ⊢
      exact ih
    | true =>
      simp [stripLeadingFalse, scan, stripLeadingFalse_false]

private lemma nat_cast_num_cast (n : ℕ) : ((n : Num) : ℕ) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.cast_succ, ih]

private lemma encodeNat_bit0 {k : ℕ} (hk : 0 < k) :
    Computability.encodeNat (2 * k) = false :: Computability.encodeNat k := by
  cases h : (k : Num) with
  | zero =>
    have : k = 0 := by
      have := congrArg (fun z : Num => (z : ℕ)) h
      simpa [nat_cast_num_cast] using this
    omega
  | pos p =>
    have hp : (p : ℕ) = k := by
      have := congrArg (fun z : Num => (z : ℕ)) h
      simpa [nat_cast_num_cast] using this.symm
    have h2 : ((2 * k : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
      apply (Num.cast_inj (α := ℕ)).mp
      rw [nat_cast_num_cast]
      simp only [Num.cast_pos, PosNum.cast_bit0, hp]
      omega
    simp only [Computability.encodeNat, h2, h, Computability.encodeNum, Computability.encodePosNum]

private lemma encodeNat_bit1 (k : ℕ) :
    Computability.encodeNat (2 * k + 1) = true :: Computability.encodeNat k := by
  cases h : (k : Num) with
  | zero =>
    have : k = 0 := by
      have := congrArg (fun z : Num => (z : ℕ)) h
      simpa [nat_cast_num_cast] using this
    subst this; rfl
  | pos p =>
    have hp : (p : ℕ) = k := by
      have := congrArg (fun z : Num => (z : ℕ)) h
      simpa [nat_cast_num_cast] using this.symm
    have h2 : ((2 * k + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
      apply (Num.cast_inj (α := ℕ)).mp
      rw [nat_cast_num_cast]
      simp only [Num.cast_pos, PosNum.cast_bit1, hp]
      omega
    simp only [Computability.encodeNat, h2, h, Computability.encodeNum, Computability.encodePosNum]

private lemma encodeNat_eq_of_no_trailing_false :
    ∀ x : List Bool, x.reverse.head? ≠ some false →
      Computability.encodeNat (bitsVal x) = x := by
  intro x
  induction x with
  | nil => intro _; rfl
  | cons b xs ih =>
    intro hhead
    cases xs with
    | nil =>
      cases b with
      | false => simp at hhead
      | true => rfl
    | cons c cs =>
      have hhead' : (c :: cs).reverse.head? ≠ some false := by
        simpa [List.reverse_cons, List.head?_append_of_ne_nil] using hhead
      have ih' := ih hhead'
      have hpos : 0 < bitsVal (c :: cs) := by
        by_contra h0
        have hzero : bitsVal (c :: cs) = 0 := Nat.eq_zero_of_not_pos h0
        rw [hzero] at ih'
        simp [Computability.encodeNat, Computability.encodeNum] at ih'
      cases b with
      | false =>
        change Computability.encodeNat (0 + 2 * bitsVal (c :: cs)) = false :: c :: cs
        rw [zero_add, encodeNat_bit0 hpos, ih']
      | true =>
        change Computability.encodeNat (1 + 2 * bitsVal (c :: cs)) = true :: c :: cs
        rw [add_comm 1, encodeNat_bit1, ih']

private lemma stripTrailingFalse_eq_encodeNat (x : List Bool) :
    stripTrailingFalse x = Computability.encodeNat (bitsVal x) := by
  rw [← bitsVal_stripTrailingFalse x]
  refine (encodeNat_eq_of_no_trailing_false (stripTrailingFalse x) ?_).symm
  simpa [stripTrailingFalse] using stripLeadingFalse_no_leading x.reverse

-- Binary addition via `polyIterateRaw`.
private def addStep (s : List Bool) : List Bool :=
  let a := fld true false s
  let r1 := fld false true s
  let b := fld true false r1
  let r2 := fld false true r1
  let cb := fld true false r2
  let acc := fld false true r2
  let carry := cb.headD false
  if a.isEmpty && b.isEmpty && !carry then
    delimit a ++ (delimit b ++ (delimit [carry] ++ acc))
  else
    let ba := a.headD false
    let bb := b.headD false
    let sumBit := xor (xor ba bb) carry
    let carry' := (ba && bb) || (carry && (ba || bb))
    delimit a.tail ++ (delimit b.tail ++ (delimit [carry'] ++ (sumBit :: acc)))

private lemma polyAddStep : IsPolyTime addStep := by
  have ha := polyFld true false
  have hr1 := polyFld false true
  have hb := hr1.comp (polyFld true false)
  have hr2 := hr1.comp (polyFld false true)
  have hcb := hr2.comp (polyFld true false)
  have hacc := hr2.comp (polyFld false true)
  have hcarry := hcb.comp (polyHeadD false)
  have hdone := polyBoolAnd (polyBoolAnd (ha.comp polyIsEmpty) (hb.comp polyIsEmpty))
    (polyBoolNot hcarry)
  have hba := ha.comp (polyHeadD false)
  have hbb := hb.comp (polyHeadD false)
  have hsum := polyBoolXor (polyBoolXor hba hbb) hcarry
  have hcarry' := polyBoolOr (polyBoolAnd hba hbb) (polyBoolAnd hcarry (polyBoolOr hba hbb))
  exact polyIf hdone
    (polyPack2 ha (polyPack2 hb (polyPack2 (hcarry.comp isPolyTime_singleton) hacc)))
    (polyPack2 (ha.comp polyTail) (polyPack2 (hb.comp polyTail)
      (polyPack2 (hcarry'.comp isPolyTime_singleton) (polyCons hsum hacc))))

private lemma addStep_length (s : List Bool) : (addStep s).length ≤ s.length + 6 := by
  have h1 := length_fld_pair s
  have h2 := length_fld_pair (fld false true s)
  have h3 := length_fld_pair (fld false true (fld false true s))
  unfold addStep
  dsimp only
  split_ifs
  · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_tail]
    omega

private lemma addStep_iterate (a b acc : List Bool) (carry : Bool) (k : ℕ)
    (hk : (if a.isEmpty && b.isEmpty then carry.toNat else max a.length b.length + 1) ≤ k) :
    ∃ res : List Bool,
      addStep^[k] (delimit a ++ (delimit b ++ (delimit [carry] ++ acc))) =
        delimit [] ++ (delimit [] ++ (delimit [false] ++ res)) ∧
      bitsVal res.reverse = bitsVal acc.reverse + 2 ^ acc.length *
        (bitsVal a + bitsVal b + carry.toNat) := by
  induction k generalizing a b acc carry with
  | zero =>
    have ha : a = [] := by cases a <;> simp at hk ⊢
    have hb : b = [] := by cases b <;> simp at hk ⊢
    have hc : carry = false := by
      subst ha; subst hb; cases carry <;> simp at hk ⊢
    subst ha; subst hb; subst hc
    exact ⟨acc, rfl, by simp [bitsVal]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hdone : a.isEmpty && b.isEmpty && !carry
    · have ha : a = [] := by
        cases a <;> simp at hdone ⊢
      have hb : b = [] := by
        cases b <;> simp at hdone ⊢
      have hc : carry = false := by
        cases carry <;> simp at hdone ⊢
      subst ha; subst hb; subst hc
      have h1 : addStep (delimit [] ++ (delimit [] ++ (delimit [false] ++ acc))) =
          delimit [] ++ (delimit [] ++ (delimit [false] ++ acc)) := by
        simp [addStep, fld_delimit]
      rw [h1]
      clear ih hk
      induction k with
      | zero => exact ⟨acc, rfl, by simp [bitsVal]⟩
      | succ k ihk =>
        rw [Function.iterate_succ_apply, h1]
        exact ihk
    · have hstep : addStep (delimit a ++ (delimit b ++ (delimit [carry] ++ acc))) =
          delimit a.tail ++ (delimit b.tail ++
            (delimit [(a.headD false && b.headD false) ||
              (carry && (a.headD false || b.headD false))] ++
              (xor (xor (a.headD false) (b.headD false)) carry :: acc))) := by
        simp [addStep, fld_delimit, hdone]
      rw [hstep]
      have hlen : (if a.tail.isEmpty && b.tail.isEmpty then
            ((a.headD false && b.headD false) ||
              (carry && (a.headD false || b.headD false))).toNat
          else max a.tail.length b.tail.length + 1) ≤ k := by
        cases a with
        | nil =>
          cases b with
          | nil =>
            cases carry with
            | false => simp at hdone
            | true => simp
          | cons bb bs =>
            cases bs <;> cases bb <;> cases carry <;> simp at hk ⊢ <;> omega
        | cons ba as =>
          cases b with
          | nil =>
            cases as <;> cases ba <;> cases carry <;> simp at hk ⊢ <;> omega
          | cons bb bs =>
            cases as <;> cases bs <;> cases ba <;> cases bb <;> cases carry <;>
              simp at hk ⊢ <;> omega
      obtain ⟨res, hres, hval⟩ := ih a.tail b.tail
        (xor (xor (a.headD false) (b.headD false)) carry :: acc)
        ((a.headD false && b.headD false) || (carry && (a.headD false || b.headD false))) hlen
      refine ⟨res, hres, ?_⟩
      rw [hval]
      simp only [List.reverse_cons, bitsVal_append, List.length_reverse, List.length_cons,
        bitsVal, pow_succ]
      cases a with
      | nil =>
        cases b with
        | nil =>
          cases carry <;> simp [bitsVal] at hdone ⊢
        | cons bb bs =>
          cases bb <;> cases carry <;> simp [bitsVal] <;> ring
      | cons ba as =>
        cases b with
        | nil =>
          cases ba <;> cases carry <;> simp [bitsVal] <;> ring
        | cons bb bs =>
          cases ba <;> cases bb <;> cases carry <;> simp [bitsVal] <;> ring

private def addRaw (x : List Bool) : List Bool :=
  let a := fld true false x
  let b := fld false true x
  let init := delimit a ++ (delimit b ++ (delimit [false] ++ []))
  let out := addStep^[3 * init.length + 1] init
  let res := fld false true (fld false true (fld false true out))
  stripTrailingFalse res.reverse

private lemma polyAddRaw : IsPolyTime addRaw := by
  have hinit : IsPolyTime (fun x : List Bool =>
      delimit (fld true false x) ++ (delimit (fld false true x) ++
        (delimit [false] ++ []))) :=
    polyPack2 (polyFld true false)
      (polyPack2 (polyFld false true) (polyPack2 (polyConst [false]) (polyConst [])))
  have hiter := polyIterateRaw polyAddStep 6 addStep_length
  have hextract := ((polyFld false true).comp (polyFld false true)).comp (polyFld false true)
  exact ((hinit.comp hiter).comp hextract).comp (polyReverse.comp polyStripTrailingFalse)

private lemma addRaw_encodeNat (a b : ℕ) :
    addRaw (delimit (Computability.encodeNat a) ++ Computability.encodeNat b) =
      Computability.encodeNat (a + b) := by
  unfold addRaw
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append]
  set ea := Computability.encodeNat a
  set eb := Computability.encodeNat b
  have hk : (if ea.isEmpty && eb.isEmpty then false.toNat else max ea.length eb.length + 1) ≤
      3 * (delimit ea ++ (delimit eb ++ (delimit [false] ++ []))).length + 1 := by
    split_ifs <;>
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
        Bool.toNat_false] <;> omega
  obtain ⟨res, hres, hval⟩ := addStep_iterate ea eb [] false _ hk
  simp only [List.append_nil] at hres
  rw [hres]
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.nil_append]
  rw [stripTrailingFalse_eq_encodeNat, hval]
  simp [ea, eb, bitsVal, bitsVal_encodeNat]

-- Binary subtraction + strict less-than via ONE `polyIterateRaw`.
private def subStep (s : List Bool) : List Bool :=
  let a := fld true false s
  let r1 := fld false true s
  let b := fld true false r1
  let r2 := fld false true r1
  let cb := fld true false r2
  let acc := fld false true r2
  let br := cb.headD false
  if a.isEmpty && b.isEmpty then
    delimit a ++ (delimit b ++ (delimit [br] ++ acc))
  else
    let ba := a.headD false
    let bb := b.headD false
    let diffBit := xor (xor ba bb) br
    let br' := (!ba && (bb || br)) || (bb && br)
    delimit a.tail ++ (delimit b.tail ++ (delimit [br'] ++ (diffBit :: acc)))

private lemma polySubStep : IsPolyTime subStep := by
  have ha := polyFld true false
  have hr1 := polyFld false true
  have hb := hr1.comp (polyFld true false)
  have hr2 := hr1.comp (polyFld false true)
  have hcb := hr2.comp (polyFld true false)
  have hacc := hr2.comp (polyFld false true)
  have hbr := hcb.comp (polyHeadD false)
  have hdone := polyBoolAnd (ha.comp polyIsEmpty) (hb.comp polyIsEmpty)
  have hba := ha.comp (polyHeadD false)
  have hbb := hb.comp (polyHeadD false)
  have hdiff := polyBoolXor (polyBoolXor hba hbb) hbr
  have hbr' := polyBoolOr (polyBoolAnd (polyBoolNot hba) (polyBoolOr hbb hbr))
    (polyBoolAnd hbb hbr)
  exact polyIf hdone
    (polyPack2 ha (polyPack2 hb (polyPack2 (hbr.comp isPolyTime_singleton) hacc)))
    (polyPack2 (ha.comp polyTail) (polyPack2 (hb.comp polyTail)
      (polyPack2 (hbr'.comp isPolyTime_singleton) (polyCons hdiff hacc))))

private lemma subStep_length (s : List Bool) : (subStep s).length ≤ s.length + 6 := by
  have h1 := length_fld_pair s
  have h2 := length_fld_pair (fld false true s)
  have h3 := length_fld_pair (fld false true (fld false true s))
  unfold subStep
  dsimp only
  split_ifs
  · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
      List.length_tail]
    omega

private lemma subStep_iterate (a b acc : List Bool) (br : Bool) (k : ℕ)
    (hk : max a.length b.length ≤ k) :
    ∃ (brEnd : Bool) (res : List Bool),
      subStep^[k] (delimit a ++ (delimit b ++ (delimit [br] ++ acc))) =
        delimit [] ++ (delimit [] ++ (delimit [brEnd] ++ res)) ∧
      bitsVal acc.reverse + 2 ^ acc.length * (bitsVal a + 2 ^ (res.length - acc.length) *
        brEnd.toNat) =
        bitsVal res.reverse + 2 ^ acc.length * (bitsVal b + br.toNat) ∧
      acc.length ≤ res.length := by
  induction k generalizing a b acc br with
  | zero =>
    have ha : a = [] := by cases a <;> simp at hk ⊢
    have hb : b = [] := by cases b <;> simp at hk ⊢
    subst ha; subst hb
    exact ⟨br, acc, rfl, by simp [bitsVal], le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hdone : a.isEmpty && b.isEmpty
    · have ha : a = [] := by cases a <;> simp at hdone ⊢
      have hb : b = [] := by cases b <;> simp at hdone ⊢
      subst ha; subst hb
      have h1 : subStep (delimit [] ++ (delimit [] ++ (delimit [br] ++ acc))) =
          delimit [] ++ (delimit [] ++ (delimit [br] ++ acc)) := by
        simp [subStep, fld_delimit]
      rw [h1]
      clear ih hk
      induction k with
      | zero => exact ⟨br, acc, rfl, by simp [bitsVal], le_rfl⟩
      | succ k ihk =>
        rw [Function.iterate_succ_apply, h1]
        exact ihk
    · have hstep : subStep (delimit a ++ (delimit b ++ (delimit [br] ++ acc))) =
          delimit a.tail ++ (delimit b.tail ++
            (delimit [(!(a.headD false) && (b.headD false || br)) ||
              (b.headD false && br)] ++
              (xor (xor (a.headD false) (b.headD false)) br :: acc))) := by
        simp [subStep, fld_delimit, hdone]
      rw [hstep]
      have hlen : max a.tail.length b.tail.length ≤ k := by
        cases a <;> cases b <;> simp at hdone hk ⊢ <;> omega
      set diffBit := xor (xor (a.headD false) (b.headD false)) br
      set br' := (!(a.headD false) && (b.headD false || br)) || (b.headD false && br)
      obtain ⟨brEnd, res, hres, hval, hle⟩ := ih a.tail b.tail (diffBit :: acc) br' hlen
      refine ⟨brEnd, res, hres, ?_, by simp at hle; omega⟩
      have hsub : res.length - acc.length = (res.length - (acc.length + 1)) + 1 := by
        simp only [List.length_cons] at hle; omega
      simp only [List.reverse_cons, bitsVal_append, List.length_reverse, List.length_cons,
        bitsVal, pow_succ] at hval
      rw [hsub, pow_succ]
      have hbit : (a.headD false).toNat + 2 * br'.toNat =
          (b.headD false).toNat + br.toNat + diffBit.toNat := by
        simp only [diffBit, br']
        cases a.headD false <;> cases b.headD false <;> cases br <;> decide
      have ha_eq : bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
        cases a <;> simp [bitsVal]
      have hb_eq : bitsVal b = (b.headD false).toNat + 2 * bitsVal b.tail := by
        cases b <;> simp [bitsVal]
      rw [ha_eq, hb_eq]
      have hpow : 2 ^ acc.length * 2 * (bitsVal a.tail + 2 ^ (res.length - (acc.length + 1)) *
          brEnd.toNat) = 2 ^ acc.length * (2 * bitsVal a.tail) +
          2 ^ acc.length * (2 ^ (res.length - (acc.length + 1)) * 2 * brEnd.toNat) := by ring
      have hmul : 2 ^ acc.length * ((a.headD false).toNat + 2 * br'.toNat) =
          2 ^ acc.length * ((b.headD false).toNat + br.toNat + diffBit.toNat) := by
        rw [hbit]
      linarith

private def subRun (x : List Bool) : List Bool :=
  let a := fld true false x
  let b := fld false true x
  let init := delimit a ++ (delimit b ++ (delimit [false] ++ []))
  subStep^[3 * init.length + 1] init

private lemma polySubRun : IsPolyTime subRun := by
  have hinit : IsPolyTime (fun x : List Bool =>
      delimit (fld true false x) ++ (delimit (fld false true x) ++
        (delimit [false] ++ []))) :=
    polyPack2 (polyFld true false)
      (polyPack2 (polyFld false true) (polyPack2 (polyConst [false]) (polyConst [])))
  exact hinit.comp (polyIterateRaw polySubStep 6 subStep_length)

private def ltRaw (x : List Bool) : Bool :=
  (fld true false (fld false true (fld false true (subRun x)))).headD false

private def subRaw (x : List Bool) : List Bool :=
  stripTrailingFalse (fld false true (fld false true (fld false true (subRun x)))).reverse

private lemma polyLtRaw : IsPolyTime ltRaw :=
  (((polySubRun.comp (polyFld false true)).comp (polyFld false true)).comp
    (polyFld true false)).comp (polyHeadD false)

private lemma polySubRaw : IsPolyTime subRaw :=
  ((((polySubRun.comp (polyFld false true)).comp (polyFld false true)).comp
    (polyFld false true)).comp polyReverse).comp polyStripTrailingFalse

private lemma ltRaw_encodeNat (a b : ℕ) :
    ltRaw (delimit (Computability.encodeNat a) ++ Computability.encodeNat b) = decide (a < b) := by
  unfold ltRaw subRun
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append]
  set ea := Computability.encodeNat a
  set eb := Computability.encodeNat b
  have hk : max ea.length eb.length ≤
      3 * (delimit ea ++ (delimit eb ++ (delimit [false] ++ []))).length + 1 := by
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  obtain ⟨brEnd, res, hres, hval, _⟩ := subStep_iterate ea eb [] false _ hk
  simp only [List.append_nil] at hres
  rw [hres]
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    List.headD_cons]
  simp only [bitsVal, List.reverse_nil, List.length_nil, pow_zero, one_mul, zero_add,
    Nat.sub_zero, Bool.toNat_false, add_zero, ea, eb, bitsVal_encodeNat] at hval
  have hlt : bitsVal res.reverse < 2 ^ res.length := by
    simpa [List.length_reverse] using bitsVal_lt_two_pow res.reverse
  cases brEnd with
  | false =>
    simp only [Bool.toNat_false, mul_zero, add_zero] at hval
    have : ¬ a < b := by omega
    simp [this]
  | true =>
    simp only [Bool.toNat_true, mul_one] at hval
    have : a < b := by omega
    simp [this]

private lemma subRaw_encodeNat {a b : ℕ} (hba : b ≤ a) :
    subRaw (delimit (Computability.encodeNat a) ++ Computability.encodeNat b) =
      Computability.encodeNat (a - b) := by
  unfold subRaw subRun
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append]
  set ea := Computability.encodeNat a
  set eb := Computability.encodeNat b
  have hk : max ea.length eb.length ≤
      3 * (delimit ea ++ (delimit eb ++ (delimit [false] ++ []))).length + 1 := by
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  obtain ⟨brEnd, res, hres, hval, _⟩ := subStep_iterate ea eb [] false _ hk
  simp only [List.append_nil] at hres
  rw [hres]
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.nil_append]
  simp only [bitsVal, List.reverse_nil, List.length_nil, pow_zero, one_mul, zero_add,
    Nat.sub_zero, Bool.toNat_false, add_zero, ea, eb, bitsVal_encodeNat] at hval
  have hlt : bitsVal res.reverse < 2 ^ res.length := by
    simpa [List.length_reverse] using bitsVal_lt_two_pow res.reverse
  have hbr : brEnd = false := by
    cases brEnd with
    | false => rfl
    | true =>
      simp only [Bool.toNat_true, mul_one] at hval
      omega
  rw [hbr] at hval
  simp only [Bool.toNat_false, mul_zero, add_zero] at hval
  rw [stripTrailingFalse_eq_encodeNat]
  congr 1
  omega

-- Modular arithmetic on `List Bool` encodings (`delimit q ++ a`, `delimit q ++ delimit acc ++ a`).
private def mul2Raw (x : List Bool) : List Bool :=
  if x.isEmpty then [] else false :: x

private lemma polyMul2Raw : IsPolyTime mul2Raw :=
  polyIf polyIsEmpty (polyConst []) (polyCons (polyConst [false] |>.comp (polyHeadD false)) polyId)

private lemma mul2Raw_encodeNat (a : ℕ) :
    mul2Raw (Computability.encodeNat a) = Computability.encodeNat (2 * a) := by
  by_cases ha : a = 0
  · subst ha; rfl
  · have hne : (Computability.encodeNat a).isEmpty = false := by
      cases h : Computability.encodeNat a with
      | nil =>
        have := bitsVal_encodeNat a
        rw [h] at this
        simp [bitsVal] at this
        omega
      | cons _ _ => rfl
    simp only [mul2Raw, hne, Bool.false_eq_true, ↓reduceIte]
    have hno : (false :: Computability.encodeNat a).reverse.head? ≠ some false := by
      cases h : Computability.encodeNat a with
      | nil => simp [h] at hne
      | cons c cs =>
        have h1 : (Computability.encodeNat a).reverse.head? ≠ some false := by
          have := stripLeadingFalse_no_leading (Computability.encodeNat a).reverse
          have hst := stripTrailingFalse_eq_encodeNat (Computability.encodeNat a)
          rw [bitsVal_encodeNat] at hst
          have hrev := congrArg List.reverse hst
          simp only [stripTrailingFalse, List.reverse_reverse] at hrev
          rwa [← hrev]
        simpa [h, List.reverse_cons, List.head?_append_of_ne_nil] using h1
    have hval : bitsVal (false :: Computability.encodeNat a) = 2 * a := by
      simp [bitsVal, bitsVal_encodeNat]
    rw [← hval]
    exact (encodeNat_eq_of_no_trailing_false _ hno).symm

private lemma tail_encodeNat (a : ℕ) :
    (Computability.encodeNat a).tail = Computability.encodeNat (a / 2) := by
  have hval : bitsVal (Computability.encodeNat a).tail = a / 2 := by
    have h := bitsVal_encodeNat a
    cases h1 : Computability.encodeNat a with
    | nil =>
      rw [h1] at h
      have ha0 : a = 0 := by simpa [bitsVal] using h.symm
      subst ha0; rfl
    | cons b bs =>
      rw [h1] at h; simp only [bitsVal] at h
      cases b <;> simp at h ⊢ <;> omega
  rw [← hval]
  refine (encodeNat_eq_of_no_trailing_false _ ?_).symm
  cases h1 : Computability.encodeNat a with
  | nil => simp
  | cons b bs =>
    cases bs with
    | nil => simp
    | cons c cs =>
      have hno : (Computability.encodeNat a).reverse.head? ≠ some false := by
        have := stripLeadingFalse_no_leading (Computability.encodeNat a).reverse
        have hst := stripTrailingFalse_eq_encodeNat (Computability.encodeNat a)
        rw [bitsVal_encodeNat] at hst
        have hrev := congrArg List.reverse hst
        simp only [stripTrailingFalse, List.reverse_reverse] at hrev
        rwa [← hrev]
      rw [h1] at hno
      simpa [List.reverse_cons, List.head?_append_of_ne_nil] using hno

private lemma headD_encodeNat (a : ℕ) :
    (Computability.encodeNat a).headD false = decide (a % 2 = 1) := by
  have h := bitsVal_encodeNat a
  cases h1 : Computability.encodeNat a with
  | nil =>
    rw [h1] at h
    have ha0 : a = 0 := by simpa [bitsVal] using h.symm
    subst ha0; rfl
  | cons b bs =>
    rw [h1] at h; simp only [bitsVal] at h
    cases b <;> simp at h ⊢ <;> omega

-- Clamped modular operations on `ℕ`:
private def halfModQ (q a : ℕ) : ℕ :=
  if a < q then (if a % 2 = 1 then (a + q) / 2 else a / 2) else 0

private def doubleModQ (q a : ℕ) : ℕ :=
  if a < q then (if 2 * a < q then 2 * a else 2 * a - q) else 0

private def addModQ (q acc a : ℕ) : ℕ :=
  if acc < q ∧ a < q then (if acc + a < q then acc + a else acc + a - q) else 0

private def subModQ (q acc a : ℕ) : ℕ :=
  if acc < q ∧ a < q then (if acc < a then acc + q - a else acc - a) else 0

private def halfModQRaw (x : List Bool) : List Bool :=
  let q := fld true false x
  let a := fld false true x
  if ltRaw (delimit a ++ q) then
    if a.headD false then (addRaw (delimit a ++ q)).tail else a.tail
  else []

private def doubleModQRaw (x : List Bool) : List Bool :=
  let q := fld true false x
  let a := fld false true x
  let d := mul2Raw a
  if ltRaw (delimit a ++ q) then
    if ltRaw (delimit d ++ q) then d else subRaw (delimit d ++ q)
  else []

private def addModQRaw (x : List Bool) : List Bool :=
  let q := fld true false x
  let r1 := fld false true x
  let acc := fld true false r1
  let a := fld false true r1
  let s := addRaw (delimit acc ++ a)
  if ltRaw (delimit acc ++ q) && ltRaw (delimit a ++ q) then
    if ltRaw (delimit s ++ q) then s else subRaw (delimit s ++ q)
  else []

private def subModQRaw (x : List Bool) : List Bool :=
  let q := fld true false x
  let r1 := fld false true x
  let acc := fld true false r1
  let a := fld false true r1
  if ltRaw (delimit acc ++ q) && ltRaw (delimit a ++ q) then
    if ltRaw (delimit acc ++ a) then subRaw (delimit (addRaw (delimit acc ++ q)) ++ a)
    else subRaw (delimit acc ++ a)
  else []

private lemma polyHalfModQRaw : IsPolyTime halfModQRaw := by
  have hq := polyFld true false
  have ha := polyFld false true
  have haq := polyPack2 ha hq
  unfold halfModQRaw
  exact polyIf (haq.comp polyLtRaw)
    (polyIf (ha.comp (polyHeadD false)) ((haq.comp polyAddRaw).comp polyTail) (ha.comp polyTail))
    (polyConst [])

private lemma polyDoubleModQRaw : IsPolyTime doubleModQRaw := by
  have hq := polyFld true false
  have ha := polyFld false true
  have hd := ha.comp polyMul2Raw
  have haq := polyPack2 ha hq
  have hdq := polyPack2 hd hq
  have h := polyIf (haq.comp polyLtRaw)
    (polyIf (hdq.comp polyLtRaw) hd (hdq.comp polySubRaw))
    (polyConst [])
  exact (show _ = doubleModQRaw by funext x; rfl) ▸ h

private lemma polyAddModQRaw : IsPolyTime addModQRaw := by
  have hq := polyFld true false
  have hr1 := polyFld false true
  have hacc := hr1.comp (polyFld true false)
  have ha := hr1.comp (polyFld false true)
  have hs := (polyPack2 hacc ha).comp polyAddRaw
  have hsq := polyPack2 hs hq
  have h := polyIf
    (polyBoolAnd ((polyPack2 hacc hq).comp polyLtRaw) ((polyPack2 ha hq).comp polyLtRaw))
    (polyIf (hsq.comp polyLtRaw) hs (hsq.comp polySubRaw))
    (polyConst [])
  exact isPolyTime_congr h (fun x => by dsimp only [addModQRaw, Function.comp_apply])

private lemma polySubModQRaw : IsPolyTime subModQRaw := by
  have hq := polyFld true false
  have hr1 := polyFld false true
  have hacc := hr1.comp (polyFld true false)
  have ha := hr1.comp (polyFld false true)
  have hacca := polyPack2 hacc ha
  have haccq := polyPack2 hacc hq
  have h := polyIf (polyBoolAnd (haccq.comp polyLtRaw) ((polyPack2 ha hq).comp polyLtRaw))
    (polyIf (hacca.comp polyLtRaw)
      ((polyPack2 (haccq.comp polyAddRaw) ha).comp polySubRaw)
      (hacca.comp polySubRaw))
    (polyConst [])
  exact isPolyTime_congr h (fun x => by dsimp only [subModQRaw, Function.comp_apply])

private lemma halfModQRaw_encodeNat (q a : ℕ) :
    halfModQRaw (delimit (Computability.encodeNat q) ++ Computability.encodeNat a) =
      Computability.encodeNat (halfModQ q a) := by
  unfold halfModQRaw halfModQ
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    ltRaw_encodeNat, headD_encodeNat, addRaw_encodeNat, tail_encodeNat]
  by_cases haq : a < q
  · by_cases hodd : a % 2 = 1 <;> simp [haq, hodd]
  · simp [haq, Computability.encodeNat, Computability.encodeNum]

private lemma doubleModQRaw_encodeNat (q a : ℕ) :
    doubleModQRaw (delimit (Computability.encodeNat q) ++ Computability.encodeNat a) =
      Computability.encodeNat (doubleModQ q a) := by
  unfold doubleModQRaw doubleModQ
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    ltRaw_encodeNat, mul2Raw_encodeNat]
  by_cases haq : a < q
  · by_cases h2 : 2 * a < q
    · simp [haq, h2]
    · simp only [haq, decide_true, ↓reduceIte, h2, decide_false, Bool.false_eq_true]
      exact subRaw_encodeNat (Nat.le_of_not_lt h2)
  · simp [haq, Computability.encodeNat, Computability.encodeNum]

private lemma addModQRaw_encodeNat (q acc a : ℕ) :
    addModQRaw (delimit (Computability.encodeNat q) ++
        (delimit (Computability.encodeNat acc) ++ Computability.encodeNat a)) =
      Computability.encodeNat (addModQ q acc a) := by
  unfold addModQRaw addModQ
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    ltRaw_encodeNat, addRaw_encodeNat]
  by_cases h : acc < q ∧ a < q
  · by_cases hs : acc + a < q
    · simp [h.1, h.2, hs]
    · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, hs, decide_false,
        Bool.false_eq_true]
      exact subRaw_encodeNat (Nat.le_of_not_lt hs)
  · have hcond : (decide (acc < q) && decide (a < q)) = false := by
      cases h1 : decide (acc < q) <;> cases h2 : decide (a < q)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ h
    simp [h, hcond, Computability.encodeNat, Computability.encodeNum]

private lemma subModQRaw_encodeNat (q acc a : ℕ) :
    subModQRaw (delimit (Computability.encodeNat q) ++
        (delimit (Computability.encodeNat acc) ++ Computability.encodeNat a)) =
      Computability.encodeNat (subModQ q acc a) := by
  unfold subModQRaw subModQ
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    ltRaw_encodeNat, addRaw_encodeNat]
  by_cases h : acc < q ∧ a < q
  · by_cases hlt : acc < a
    · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, hlt]
      exact subRaw_encodeNat (by omega)
    · simp only [h.1, h.2, decide_true, Bool.and_self, ↓reduceIte, hlt, decide_false,
        Bool.false_eq_true]
      exact subRaw_encodeNat (Nat.le_of_not_lt hlt)
  · have hcond : (decide (acc < q) && decide (a < q)) = false := by
      cases h1 : decide (acc < q) <;> cases h2 : decide (a < q)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ h
    simp [h, hcond, Computability.encodeNat, Computability.encodeNum]

-- Quadratic token-replication primitive via `Host.isPolyTime_reduction`.
private def replicateCopiesRaw (x : List Bool) : List Bool :=
  match undelimit x with
  | some (a, b) => (a.map (fun _ => b)).flatten
  | none => []

private def repProg : Fin 7 → _root_.Turing.TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 7) Bool
  | 0 => .peek 0 (fun _ o => o.isNone) <| .branch id (.goto 5)
      (.pop 0 (fun _ o => o.getD false) <| .branch id (.goto 1) (.goto 2))
  | 1 => .peek 0 (fun _ o => o.isNone) <| .branch id (.goto 5)
      (.pop 0 (fun _ _ => false) <| .push 1 (fun _ => false) <| .goto 0)
  | 2 => .peek 1 (fun _ o => o.isNone) <| .branch id (.goto 4)
      (.pop 1 (fun _ _ => false) <| .goto 3)
  | 3 => .peek 0 (fun _ o => o.isNone) <| .branch id (.goto 6)
      (.pop 0 (fun _ o => o.getD false) <| .push 2 id <| .push 3 id <| .goto 3)
  | 4 => moveB 3 2 some id 4 5
  | 5 => .halt
  | 6 => moveB 2 0 some id 6 2

private lemma polyReplicateCopiesRaw : IsPolyTime replicateCopiesRaw := by
  let comp : Host.Comp := {
    K := Fin 4, Γ := fun _ => Bool, L := Fin 7, prog := repProg,
    ks := [0, 1, 2, 3], ks_nodup := by decide, mem_ks := by decide }
  let st (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
    | 0 => s0
    | 1 => s1
    | 2 => s2
    | 3 => s3
  have up0 (s0 s1 s2 s3 l : List Bool) : update (st s0 s1 s2 s3) 0 l = st l s1 s2 s3 := by
    funext k; fin_cases k <;> rfl
  have up1 (s0 s1 s2 s3 l : List Bool) : update (st s0 s1 s2 s3) 1 l = st s0 l s2 s3 := by
    funext k; fin_cases k <;> rfl
  have up2 (s0 s1 s2 s3 l : List Bool) : update (st s0 s1 s2 s3) 2 l = st s0 s1 l s3 := by
    funext k; fin_cases k <;> rfl
  have up3 (s0 s1 s2 s3 l : List Bool) : update (st s0 s1 s2 s3) 3 l = st s0 s1 s2 l := by
    funext k; fin_cases k <;> rfl
  have hcopyB (b c r o : List Bool) (v : Bool) :
      Run repProg (b.length + 1) ⟨some 3, v, st b c r o⟩
        ⟨some 6, true, st [] c (b.reverse ++ r) (b.reverse ++ o)⟩ := by
    induction b generalizing r o v with
    | nil =>
      apply Run.single
      simp [repProg, _root_.Turing.TM2.stepAux, st]
    | cons x xs ih =>
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      refine Run.head ?_ (ih (x :: r) (x :: o) x)
      simp [repProg, _root_.Turing.TM2.step, _root_.Turing.TM2.stepAux, up0, up2, up3, st]
  have houter (c b o : List Bool) (v : Bool) :
      ∃ v', Run repProg (c.length * (2 * b.length + 3) + 1) ⟨some 2, v, st b c [] o⟩
        ⟨some 4, v', st b [] [] ((c.map (fun _ => b.reverse)).flatten ++ o)⟩ := by
    induction c generalizing o v with
    | nil =>
      refine ⟨true, ?_⟩
      simpa only [List.length_nil, zero_mul, zero_add, List.map_nil, List.flatten_nil,
        List.nil_append] using Run.single (by
          simp [repProg, _root_.Turing.TM2.stepAux, st] :
            _root_.Turing.TM2.stepAux (repProg 2) v (st b [] [] o) = ⟨some 4, true, st b [] [] o⟩)
    | cons bit cs ih =>
      have h1 : _root_.Turing.TM2.step repProg ⟨some 2, v, st b (bit :: cs) [] o⟩ =
          some ⟨some 3, false, st b cs [] o⟩ := by
        simp [repProg, _root_.Turing.TM2.step, _root_.Turing.TM2.stepAux, up1, st]
      have h2 := hcopyB b cs [] o false
      simp only [List.append_nil] at h2
      obtain ⟨v3, S3, h3, h3_0, h3_2, h3_other⟩ := moveB_run (M := repProg)
        (self := (6 : Fin 7)) (next := 2) (a := (2 : Fin 4)) (b := 0)
        (d := some) (g := id) rfl (by decide) b.reverse b.reverse [] true
        (st [] cs b.reverse (b.reverse ++ o)) (by simp [st]) rfl rfl
      have hS3 : S3 = st b cs [] (b.reverse ++ o) := by
        funext k
        fin_cases k
        · simpa [st] using h3_2
        · simpa [st] using h3_other 1 (by decide) (by decide)
        · simpa [st] using h3_0
        · simpa [st] using h3_other 3 (by decide) (by decide)
      rw [hS3] at h3
      obtain ⟨v4, h4⟩ := ih (b.reverse ++ o) v3
      refine ⟨v4, ?_⟩
      have hstep := (Run.head h1 (h2.trans h3)).trans h4
      have hlen : (b.length + 1 + (b.reverse.length + 1) + 1) +
          (cs.length * (2 * b.length + 3) + 1) =
          (bit :: cs).length * (2 * b.length + 3) + 1 := by
        simp only [List.length_reverse, List.length_cons]
        ring
      have hflat : (cs.map (fun _ => b.reverse)).flatten ++ (b.reverse ++ o) =
          ((bit :: cs).map (fun _ => b.reverse)).flatten ++ o := by
        simp only [List.map_const', List.map_cons, List.flatten_cons, ← List.append_assoc]
        congr 1
        clear h1 h2 h3 h3_0 h3_2 h3_other hS3 h4 hstep hlen ih
        induction cs with
        | nil => simp
        | cons _ _ ihc => simp [List.replicate_succ, ihc, List.append_assoc]
      rw [hlen, hflat] at hstep
      exact hstep
  have hparse_ok (a b c : List Bool) (v : Bool) :
      Run repProg (2 * a.length + 1) ⟨some 0, v, st (delimit a ++ b) c [] []⟩
        ⟨some 2, false, st b (List.replicate a.length false ++ c) [] []⟩ := by
    induction a generalizing c v with
    | nil =>
      apply Run.single
      simp [delimit, repProg, _root_.Turing.TM2.stepAux, up0, st]
    | cons bit xs ih =>
      have h1 : _root_.Turing.TM2.step repProg
          ⟨some 0, v, st (true :: bit :: (delimit xs ++ b)) c [] []⟩ =
          some ⟨some 1, true, st (bit :: (delimit xs ++ b)) c [] []⟩ := by
        simp [repProg, _root_.Turing.TM2.step, _root_.Turing.TM2.stepAux, up0, st]
      have h2 : _root_.Turing.TM2.step repProg
          ⟨some 1, true, st (bit :: (delimit xs ++ b)) c [] []⟩ =
          some ⟨some 0, false, st (delimit xs ++ b) (false :: c) [] []⟩ := by
        simp [repProg, _root_.Turing.TM2.step, _root_.Turing.TM2.stepAux, up0, up1, st]
      have h3 := ih (false :: c) false
      have hstep := Run.head h1 (Run.head h2 h3)
      have hlen : 2 * xs.length + 1 + 1 + 1 = 2 * (bit :: xs).length + 1 := by
        simp; omega
      have hrep : List.replicate xs.length false ++ false :: c =
          List.replicate (bit :: xs).length false ++ c := by
        rw [List.length_cons, List.replicate_succ', List.append_assoc]
        rfl
      rw [hlen, hrep] at hstep
      exact hstep
  have hparse_none (x c : List Bool) (hx : undelimit x = none) (v : Bool) :
      ∃ k v' S, k ≤ x.length + 1 ∧
        Run repProg k ⟨some 0, v, st x c [] []⟩ ⟨some 5, v', S⟩ ∧ S 2 = [] := by
    induction x using List.twoStepInduction generalizing c v with
    | nil =>
      refine ⟨1, true, st [] c [] [], by simp, Run.single ?_, rfl⟩
      simp [repProg, _root_.Turing.TM2.stepAux, st]
    | singleton b =>
      cases b with
      | false => simp [undelimit] at hx
      | true =>
        have h1 : _root_.Turing.TM2.step repProg ⟨some 0, v, st [true] c [] []⟩ =
            some ⟨some 1, true, st [] c [] []⟩ := by
          simp [repProg, _root_.Turing.TM2.step, _root_.Turing.TM2.stepAux, up0, st]
        have h2 : _root_.Turing.TM2.stepAux (repProg 1) true (st [] c [] []) =
            ⟨some 5, true, st [] c [] []⟩ := by
          simp [repProg, _root_.Turing.TM2.stepAux, st]
        exact ⟨2, true, st [] c [] [], by simp, Run.head h1 (Run.single h2), rfl⟩
    | cons_cons b1 b2 rest ih =>
      cases b1 with
      | false => simp [undelimit] at hx
      | true =>
        have hrest : undelimit rest = none := by
          simp only [undelimit, Option.map_eq_none_iff] at hx
          exact hx
        have h1 : _root_.Turing.TM2.step repProg ⟨some 0, v, st (true :: b2 :: rest) c [] []⟩ =
            some ⟨some 1, true, st (b2 :: rest) c [] []⟩ := by
          simp [repProg, _root_.Turing.TM2.step, _root_.Turing.TM2.stepAux, up0, st]
        have h2 : _root_.Turing.TM2.step repProg ⟨some 1, true, st (b2 :: rest) c [] []⟩ =
            some ⟨some 0, false, st rest (false :: c) [] []⟩ := by
          simp [repProg, _root_.Turing.TM2.step, _root_.Turing.TM2.stepAux, up0, up1, st]
        obtain ⟨k, v', S, hk, hrun, hS2⟩ := ih (false :: c) hrest false
        exact ⟨k + 2, v', S, by simp; omega,
          by simpa [Nat.add_comm 2 k] using Run.head h1 (Run.head h2 hrun), hS2⟩
  apply Host.isPolyTime_reduction (c := comp) (cX := 0) (cO := 2)
    (gX := id) (start := 0) (done := 5) (Equiv.refl Bool) _
    (Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 4) rfl
  intro x
  have hi : update (fun _ : Fin 4 => ([] : List Bool)) 0 x = st x [] [] [] := by
    funext k; fin_cases k <;> rfl
  cases hux : undelimit x with
  | none =>
    obtain ⟨k, v', S, hk, hrun, hS2⟩ := hparse_none x [] hux false
    refine ⟨v', S, ?_, ?_⟩
    · change RunLe repProg _ ⟨_, _, update _ 0 (x.map id)⟩ _
      rw [List.map_id, hi]
      apply hrun.le
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
    · simpa [replicateCopiesRaw, hux, comp] using hS2
  | some ab =>
    rcases ab with ⟨a, b⟩
    have hx_eq : x = delimit a ++ b := by
      clear hi hcopyB houter hparse_ok hparse_none
      induction x using List.twoStepInduction generalizing a b with
      | nil => simp [undelimit] at hux
      | singleton c =>
        cases c with
        | false =>
          simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hux
          rcases hux with ⟨rfl, rfl⟩; rfl
        | true => simp [undelimit] at hux
      | cons_cons c1 c2 rest ih =>
        cases c1 with
        | false =>
          simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hux
          rcases hux with ⟨rfl, rfl⟩; rfl
        | true =>
          simp only [undelimit, Option.map_eq_some_iff, Prod.exists] at hux
          rcases hux with ⟨a', b', hrest, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [delimit, List.cons_append, ih a' b' hrest]
    have hxlen : 2 * a.length + b.length + 1 = x.length := by
      rw [hx_eq, List.length_append, length_delimit]; omega
    have hp := hparse_ok a b [] false
    simp only [List.append_nil, ← hx_eq] at hp
    obtain ⟨v2, ho⟩ := houter (List.replicate a.length false) b [] false
    simp only [List.append_nil, List.length_replicate] at ho
    set revOut := ((List.replicate a.length false).map (fun _ => b.reverse)).flatten
    obtain ⟨v3, S3, hrev, _, hS3_2, _⟩ := moveB_run (M := repProg)
      (self := (4 : Fin 7)) (next := 5) (a := (3 : Fin 4)) (b := 2)
      (d := some) (g := id) rfl (by decide) revOut revOut [] v2
      (st b [] [] revOut) (by simp [st]) rfl rfl
    have hrevOut : revOut.reverse = (a.map (fun _ => b)).flatten := by
      simp only [revOut, List.map_replicate, List.reverse_flatten,
        List.reverse_replicate, List.map_replicate, List.reverse_reverse, List.map_const']
    have hrevLen : revOut.length = a.length * b.length := by
      simp [revOut, List.length_flatten, List.map_replicate, List.sum_replicate]
    refine ⟨v3, S3, ?_, ?_⟩
    · change RunLe repProg _ ⟨_, _, update _ 0 (x.map id)⟩ _
      rw [List.map_id, hi]
      apply ((hp.trans ho).trans hrev).le
      simp only [hrevLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      nlinarith
    · simpa [replicateCopiesRaw, hux, hrevOut, comp, st] using hS3_2

-- Length comparison `lenLeRaw (delimit x ++ y) = decide (x.length ≤ y.length)`.
private def lenLeStep (s : List Bool) : List Bool :=
  let a := fld true false s
  let b := fld false true s
  if a.isEmpty || b.isEmpty then delimit a ++ b
  else delimit a.tail ++ b.tail

private lemma polyLenLeStep : IsPolyTime lenLeStep := by
  have ha := polyFld true false
  have hb := polyFld false true
  exact polyIf (polyBoolOr (ha.comp polyIsEmpty) (hb.comp polyIsEmpty))
    (polyPack2 ha hb) (polyPack2 (ha.comp polyTail) (hb.comp polyTail))

private lemma lenLeStep_length (s : List Bool) : (lenLeStep s).length ≤ s.length + 1 := by
  have h := length_fld_pair s
  unfold lenLeStep; dsimp only; split_ifs
  · simp only [List.length_append, length_delimit]; omega
  · simp only [List.length_append, length_delimit, List.length_tail]; omega

private lemma lenLeStep_iterate (a b : List Bool) (k : ℕ) (hk : min a.length b.length ≤ k) :
    (fld true false (lenLeStep^[k] (delimit a ++ b))).isEmpty = decide (a.length ≤ b.length) := by
  induction a generalizing b k with
  | nil =>
    induction k with
    | zero => simp [fld_delimit]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have h1 : lenLeStep (delimit [] ++ b) = delimit [] ++ b := by simp [lenLeStep, fld_delimit]
      rw [h1]; exact ih (Nat.zero_le _)
  | cons x xs ih =>
    cases b with
    | nil =>
      induction k with
      | zero =>
        simp only [Function.iterate_zero_apply, List.append_nil]
        rw [← List.append_nil (delimit (x :: xs)), fld_delimit]
        simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply]
        have h1 : lenLeStep (delimit (x :: xs) ++ []) = delimit (x :: xs) ++ [] := by
          unfold lenLeStep; dsimp only; rw [fld_delimit, fld_delimit]; simp
        rw [h1]; exact ihk (Nat.zero_le _)
    | cons y ys =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply]
        have h1 : lenLeStep (delimit (x :: xs) ++ (y :: ys)) = delimit xs ++ ys := by
          simp [lenLeStep, fld_delimit]
        rw [h1]
        have h := ih ys k (by simp at hk ⊢; omega)
        simpa using h

private def lenLeRaw (x : List Bool) : Bool :=
  (fld true false (lenLeStep^[3 * x.length + 1] x)).isEmpty

private lemma polyLenLeRaw : IsPolyTime lenLeRaw :=
  ((polyIterateRaw polyLenLeStep 1 lenLeStep_length).comp (polyFld true false)).comp polyIsEmpty

private lemma lenLeRaw_delimit (a b : List Bool) :
    lenLeRaw (delimit a ++ b) = decide (a.length ≤ b.length) := by
  unfold lenLeRaw
  exact lenLeStep_iterate a b _ (by simp; omega)

-- `delimitBody` for streaming row construction without re-delimiting whole rows.
private def delimitBody : List Bool → List Bool
  | [] => []
  | b :: l => true :: b :: delimitBody l

private lemma polyDelimitBody : IsPolyTime delimitBody := by
  have h : scan (fun (_ : Unit) (b : Bool) => ((), [true, b])) (fun _ => []) () = delimitBody := by
    funext x
    induction x with
    | nil => rfl
    | cons b xs ih => simp [scan, delimitBody, ih]
  exact h ▸ polyScan _ _ _

private lemma length_delimitBody (l : List Bool) : (delimitBody l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b xs ih => simp [delimitBody, ih]; omega

private lemma delimit_append (s t : List Bool) :
    delimit (s ++ t) = delimitBody s ++ delimit t := by
  induction s with
  | nil => rfl
  | cons b xs ih => simp [delimit, delimitBody, ih]

private lemma delimitBody_append (s t : List Bool) :
    delimitBody (s ++ t) = delimitBody s ++ delimitBody t := by
  induction s with
  | nil => rfl
  | cons b xs ih => simp [delimitBody, ih]

-- Helper to bound `bitEncode` lengths of `ℕ`, `List ℕ`, `List (List ℕ)`.
private lemma encodeNat_length_le_of_lt {a q : ℕ} (ha : a < q) :
    (Computability.encodeNat a).length ≤ (Computability.encodeNat q).length := by
  rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
  exact Nat.size_le_size ha.le

private lemma halfModQ_length_le (q a : ℕ) :
    (Computability.encodeNat (halfModQ q a)).length ≤ (Computability.encodeNat q).length := by
  unfold halfModQ
  split_ifs with h1 h2
  · exact encodeNat_length_le_of_lt (by omega)
  · exact encodeNat_length_le_of_lt (by omega)
  · simp [Computability.encodeNat, Computability.encodeNum]

private lemma doubleModQ_length_le (q a : ℕ) :
    (Computability.encodeNat (doubleModQ q a)).length ≤ (Computability.encodeNat q).length := by
  unfold doubleModQ
  split_ifs with h1 h2
  · exact encodeNat_length_le_of_lt h2
  · exact encodeNat_length_le_of_lt (by omega)
  · simp [Computability.encodeNat, Computability.encodeNum]

private lemma addModQ_length_le (q acc a : ℕ) :
    (Computability.encodeNat (addModQ q acc a)).length ≤ (Computability.encodeNat q).length := by
  unfold addModQ
  split_ifs with h1 h2
  · exact encodeNat_length_le_of_lt h2
  · exact encodeNat_length_le_of_lt (by omega)
  · simp [Computability.encodeNat, Computability.encodeNum]

private lemma subModQ_length_le (q acc a : ℕ) :
    (Computability.encodeNat (subModQ q acc a)).length ≤ (Computability.encodeNat q).length := by
  unfold subModQ
  split_ifs with h1 h2
  · exact encodeNat_length_le_of_lt (by omega)
  · exact encodeNat_length_le_of_lt (by omega)
  · simp [Computability.encodeNat, Computability.encodeNum]

-- Generic flat matrix mapper (`c = 0` iteration with fuel tokens).
-- State layout: `q, remA, curRow, inRow, fuel, outA` (first five delimited).
private def mapMatStep (op : List Bool → List Bool) (s : List Bool) : List Bool :=
  let q := fld true false s
  let r1 := fld false true s
  let remA := fld true false r1
  let r2 := fld false true r1
  let curRow := fld true false r2
  let r3 := fld false true r2
  let inRow := fld true false r3
  let r4 := fld false true r3
  let fuel := fld true false r4
  let outA := fld false true r4
  let tok := fld true false fuel
  let restFuel := fld false true fuel
  let pad4 : List Bool := [false, false, false, false]
  if fuel.isEmpty then s
  else if !curRow.isEmpty then
    let a := fld true false curRow
    let restRow := fld false true curRow
    let chunk := delimitBody (delimit (op (delimit q ++ a)))
    if lenLeRaw (delimit (chunk ++ pad4) ++ tok) then
      delimit q ++ (delimit remA ++ (delimit restRow ++
        (delimit [true] ++ (delimit restFuel ++ (outA ++ chunk)))))
    else s
  else if inRow.headD false then
    if lenLeRaw (delimit pad4 ++ tok) then
      delimit q ++ (delimit remA ++ (delimit [] ++
        (delimit [false] ++ (delimit restFuel ++ (outA ++ [false])))))
    else s
  else if !remA.isEmpty then
    let row := fld true false remA
    let restA := fld false true remA
    if lenLeRaw (delimit pad4 ++ tok) then
      delimit q ++ (delimit restA ++ (delimit row ++
        (delimit [true] ++ (delimit restFuel ++ outA))))
    else s
  else s

private lemma polyMapMatStep {op : List Bool → List Bool} (hop : IsPolyTime op) :
    IsPolyTime (mapMatStep op) := by
  have hq := polyFld true false
  have hr1 := polyFld false true
  have hremA := hr1.comp (polyFld true false)
  have hr2 := hr1.comp (polyFld false true)
  have hcurRow := hr2.comp (polyFld true false)
  have hr3 := hr2.comp (polyFld false true)
  have hinRow := hr3.comp (polyFld true false)
  have hr4 := hr3.comp (polyFld false true)
  have hfuel := hr4.comp (polyFld true false)
  have houtA := hr4.comp (polyFld false true)
  have htok := hfuel.comp (polyFld true false)
  have hrestFuel := hfuel.comp (polyFld false true)
  have hpad4 := polyConst [false, false, false, false]
  have ha := hcurRow.comp (polyFld true false)
  have hrestRow := hcurRow.comp (polyFld false true)
  have hchunk := (((polyPack2 hq ha).comp hop).comp polyDelimit).comp polyDelimitBody
  have hrow := hremA.comp (polyFld true false)
  have hrestA := hremA.comp (polyFld false true)
  have hguardChunk := (polyPack2 (polyAppend hchunk hpad4) htok).comp polyLenLeRaw
  have hguardPad := (polyPack2 hpad4 htok).comp polyLenLeRaw
  have hbr1 := polyIf hguardChunk
    (polyPack2 hq (polyPack2 hremA (polyPack2 hrestRow
      (polyPack2 (polyConst [true]) (polyPack2 hrestFuel (polyAppend houtA hchunk))))))
    polyId
  have hbr2 := polyIf hguardPad
    (polyPack2 hq (polyPack2 hremA (polyPack2 (polyConst [])
      (polyPack2 (polyConst [false])
        (polyPack2 hrestFuel (polyAppend houtA (polyConst [false])))))))
    polyId
  have hbr3 := polyIf hguardPad
    (polyPack2 hq (polyPack2 hrestA (polyPack2 hrow
      (polyPack2 (polyConst [true]) (polyPack2 hrestFuel houtA)))))
    polyId
  have h := polyIf (hfuel.comp polyIsEmpty) polyId
    (polyIf (polyBoolNot (hcurRow.comp polyIsEmpty)) hbr1
      (polyIf (hinRow.comp (polyHeadD false)) hbr2
        (polyIf (polyBoolNot (hremA.comp polyIsEmpty)) hbr3 polyId)))
  exact (show _ = mapMatStep op by funext s; rfl) ▸ h

private lemma mapMatStep_length (op : List Bool → List Bool) (s : List Bool) :
    (mapMatStep op s).length ≤ s.length := by
  have h1 := length_fld_pair s
  have h2 := length_fld_pair (fld false true s)
  have h3 := length_fld_pair (fld false true (fld false true s))
  have h4 := length_fld_pair (fld false true (fld false true (fld false true s)))
  have h5 := length_fld_pair (fld false true (fld false true (fld false true (fld false true s))))
  have hfuel := length_fld_pair (fld true false
    (fld false true (fld false true (fld false true (fld false true s)))))
  have hcur := length_fld_pair (fld true false (fld false true (fld false true s)))
  have hrem := length_fld_pair (fld true false (fld false true s))
  unfold mapMatStep; dsimp only
  split_ifs with hfe hce hgc hir hgp1 hre hgp2
  · exact le_rfl
  · rw [lenLeRaw_delimit, decide_eq_true_eq] at hgc
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hgc ⊢
    omega
  · exact le_rfl
  · rw [lenLeRaw_delimit, decide_eq_true_eq] at hgp1
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hgp1 ⊢
    omega
  · exact le_rfl
  · rw [lenLeRaw_delimit, decide_eq_true_eq] at hgp2
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hgp2 ⊢
    omega
  · exact le_rfl
  · exact le_rfl

private def mapMat (op : ℕ → ℕ → ℕ) (q : ℕ) (A : List (List ℕ)) : List (List ℕ) :=
  A.map (fun row => row.map (op q))

private def mapMatFuelTok (qBits : List Bool) : List Bool :=
  delimitBody (delimit qBits) ++ [false, false, false, false]

private def mapMatSteps (A : List (List ℕ)) : ℕ :=
  (A.map (fun r => r.length + 2)).sum

private lemma mapMatSteps_le_bitEncode (A : List (List ℕ)) :
    mapMatSteps A ≤ 2 * (bitEncode A).length := by
  induction A with
  | nil => simp [mapMatSteps]
  | cons row rows ih =>
    have hrow_len : row.length ≤ (bitEncode row).length := by
      change row.length ≤ ((row.map bitEncode).map delimit).flatten.length
      have := length_le_length_flatten_delimit (row.map bitEncode)
      simpa using this
    have hA_len : (bitEncode (row :: rows)).length =
        2 * (bitEncode row).length + 1 + (bitEncode rows).length := by
      change (delimit (bitEncode row) ++ bitEncode rows).length = _
      rw [List.length_append, length_delimit]
    simp only [mapMatSteps, List.map_cons, List.sum_cons] at ih ⊢
    omega

private lemma isEmpty_delimit_append (l r : List Bool) : (delimit l ++ r).isEmpty = false := by
  cases l <;> rfl

private lemma mapMatStep_row_iterate {op : List Bool → List Bool} {opN : ℕ → ℕ → ℕ}
    (hop : ∀ q a, op (delimit (Computability.encodeNat q) ++ Computability.encodeNat a) =
      Computability.encodeNat (opN q a))
    (hlen : ∀ q a, (Computability.encodeNat (opN q a)).length ≤ (Computability.encodeNat q).length)
    (q : ℕ) (remA : List (List ℕ)) (row : List ℕ) (outA : List Bool) (ftok : ℕ)
    (hftok : row.length + 1 ≤ ftok) (k : ℕ) (hk : row.length + 1 ≤ k) :
    let qB := Computability.encodeNat q
    let tok := mapMatFuelTok qB
    (mapMatStep op)^[k] (delimit qB ++ (delimit (bitEncode remA) ++
        (delimit (bitEncode row) ++ (delimit [true] ++
          (delimit ((List.replicate ftok (delimit tok)).flatten) ++ outA))))) =
      (mapMatStep op)^[k - (row.length + 1)] (delimit qB ++ (delimit (bitEncode remA) ++
        (delimit [] ++ (delimit [false] ++
          (delimit ((List.replicate (ftok - (row.length + 1)) (delimit tok)).flatten) ++
            (outA ++ delimit (bitEncode (row.map (opN q))))))))) := by
  intro qB tok
  induction row generalizing outA ftok k with
  | nil =>
    cases ftok with
    | zero => simp at hftok
    | succ ftok =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply (mapMatStep op) k]
        have htok_len : [false, false, false, false].length ≤ tok.length := by
          simp [tok, mapMatFuelTok]
        have hstep : mapMatStep op (delimit qB ++ (delimit (bitEncode remA) ++
            (delimit (bitEncode ([] : List ℕ)) ++ (delimit [true] ++
              (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outA))))) =
            delimit qB ++ (delimit (bitEncode remA) ++ (delimit [] ++ (delimit [false] ++
              (delimit ((List.replicate ftok (delimit tok)).flatten) ++ (outA ++ [false]))))) := by
          have hrep : (List.replicate (ftok + 1) (delimit tok)).flatten =
              delimit tok ++ (List.replicate ftok (delimit tok)).flatten := by
            simp [List.replicate_succ]
          have hne : ((List.replicate (ftok + 1) (delimit tok)).flatten).isEmpty = false := by
            rw [hrep]; exact isEmpty_delimit_append _ _
          unfold mapMatStep
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, hne, show (bitEncode ([] : List ℕ)) = [] from rfl,
            List.isEmpty_nil, Bool.not_true, List.headD_cons]
          rw [hrep]
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, lenLeRaw_delimit, htok_len, decide_true]
        rw [hstep]
        simp [show bitEncode ([] : List ℕ) = [] from rfl, delimit]
  | cons a as ih =>
    cases ftok with
    | zero => simp at hftok
    | succ ftok =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply (mapMatStep op) k]
        have hrep : (List.replicate (ftok + 1) (delimit tok)).flatten =
            delimit tok ++ (List.replicate ftok (delimit tok)).flatten := by
          simp [List.replicate_succ]
        have hrow_eq : bitEncode (a :: as) = delimit (Computability.encodeNat a) ++ bitEncode as :=
          rfl
        have hne_fuel : ((List.replicate (ftok + 1) (delimit tok)).flatten).isEmpty = false := by
          rw [hrep]; exact isEmpty_delimit_append _ _
        have hne_row : (bitEncode (a :: as)).isEmpty = false := by
          rw [hrow_eq]; exact isEmpty_delimit_append _ _
        have hchunk_len : (delimitBody (delimit (Computability.encodeNat (opN q a))) ++
            [false, false, false, false]).length ≤ tok.length := by
          have := hlen q a
          simp only [tok, mapMatFuelTok, qB, List.length_append, length_delimitBody,
            length_delimit, List.length_cons, List.length_nil]
          omega
        have hstep : mapMatStep op (delimit qB ++ (delimit (bitEncode remA) ++
            (delimit (bitEncode (a :: as)) ++ (delimit [true] ++
              (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outA))))) =
            delimit qB ++ (delimit (bitEncode remA) ++ (delimit (bitEncode as) ++
              (delimit [true] ++ (delimit ((List.replicate ftok (delimit tok)).flatten) ++
                (outA ++ delimitBody (delimit (Computability.encodeNat (opN q a)))))))) := by
          unfold mapMatStep
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, hne_fuel, hne_row, Bool.not_false]
          rw [hrep, hrow_eq]
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, qB, hop, lenLeRaw_delimit, hchunk_len, decide_true]
        rw [hstep]
        have hih := ih (outA ++ delimitBody (delimit (Computability.encodeNat (opN q a))))
          ftok (by simp at hftok; omega) k (by simp at hk; omega)
        rw [hih]
        have hksub : k - (as.length + 1) = k + 1 - ((a :: as).length + 1) := by
          simp only [List.length_cons]; omega
        have hfsub : ftok - (as.length + 1) = ftok + 1 - ((a :: as).length + 1) := by
          simp only [List.length_cons]; omega
        rw [hksub, hfsub, List.append_assoc]
        congr 2
        have hmap : bitEncode ((a :: as).map (opN q)) =
            delimit (Computability.encodeNat (opN q a)) ++ bitEncode (as.map (opN q)) := rfl
        rw [hmap, delimit_append]

private lemma mapMatStep_mat_iterate {op : List Bool → List Bool} {opN : ℕ → ℕ → ℕ}
    (hop : ∀ q a, op (delimit (Computability.encodeNat q) ++ Computability.encodeNat a) =
      Computability.encodeNat (opN q a))
    (hlen : ∀ q a, (Computability.encodeNat (opN q a)).length ≤ (Computability.encodeNat q).length)
    (q : ℕ) (A : List (List ℕ)) (outA : List Bool) (ftok : ℕ)
    (hftok : mapMatSteps A ≤ ftok) (k : ℕ) (hk : mapMatSteps A ≤ k) :
    let qB := Computability.encodeNat q
    let tok := mapMatFuelTok qB
    (mapMatStep op)^[k] (delimit qB ++ (delimit (bitEncode A) ++
        (delimit [] ++ (delimit [false] ++
          (delimit ((List.replicate ftok (delimit tok)).flatten) ++ outA))))) =
      delimit qB ++ (delimit [] ++ (delimit [] ++ (delimit [false] ++
        (delimit ((List.replicate (ftok - mapMatSteps A) (delimit tok)).flatten) ++
          (outA ++ bitEncode (mapMat opN q A)))))) := by
  intro qB tok
  induction A generalizing outA ftok k with
  | nil =>
    have hnoop : ∀ f, mapMatStep op (delimit qB ++ (delimit [] ++ (delimit [] ++
        (delimit [false] ++ (delimit f ++ outA))))) =
        delimit qB ++ (delimit [] ++ (delimit [] ++
          (delimit [false] ++ (delimit f ++ outA)))) := by
      intro f
      unfold mapMatStep
      by_cases hf : f.isEmpty
      · simp [fld_delimit, hf]
      · simp [fld_delimit, hf]
    have h0 : mapMatSteps [] = 0 := rfl
    simp only [h0, Nat.sub_zero, mapMat, List.map_nil,
      show bitEncode ([] : List (List ℕ)) = [] from rfl,
      List.append_nil]
    clear hftok hk
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply (mapMatStep op) k, hnoop, ihk]
  | cons row rows ih =>
    have hsteps : mapMatSteps (row :: rows) = (row.length + 2) + mapMatSteps rows := rfl
    cases ftok with
    | zero => simp [hsteps] at hftok
    | succ ftok =>
      cases k with
      | zero => simp [hsteps] at hk
      | succ k =>
        rw [Function.iterate_succ_apply (mapMatStep op) k]
        have hrep : (List.replicate (ftok + 1) (delimit tok)).flatten =
            delimit tok ++ (List.replicate ftok (delimit tok)).flatten := by
          simp [List.replicate_succ]
        have hA_eq : bitEncode (row :: rows) = delimit (bitEncode row) ++ bitEncode rows := rfl
        have hne_fuel : ((List.replicate (ftok + 1) (delimit tok)).flatten).isEmpty = false := by
          rw [hrep]; exact isEmpty_delimit_append _ _
        have hne_A : (bitEncode (row :: rows)).isEmpty = false := by
          rw [hA_eq]; exact isEmpty_delimit_append _ _
        have htok_len : [false, false, false, false].length ≤ tok.length := by
          simp [tok, mapMatFuelTok]
        have hstep : mapMatStep op (delimit qB ++ (delimit (bitEncode (row :: rows)) ++
            (delimit [] ++ (delimit [false] ++
              (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outA))))) =
            delimit qB ++ (delimit (bitEncode rows) ++ (delimit (bitEncode row) ++
              (delimit [true] ++ (delimit ((List.replicate ftok (delimit tok)).flatten) ++
                outA)))) := by
          unfold mapMatStep
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, hne_fuel, List.isEmpty_nil, Bool.not_true, List.headD_cons,
            hne_A, Bool.not_false]
          rw [hrep, hA_eq]
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, lenLeRaw_delimit, htok_len, decide_true]
        rw [hstep]
        rw [mapMatStep_row_iterate hop hlen q rows row outA ftok (by omega) k (by omega)]
        rw [ih (outA ++ delimit (bitEncode (row.map (opN q))))
          (ftok - (row.length + 1)) (by omega) (k - (row.length + 1)) (by omega)]
        have hfsub : ftok - (row.length + 1) - mapMatSteps rows =
            ftok + 1 - mapMatSteps (row :: rows) := by omega
        rw [hfsub, List.append_assoc]
        rfl

private def mapMatRaw (op : List Bool → List Bool) (x : List Bool) : List Bool :=
  let q := fld true false x
  let A := fld false true x
  let tok := delimitBody (delimit q) ++ [false, false, false, false]
  let fuel := replicateCopiesRaw (delimit (x ++ x) ++ delimit tok)
  let init := delimit q ++ (delimit A ++ (delimit [] ++ (delimit [false] ++ (delimit fuel ++ []))))
  let out := (mapMatStep op)^[3 * init.length + 1] init
  fld false true (fld false true (fld false true (fld false true (fld false true out))))

private lemma polyMapMatRaw {op : List Bool → List Bool} (hop : IsPolyTime op) :
    IsPolyTime (mapMatRaw op) := by
  have hq := polyFld true false
  have hA := polyFld false true
  have htok := polyAppend ((hq.comp polyDelimit).comp polyDelimitBody)
    (polyConst [false, false, false, false])
  have hfuel := (polyPack2 (polyAppend polyId polyId) (htok.comp polyDelimit)).comp
    polyReplicateCopiesRaw
  have hinit := polyPack2 hq (polyPack2 hA (polyPack2 (polyConst [])
    (polyPack2 (polyConst [false]) (polyPack2 hfuel (polyConst [])))))
  have hiter := polyIterateRaw (polyMapMatStep hop) 0 (fun s => by
    simpa using mapMatStep_length op s)
  have hextract := ((((polyFld false true).comp (polyFld false true)).comp
    (polyFld false true)).comp (polyFld false true)).comp (polyFld false true)
  have h := (hinit.comp hiter).comp hextract
  exact isPolyTime_congr h (fun x => by dsimp only [mapMatRaw, Function.comp_apply, id_eq])

private lemma mapMatRaw_encode {op : List Bool → List Bool} {opN : ℕ → ℕ → ℕ}
    (hop : ∀ q a, op (delimit (Computability.encodeNat q) ++ Computability.encodeNat a) =
      Computability.encodeNat (opN q a))
    (hlen : ∀ q a, (Computability.encodeNat (opN q a)).length ≤ (Computability.encodeNat q).length)
    (q : ℕ) (A : List (List ℕ)) :
    mapMatRaw op (delimit (Computability.encodeNat q) ++ bitEncode A) =
      bitEncode (mapMat opN q A) := by
  unfold mapMatRaw
  set x := delimit (Computability.encodeNat q) ++ bitEncode A
  have hqx : fld true false x = Computability.encodeNat q := by simp [x, fld_delimit]
  have hAx : fld false true x = bitEncode A := by simp [x, fld_delimit]
  dsimp only
  rw [hqx, hAx]
  set qB := Computability.encodeNat q
  set tok := mapMatFuelTok qB
  have hrep : replicateCopiesRaw (delimit (x ++ x) ++ delimit tok) =
      (List.replicate (x ++ x).length (delimit tok)).flatten := by
    simp [replicateCopiesRaw, undelimit_delimit, List.map_const']
  have htok_eq : delimitBody (delimit qB) ++ [false, false, false, false] = tok := rfl
  rw [htok_eq, hrep]
  have hftok : mapMatSteps A ≤ (x ++ x).length := by
    have h1 := mapMatSteps_le_bitEncode A
    have h2 : (bitEncode A).length ≤ x.length := by simp [x]
    simp only [List.length_append]
    omega
  have hk : mapMatSteps A ≤ 3 * (delimit qB ++ (delimit (bitEncode A) ++ (delimit [] ++
      (delimit [false] ++ (delimit ((List.replicate (x ++ x).length (delimit tok)).flatten) ++
        []))))).length + 1 := by
    have h1 := mapMatSteps_le_bitEncode A
    simp only [List.length_append, length_delimit]
    omega
  rw [mapMatStep_mat_iterate hop hlen q A [] (x ++ x).length hftok _ hk]
  simp [fld_delimit]

-- Generic flat zip-fold (`c = 0` iteration with fuel tokens).
-- State layout: `q, remA, remB, curRow, curAcc, inRow, fuel, outB`
private def zipFoldStep (op : List Bool → List Bool) (s : List Bool) : List Bool :=
  let q := fld true false s
  let r1 := fld false true s
  let remA := fld true false r1
  let r2 := fld false true r1
  let remB := fld true false r2
  let r3 := fld false true r2
  let curRow := fld true false r3
  let r4 := fld false true r3
  let curAcc := fld true false r4
  let r5 := fld false true r4
  let inRow := fld true false r5
  let r6 := fld false true r5
  let fuel := fld true false r6
  let outB := fld false true r6
  let tok := fld true false fuel
  let restFuel := fld false true fuel
  let pad4 : List Bool := [false, false, false, false]
  if fuel.isEmpty then s
  else if !curRow.isEmpty then
    let a := fld true false curRow
    let restRow := fld false true curRow
    let acc' := op (delimit q ++ (delimit curAcc ++ a))
    if lenLeRaw (delimit (acc' ++ pad4) ++ tok) then
      delimit q ++ (delimit remA ++ (delimit remB ++ (delimit restRow ++
        (delimit acc' ++ (delimit [true] ++ (delimit restFuel ++ outB))))))
    else s
  else if inRow.headD false then
    let chunk := delimit curAcc
    if lenLeRaw (delimit (chunk ++ pad4) ++ tok) then
      delimit q ++ (delimit remA ++ (delimit remB ++ (delimit [] ++
        (delimit [] ++ (delimit [false] ++ (delimit restFuel ++ (outB ++ chunk)))))))
    else s
  else if !remA.isEmpty && !remB.isEmpty then
    let row := fld true false remA
    let restA := fld false true remA
    let bi := fld true false remB
    let restB := fld false true remB
    if lenLeRaw (delimit pad4 ++ tok) then
      delimit q ++ (delimit restA ++ (delimit restB ++ (delimit row ++
        (delimit bi ++ (delimit [true] ++ (delimit restFuel ++ outB))))))
    else s
  else s

private lemma polyZipFoldStep {op : List Bool → List Bool} (hop : IsPolyTime op) :
    IsPolyTime (zipFoldStep op) := by
  have hq := polyFld true false
  have hr1 := polyFld false true
  have hremA := hr1.comp (polyFld true false)
  have hr2 := hr1.comp (polyFld false true)
  have hremB := hr2.comp (polyFld true false)
  have hr3 := hr2.comp (polyFld false true)
  have hcurRow := hr3.comp (polyFld true false)
  have hr4 := hr3.comp (polyFld false true)
  have hcurAcc := hr4.comp (polyFld true false)
  have hr5 := hr4.comp (polyFld false true)
  have hinRow := hr5.comp (polyFld true false)
  have hr6 := hr5.comp (polyFld false true)
  have hfuel := hr6.comp (polyFld true false)
  have houtB := hr6.comp (polyFld false true)
  have htok := hfuel.comp (polyFld true false)
  have hrestFuel := hfuel.comp (polyFld false true)
  have hpad4 := polyConst [false, false, false, false]
  have ha := hcurRow.comp (polyFld true false)
  have hrestRow := hcurRow.comp (polyFld false true)
  have hacc' := (polyPack2 hq (polyPack2 hcurAcc ha)).comp hop
  have hchunk := hcurAcc.comp polyDelimit
  have hrow := hremA.comp (polyFld true false)
  have hrestA := hremA.comp (polyFld false true)
  have hbi := hremB.comp (polyFld true false)
  have hrestB := hremB.comp (polyFld false true)
  have hbr1 := polyIf ((polyPack2 (polyAppend hacc' hpad4) htok).comp polyLenLeRaw)
    (polyPack2 hq (polyPack2 hremA (polyPack2 hremB (polyPack2 hrestRow
      (polyPack2 hacc' (polyPack2 (polyConst [true]) (polyPack2 hrestFuel houtB)))))))
    polyId
  have hbr2 := polyIf ((polyPack2 (polyAppend hchunk hpad4) htok).comp polyLenLeRaw)
    (polyPack2 hq (polyPack2 hremA (polyPack2 hremB (polyPack2 (polyConst [])
      (polyPack2 (polyConst []) (polyPack2 (polyConst [false])
        (polyPack2 hrestFuel (polyAppend houtB hchunk))))))))
    polyId
  have hbr3 := polyIf ((polyPack2 hpad4 htok).comp polyLenLeRaw)
    (polyPack2 hq (polyPack2 hrestA (polyPack2 hrestB (polyPack2 hrow
      (polyPack2 hbi (polyPack2 (polyConst [true]) (polyPack2 hrestFuel houtB)))))))
    polyId
  have h := polyIf (hfuel.comp polyIsEmpty) polyId
    (polyIf (polyBoolNot (hcurRow.comp polyIsEmpty)) hbr1
      (polyIf (hinRow.comp (polyHeadD false)) hbr2
        (polyIf (polyBoolAnd (polyBoolNot (hremA.comp polyIsEmpty))
          (polyBoolNot (hremB.comp polyIsEmpty))) hbr3 polyId)))
  exact (show _ = zipFoldStep op by funext s; rfl) ▸ h

private lemma zipFoldStep_length (op : List Bool → List Bool) (s : List Bool) :
    (zipFoldStep op s).length ≤ s.length := by
  have h1 := length_fld_pair s
  have h2 := length_fld_pair (fld false true s)
  have h3 := length_fld_pair (fld false true (fld false true s))
  have h4 := length_fld_pair (fld false true (fld false true (fld false true s)))
  have h5 := length_fld_pair (fld false true (fld false true (fld false true (fld false true s))))
  have h6 := length_fld_pair (fld false true
    (fld false true (fld false true (fld false true (fld false true s)))))
  have h7 := length_fld_pair (fld false true
    (fld false true (fld false true (fld false true (fld false true (fld false true s))))))
  have hfuel := length_fld_pair (fld true false (fld false true
    (fld false true (fld false true (fld false true (fld false true (fld false true s)))))))
  have hcur := length_fld_pair (fld true false
    (fld false true (fld false true (fld false true s))))
  have hremA := length_fld_pair (fld true false (fld false true s))
  have hremB := length_fld_pair (fld true false (fld false true (fld false true s)))
  unfold zipFoldStep; dsimp only
  split_ifs with hfe hce hg1 hir hg2 hre hg3
  · exact le_rfl
  · rw [lenLeRaw_delimit, decide_eq_true_eq] at hg1
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hg1 ⊢
    omega
  · exact le_rfl
  · rw [lenLeRaw_delimit, decide_eq_true_eq] at hg2
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hg2 ⊢
    omega
  · exact le_rfl
  · rw [lenLeRaw_delimit, decide_eq_true_eq] at hg3
    simp only [List.length_append, length_delimit, List.length_cons, List.length_nil] at hg3 ⊢
    omega
  · exact le_rfl
  · exact le_rfl

private def zipFold (op : ℕ → ℕ → ℕ → ℕ) (q : ℕ) (A : List (List ℕ)) (b : List ℕ) : List ℕ :=
  List.zipWith (fun row bi => row.foldl (op q) bi) A b

private lemma zipFoldStep_row_iterate {op : List Bool → List Bool} {opN : ℕ → ℕ → ℕ → ℕ}
    (hop : ∀ q acc a, op (delimit (Computability.encodeNat q) ++
        (delimit (Computability.encodeNat acc) ++ Computability.encodeNat a)) =
      Computability.encodeNat (opN q acc a))
    (hlen : ∀ q acc a, (Computability.encodeNat (opN q acc a)).length ≤
      (Computability.encodeNat q).length)
    (q : ℕ) (remA : List (List ℕ)) (remB : List ℕ) (row : List ℕ) (acc : ℕ)
    (hacc : (Computability.encodeNat acc).length ≤ (Computability.encodeNat q).length)
    (outB : List Bool) (ftok : ℕ) (hftok : row.length + 1 ≤ ftok)
    (k : ℕ) (hk : row.length + 1 ≤ k) :
    let qB := Computability.encodeNat q
    let tok := mapMatFuelTok qB
    (zipFoldStep op)^[k] (delimit qB ++ (delimit (bitEncode remA) ++ (delimit (bitEncode remB) ++
        (delimit (bitEncode row) ++ (delimit (Computability.encodeNat acc) ++ (delimit [true] ++
          (delimit ((List.replicate ftok (delimit tok)).flatten) ++ outB))))))) =
      (zipFoldStep op)^[k - (row.length + 1)] (delimit qB ++ (delimit (bitEncode remA) ++
        (delimit (bitEncode remB) ++ (delimit [] ++ (delimit [] ++ (delimit [false] ++
          (delimit ((List.replicate (ftok - (row.length + 1)) (delimit tok)).flatten) ++
            (outB ++ delimit (Computability.encodeNat (row.foldl (opN q) acc)))))))))) := by
  intro qB tok
  induction row generalizing acc outB ftok k with
  | nil =>
    cases ftok with
    | zero => simp at hftok
    | succ ftok =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply (zipFoldStep op) k]
        have hrep : (List.replicate (ftok + 1) (delimit tok)).flatten =
            delimit tok ++ (List.replicate ftok (delimit tok)).flatten := by
          simp [List.replicate_succ]
        have hne : ((List.replicate (ftok + 1) (delimit tok)).flatten).isEmpty = false := by
          rw [hrep]; exact isEmpty_delimit_append _ _
        have hchunk_len : (delimit (Computability.encodeNat acc) ++
            [false, false, false, false]).length ≤ tok.length := by
          simp only [tok, mapMatFuelTok, qB, List.length_append, length_delimitBody,
            length_delimit, List.length_cons, List.length_nil]
          omega
        have hstep : zipFoldStep op (delimit qB ++ (delimit (bitEncode remA) ++
            (delimit (bitEncode remB) ++ (delimit (bitEncode ([] : List ℕ)) ++
              (delimit (Computability.encodeNat acc) ++ (delimit [true] ++
                (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outB))))))) =
            delimit qB ++ (delimit (bitEncode remA) ++ (delimit (bitEncode remB) ++
              (delimit [] ++ (delimit [] ++ (delimit [false] ++
                (delimit ((List.replicate ftok (delimit tok)).flatten) ++
                  (outB ++ delimit (Computability.encodeNat acc)))))))) := by
          unfold zipFoldStep
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, hne, show bitEncode ([] : List ℕ) = [] from rfl,
            List.isEmpty_nil, Bool.not_true, List.headD_cons]
          rw [hrep]
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, lenLeRaw_delimit, hchunk_len, decide_true]
        rw [hstep]
        simp
  | cons a as ih =>
    cases ftok with
    | zero => simp at hftok
    | succ ftok =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply (zipFoldStep op) k]
        have hrep : (List.replicate (ftok + 1) (delimit tok)).flatten =
            delimit tok ++ (List.replicate ftok (delimit tok)).flatten := by
          simp [List.replicate_succ]
        have hrow_eq : bitEncode (a :: as) = delimit (Computability.encodeNat a) ++ bitEncode as :=
          rfl
        have hne_fuel : ((List.replicate (ftok + 1) (delimit tok)).flatten).isEmpty = false := by
          rw [hrep]; exact isEmpty_delimit_append _ _
        have hne_row : (bitEncode (a :: as)).isEmpty = false := by
          rw [hrow_eq]; exact isEmpty_delimit_append _ _
        have hacc'_len : (Computability.encodeNat (opN q acc a) ++
            [false, false, false, false]).length ≤ tok.length := by
          have := hlen q acc a
          simp only [tok, mapMatFuelTok, qB, List.length_append, length_delimitBody,
            length_delimit, List.length_cons, List.length_nil]
          omega
        have hstep : zipFoldStep op (delimit qB ++ (delimit (bitEncode remA) ++
            (delimit (bitEncode remB) ++ (delimit (bitEncode (a :: as)) ++
              (delimit (Computability.encodeNat acc) ++ (delimit [true] ++
                (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outB))))))) =
            delimit qB ++ (delimit (bitEncode remA) ++ (delimit (bitEncode remB) ++
              (delimit (bitEncode as) ++ (delimit (Computability.encodeNat (opN q acc a)) ++
                (delimit [true] ++
                  (delimit ((List.replicate ftok (delimit tok)).flatten) ++ outB)))))) := by
          unfold zipFoldStep
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, hne_fuel, hne_row, Bool.not_false]
          rw [hrep, hrow_eq]
          simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
            List.nil_append, qB, hop, lenLeRaw_delimit, hacc'_len, decide_true]
        rw [hstep]
        have hih := ih (opN q acc a) (hlen q acc a) outB ftok (by simp at hftok; omega)
          k (by simp at hk; omega)
        rw [hih]
        have hksub : k - (as.length + 1) = k + 1 - ((a :: as).length + 1) := by
          simp only [List.length_cons]; omega
        have hfsub : ftok - (as.length + 1) = ftok + 1 - ((a :: as).length + 1) := by
          simp only [List.length_cons]; omega
        rw [hksub, hfsub]
        rfl

private lemma zipFoldStep_all_iterate {op : List Bool → List Bool} {opN : ℕ → ℕ → ℕ → ℕ}
    (hop : ∀ q acc a, op (delimit (Computability.encodeNat q) ++
        (delimit (Computability.encodeNat acc) ++ Computability.encodeNat a)) =
      Computability.encodeNat (opN q acc a))
    (hlen : ∀ q acc a, (Computability.encodeNat (opN q acc a)).length ≤
      (Computability.encodeNat q).length)
    (q : ℕ) (A : List (List ℕ)) (b : List ℕ)
    (hb : ∀ bi ∈ b, (Computability.encodeNat bi).length ≤ (Computability.encodeNat q).length)
    (outB : List Bool) (ftok : ℕ) (hftok : mapMatSteps A ≤ ftok)
    (k : ℕ) (hk : mapMatSteps A ≤ k) :
    let qB := Computability.encodeNat q
    let tok := mapMatFuelTok qB
    ∃ f' A' B',
      (zipFoldStep op)^[k] (delimit qB ++ (delimit (bitEncode A) ++ (delimit (bitEncode b) ++
          (delimit [] ++ (delimit [] ++ (delimit [false] ++
            (delimit ((List.replicate ftok (delimit tok)).flatten) ++ outB))))))) =
        delimit qB ++ (delimit A' ++ (delimit B' ++ (delimit [] ++ (delimit [] ++
          (delimit [false] ++ (delimit f' ++ (outB ++ bitEncode (zipFold opN q A b)))))))) := by
  intro qB tok
  induction A generalizing b outB ftok k with
  | nil =>
    have hnoop : ∀ f, zipFoldStep op (delimit qB ++ (delimit [] ++ (delimit (bitEncode b) ++
        (delimit [] ++ (delimit [] ++ (delimit [false] ++ (delimit f ++ outB))))))) =
        delimit qB ++ (delimit [] ++ (delimit (bitEncode b) ++
          (delimit [] ++ (delimit [] ++ (delimit [false] ++ (delimit f ++ outB)))))) := by
      intro f; unfold zipFoldStep
      by_cases hf : f.isEmpty <;> simp [fld_delimit, hf]
    refine ⟨(List.replicate ftok (delimit tok)).flatten, [], bitEncode b, ?_⟩
    simp only [zipFold, List.zipWith_nil_left, show bitEncode ([] : List ℕ) = [] from rfl,
      show bitEncode ([] : List (List ℕ)) = [] from rfl, List.append_nil]
    clear hftok hk
    induction k with
    | zero => rfl
    | succ k ihk =>
      rw [Function.iterate_succ_apply (zipFoldStep op) k, hnoop, ihk]
  | cons row rows ih =>
    cases b with
    | nil =>
      have hnoop : ∀ f, zipFoldStep op (delimit qB ++ (delimit (bitEncode (row :: rows)) ++
          (delimit [] ++ (delimit [] ++ (delimit [] ++ (delimit [false] ++
            (delimit f ++ outB))))))) =
          delimit qB ++ (delimit (bitEncode (row :: rows)) ++
            (delimit [] ++ (delimit [] ++ (delimit [] ++ (delimit [false] ++
              (delimit f ++ outB)))))) := by
        intro f; unfold zipFoldStep
        by_cases hf : f.isEmpty <;> simp [fld_delimit, hf]
      refine ⟨(List.replicate ftok (delimit tok)).flatten, bitEncode (row :: rows), [], ?_⟩
      simp only [zipFold, List.zipWith_nil_right, show bitEncode ([] : List ℕ) = [] from rfl,
        List.append_nil]
      clear hftok hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply (zipFoldStep op) k, hnoop, ihk]
    | cons bi bs =>
      have hsteps : mapMatSteps (row :: rows) = (row.length + 2) + mapMatSteps rows := rfl
      cases ftok with
      | zero => simp [hsteps] at hftok
      | succ ftok =>
        cases k with
        | zero => simp [hsteps] at hk
        | succ k =>
          have hiter_eq : (zipFoldStep op)^[k + 1] (delimit qB ++
              (delimit (bitEncode (row :: rows)) ++ (delimit (bitEncode (bi :: bs)) ++
                (delimit [] ++ (delimit [] ++ (delimit [false] ++
                  (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outB))))))) =
              (zipFoldStep op)^[k] (zipFoldStep op (delimit qB ++
                (delimit (bitEncode (row :: rows)) ++ (delimit (bitEncode (bi :: bs)) ++
                  (delimit [] ++ (delimit [] ++ (delimit [false] ++
                    (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outB)))))))) :=
            Function.iterate_succ_apply (zipFoldStep op) k _
          have hrep : (List.replicate (ftok + 1) (delimit tok)).flatten =
              delimit tok ++ (List.replicate ftok (delimit tok)).flatten := by
            simp [List.replicate_succ]
          have hA_eq : bitEncode (row :: rows) = delimit (bitEncode row) ++ bitEncode rows := rfl
          have hB_eq : bitEncode (bi :: bs) =
              delimit (Computability.encodeNat bi) ++ bitEncode bs :=
            rfl
          have hne_fuel : ((List.replicate (ftok + 1) (delimit tok)).flatten).isEmpty = false := by
            rw [hrep]; exact isEmpty_delimit_append _ _
          have hne_A : (bitEncode (row :: rows)).isEmpty = false := by
            rw [hA_eq]; exact isEmpty_delimit_append _ _
          have hne_B : (bitEncode (bi :: bs)).isEmpty = false := by
            rw [hB_eq]; exact isEmpty_delimit_append _ _
          have htok_len : [false, false, false, false].length ≤ tok.length := by
            simp [tok, mapMatFuelTok]
          have hstep : zipFoldStep op (delimit qB ++ (delimit (bitEncode (row :: rows)) ++
              (delimit (bitEncode (bi :: bs)) ++ (delimit [] ++ (delimit [] ++ (delimit [false] ++
                (delimit ((List.replicate (ftok + 1) (delimit tok)).flatten) ++ outB))))))) =
              delimit qB ++ (delimit (bitEncode rows) ++ (delimit (bitEncode bs) ++
                (delimit (bitEncode row) ++ (delimit (Computability.encodeNat bi) ++
                  (delimit [true] ++
                    (delimit ((List.replicate ftok (delimit tok)).flatten) ++ outB)))))) := by
            unfold zipFoldStep
            simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
              List.nil_append, hne_fuel, List.isEmpty_nil, Bool.not_true, List.headD_cons,
              hne_A, hne_B, Bool.not_false, Bool.and_self]
            rw [hrep, hA_eq, hB_eq]
            simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil,
              List.nil_append, lenLeRaw_delimit, htok_len, decide_true]
          have hbi_len : (Computability.encodeNat bi).length ≤ qB.length :=
            hb bi (List.mem_cons_self)
          obtain ⟨f', A', B', hih⟩ := ih bs (fun x hx => hb x (List.mem_cons_of_mem _ hx))
            (outB ++ delimit (Computability.encodeNat (row.foldl (opN q) bi)))
            (ftok - (row.length + 1)) (by omega) (k - (row.length + 1)) (by omega)
          refine ⟨f', A', B', ?_⟩
          rw [hiter_eq, hstep,
            zipFoldStep_row_iterate hop hlen q rows bs row bi hbi_len outB ftok
              (by omega) k (by omega),
            hih, List.append_assoc]
          rfl

private def zipFoldRaw (op : List Bool → List Bool) (x : List Bool) : List Bool :=
  let q := fld true false x
  let r1 := fld false true x
  let A := fld true false r1
  let b := fld false true r1
  let tok := delimitBody (delimit q) ++ [false, false, false, false]
  let fuel := replicateCopiesRaw (delimit (x ++ x) ++ delimit tok)
  let init := delimit q ++ (delimit A ++ (delimit b ++ (delimit [] ++
    (delimit [] ++ (delimit [false] ++ (delimit fuel ++ []))))))
  let out := (zipFoldStep op)^[3 * init.length + 1] init
  fld false true (fld false true (fld false true (fld false true
    (fld false true (fld false true (fld false true out))))))

private lemma polyZipFoldRaw {op : List Bool → List Bool} (hop : IsPolyTime op) :
    IsPolyTime (zipFoldRaw op) := by
  have hq := polyFld true false
  have hr1 := polyFld false true
  have hA := hr1.comp (polyFld true false)
  have hb := hr1.comp (polyFld false true)
  have htok := polyAppend ((hq.comp polyDelimit).comp polyDelimitBody)
    (polyConst [false, false, false, false])
  have hfuel := (polyPack2 (polyAppend polyId polyId) (htok.comp polyDelimit)).comp
    polyReplicateCopiesRaw
  have hinit := polyPack2 hq (polyPack2 hA (polyPack2 hb (polyPack2 (polyConst [])
    (polyPack2 (polyConst []) (polyPack2 (polyConst [false]) (polyPack2 hfuel (polyConst [])))))))
  have hiter := polyIterateRaw (polyZipFoldStep hop) 0 (fun s => by
    simpa using zipFoldStep_length op s)
  have hextract := ((((((polyFld false true).comp (polyFld false true)).comp
    (polyFld false true)).comp (polyFld false true)).comp (polyFld false true)).comp
    (polyFld false true)).comp (polyFld false true)
  have h := (hinit.comp hiter).comp hextract
  exact isPolyTime_congr h (fun x => by dsimp only [zipFoldRaw, Function.comp_apply, id_eq])

private lemma zipFoldRaw_encode {op : List Bool → List Bool} {opN : ℕ → ℕ → ℕ → ℕ}
    (hop : ∀ q acc a, op (delimit (Computability.encodeNat q) ++
        (delimit (Computability.encodeNat acc) ++ Computability.encodeNat a)) =
      Computability.encodeNat (opN q acc a))
    (hlen : ∀ q acc a, (Computability.encodeNat (opN q acc a)).length ≤
      (Computability.encodeNat q).length)
    (q : ℕ) (A : List (List ℕ)) (b : List ℕ)
    (hb : ∀ bi ∈ b, (Computability.encodeNat bi).length ≤ (Computability.encodeNat q).length) :
    zipFoldRaw op (delimit (Computability.encodeNat q) ++
        (delimit (bitEncode A) ++ bitEncode b)) =
      bitEncode (zipFold opN q A b) := by
  unfold zipFoldRaw
  set x := delimit (Computability.encodeNat q) ++ (delimit (bitEncode A) ++ bitEncode b)
  have hqx : fld true false x = Computability.encodeNat q := by simp [x, fld_delimit]
  have hr1x : fld false true x = delimit (bitEncode A) ++ bitEncode b := by simp [x, fld_delimit]
  have hAx : fld true false (fld false true x) = bitEncode A := by rw [hr1x]; simp [fld_delimit]
  have hbx : fld false true (fld false true x) = bitEncode b := by rw [hr1x]; simp [fld_delimit]
  dsimp only
  rw [hqx, hAx, hbx]
  set qB := Computability.encodeNat q
  set tok := mapMatFuelTok qB
  have hrep : replicateCopiesRaw (delimit (x ++ x) ++ delimit tok) =
      (List.replicate (x ++ x).length (delimit tok)).flatten := by
    simp [replicateCopiesRaw, undelimit_delimit, List.map_const']
  have htok_eq : delimitBody (delimit qB) ++ [false, false, false, false] = tok := rfl
  rw [htok_eq, hrep]
  have hftok : mapMatSteps A ≤ (x ++ x).length := by
    have h1 := mapMatSteps_le_bitEncode A
    have h2 : (bitEncode A).length ≤ x.length := by
      simp only [x, List.length_append, length_delimit]; omega
    simp only [List.length_append]; omega
  have hk : mapMatSteps A ≤ 3 * (delimit qB ++ (delimit (bitEncode A) ++ (delimit (bitEncode b) ++
      (delimit [] ++ (delimit [] ++ (delimit [false] ++
        (delimit ((List.replicate (x ++ x).length (delimit tok)).flatten) ++
          []))))))).length + 1 := by
    have h1 := mapMatSteps_le_bitEncode A
    simp only [List.length_append, length_delimit]; omega
  obtain ⟨f', A', B', heq⟩ := zipFoldStep_all_iterate hop hlen q A b hb []
    (x ++ x).length hftok _ hk
  rw [heq]
  simp [fld_delimit]

-- The uniform polynomial-time functions `f` (`binaryToSign`) and `g` (`signToBinary`).
private def clampB (q : ℕ) (b : List ℕ) : List ℕ :=
  b.map (fun bi => if bi < q then bi else 0)

private def binaryToSignAlg (d : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) :
    ℕ × ℕ × ℕ × List (List ℕ) × List ℕ :=
  let (q, n, m, A, b) := d
  let halfA := mapMat halfModQ q A
  (q, n, m, halfA, zipFold subModQ q halfA (clampB q b))

private def signToBinaryAlg (d : ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) :
    ℕ × ℕ × ℕ × List (List ℕ) × List ℕ :=
  let (q, n, m, A, b) := d
  (q, n, m, mapMat doubleModQ q A, zipFold addModQ q A (clampB q b))

-- Helper to clamp `b` in polynomial time via `mapMatRaw` on `[b]`!
private def clampModQ (q a : ℕ) : ℕ := if a < q then a else 0

private def clampModQRaw (x : List Bool) : List Bool :=
  let q := fld true false x
  let a := fld false true x
  if ltRaw (delimit a ++ q) then a else []

private lemma polyClampModQRaw : IsPolyTime clampModQRaw := by
  have hq := polyFld true false
  have ha := polyFld false true
  have h := polyIf ((polyPack2 ha hq).comp polyLtRaw) ha (polyConst [])
  exact (show _ = clampModQRaw by funext x; rfl) ▸ h

private lemma clampModQRaw_encodeNat (q a : ℕ) :
    clampModQRaw (delimit (Computability.encodeNat q) ++ Computability.encodeNat a) =
      Computability.encodeNat (clampModQ q a) := by
  unfold clampModQRaw clampModQ
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    ltRaw_encodeNat]
  by_cases h : a < q <;> simp [h, Computability.encodeNat, Computability.encodeNum]

private lemma clampModQ_length_le (q a : ℕ) :
    (Computability.encodeNat (clampModQ q a)).length ≤ (Computability.encodeNat q).length := by
  unfold clampModQ
  split_ifs with h
  · exact encodeNat_length_le_of_lt h
  · simp [Computability.encodeNat, Computability.encodeNum]

private lemma polyBinaryToSignAlg : IsPolyTime binaryToSignAlg := by
  let raw : List Bool → List Bool := fun x =>
    let q := fld true false x
    let r1 := fld false true x
    let n := fld true false r1
    let r2 := fld false true r1
    let m := fld true false r2
    let r3 := fld false true r2
    let A := fld true false r3
    let b := fld false true r3
    let halfA := mapMatRaw halfModQRaw (delimit q ++ A)
    let cb := fld true false (mapMatRaw clampModQRaw (delimit q ++ delimit b))
    let b' := zipFoldRaw subModQRaw (delimit q ++ (delimit halfA ++ cb))
    delimit q ++ (delimit n ++ (delimit m ++ (delimit halfA ++ b')))
  have hraw : IsPolyTime raw := by
    have hq := polyFld true false
    have hr1 := polyFld false true
    have hn := hr1.comp (polyFld true false)
    have hr2 := hr1.comp (polyFld false true)
    have hm := hr2.comp (polyFld true false)
    have hr3 := hr2.comp (polyFld false true)
    have hA := hr3.comp (polyFld true false)
    have hb := hr3.comp (polyFld false true)
    have hhalfA := (polyPack2 hq hA).comp (polyMapMatRaw polyHalfModQRaw)
    have hcb := ((polyPack2 hq (hb.comp polyDelimit)).comp
      (polyMapMatRaw polyClampModQRaw)).comp (polyFld true false)
    have hb' := (polyPack2 hq (polyPack2 hhalfA hcb)).comp (polyZipFoldRaw polySubModQRaw)
    have h := polyPack2 hq (polyPack2 hn (polyPack2 hm (polyPack2 hhalfA hb')))
    exact isPolyTime_congr h (fun x => by dsimp only [raw, Function.comp_apply])
  apply polyEncoded hraw
  rintro ⟨q, n, m, A, b⟩
  change raw (delimit (Computability.encodeNat q) ++ (delimit (Computability.encodeNat n) ++
    (delimit (Computability.encodeNat m) ++ (delimit (bitEncode A) ++ bitEncode b)))) = _
  have hcb_eq : fld true false (mapMatRaw clampModQRaw (delimit (Computability.encodeNat q) ++
      delimit (bitEncode b))) = bitEncode (clampB q b) := by
    have h1 : delimit (bitEncode b) = bitEncode ([b] : List (List ℕ)) := by
      change delimit (bitEncode b) = delimit (bitEncode b) ++ []
      simp
    rw [h1, mapMatRaw_encode clampModQRaw_encodeNat clampModQ_length_le q [b]]
    change fld true false (delimit (bitEncode (b.map (clampModQ q))) ++ []) = _
    rw [fld_delimit]
    simp only [↓reduceIte, Bool.false_eq_true, List.append_nil]
    rfl
  have hcb_len : ∀ bi ∈ clampB q b,
      (Computability.encodeNat bi).length ≤ (Computability.encodeNat q).length := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨a, _, rfl⟩
    exact clampModQ_length_le q a
  dsimp only [raw]
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    mapMatRaw_encode halfModQRaw_encodeNat halfModQ_length_le, hcb_eq,
    zipFoldRaw_encode subModQRaw_encodeNat subModQ_length_le _ _ _ hcb_len]
  rfl

private lemma polySignToBinaryAlg : IsPolyTime signToBinaryAlg := by
  let raw : List Bool → List Bool := fun x =>
    let q := fld true false x
    let r1 := fld false true x
    let n := fld true false r1
    let r2 := fld false true r1
    let m := fld true false r2
    let r3 := fld false true r2
    let A := fld true false r3
    let b := fld false true r3
    let dblA := mapMatRaw doubleModQRaw (delimit q ++ A)
    let cb := fld true false (mapMatRaw clampModQRaw (delimit q ++ delimit b))
    let b' := zipFoldRaw addModQRaw (delimit q ++ (delimit A ++ cb))
    delimit q ++ (delimit n ++ (delimit m ++ (delimit dblA ++ b')))
  have hraw : IsPolyTime raw := by
    have hq := polyFld true false
    have hr1 := polyFld false true
    have hn := hr1.comp (polyFld true false)
    have hr2 := hr1.comp (polyFld false true)
    have hm := hr2.comp (polyFld true false)
    have hr3 := hr2.comp (polyFld false true)
    have hA := hr3.comp (polyFld true false)
    have hb := hr3.comp (polyFld false true)
    have hdblA := (polyPack2 hq hA).comp (polyMapMatRaw polyDoubleModQRaw)
    have hcb := ((polyPack2 hq (hb.comp polyDelimit)).comp
      (polyMapMatRaw polyClampModQRaw)).comp (polyFld true false)
    have hb' := (polyPack2 hq (polyPack2 hA hcb)).comp (polyZipFoldRaw polyAddModQRaw)
    have h := polyPack2 hq (polyPack2 hn (polyPack2 hm (polyPack2 hdblA hb')))
    exact isPolyTime_congr h (fun x => by dsimp only [raw, Function.comp_apply])
  apply polyEncoded hraw
  rintro ⟨q, n, m, A, b⟩
  change raw (delimit (Computability.encodeNat q) ++ (delimit (Computability.encodeNat n) ++
    (delimit (Computability.encodeNat m) ++ (delimit (bitEncode A) ++ bitEncode b)))) = _
  have hcb_eq : fld true false (mapMatRaw clampModQRaw (delimit (Computability.encodeNat q) ++
      delimit (bitEncode b))) = bitEncode (clampB q b) := by
    have h1 : delimit (bitEncode b) = bitEncode ([b] : List (List ℕ)) := by
      change delimit (bitEncode b) = delimit (bitEncode b) ++ []
      simp
    rw [h1, mapMatRaw_encode clampModQRaw_encodeNat clampModQ_length_le q [b]]
    change fld true false (delimit (bitEncode (b.map (clampModQ q))) ++ []) = _
    rw [fld_delimit]
    simp only [↓reduceIte, Bool.false_eq_true, List.append_nil]
    rfl
  have hcb_len : ∀ bi ∈ clampB q b,
      (Computability.encodeNat bi).length ≤ (Computability.encodeNat q).length := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨a, _, rfl⟩
    exact clampModQ_length_le q a
  dsimp only [raw]
  simp only [fld_delimit, ↓reduceIte, Bool.false_eq_true, List.append_nil, List.nil_append,
    mapMatRaw_encode doubleModQRaw_encodeNat doubleModQ_length_le, hcb_eq,
    zipFoldRaw_encode addModQRaw_encodeNat addModQ_length_le _ _ _ hcb_len]
  rfl

-- Semantic correctness on `binarySignSampleData p`.
private lemma halfModQ_val {q : ℕ} [NeZero q] (hqodd : Odd q) (x : ZMod q) :
    halfModQ q x.val = ((2 : ZMod q)⁻¹ * x).val := by
  have hx : x.val < q := ZMod.val_lt x
  have hinv := inv_mul_two_eq_one hqodd
  unfold halfModQ
  simp only [hx, ↓reduceIte]
  split_ifs with hodd
  · have hlt : (x.val + q) / 2 < q := by omega
    have hmul : 2 * ((x.val + q) / 2) = x.val + q := by
      rcases hqodd with ⟨k, rfl⟩; omega
    have hcast : (((x.val + q) / 2 : ℕ) : ZMod q) = (2 : ZMod q)⁻¹ * x := by
      calc (((x.val + q) / 2 : ℕ) : ZMod q)
          = (2 : ZMod q)⁻¹ * ((2 : ZMod q) * (((x.val + q) / 2 : ℕ) : ZMod q)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = (2 : ZMod q)⁻¹ * (((2 * ((x.val + q) / 2) : ℕ) : ZMod q)) := by push_cast; rfl
        _ = (2 : ZMod q)⁻¹ * (((x.val + q : ℕ) : ZMod q)) := by rw [hmul]
        _ = (2 : ZMod q)⁻¹ * x := by simp
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  · have hlt : x.val / 2 < q := by omega
    have hmul : 2 * (x.val / 2) = x.val := by omega
    have hcast : ((x.val / 2 : ℕ) : ZMod q) = (2 : ZMod q)⁻¹ * x := by
      calc ((x.val / 2 : ℕ) : ZMod q)
          = (2 : ZMod q)⁻¹ * ((2 : ZMod q) * ((x.val / 2 : ℕ) : ZMod q)) := by
            rw [← mul_assoc, hinv, one_mul]
        _ = (2 : ZMod q)⁻¹ * (((2 * (x.val / 2) : ℕ) : ZMod q)) := by push_cast; rfl
        _ = (2 : ZMod q)⁻¹ * x := by rw [hmul, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma doubleModQ_val {q : ℕ} [NeZero q] (x : ZMod q) :
    doubleModQ q x.val = ((2 : ZMod q) * x).val := by
  have hx : x.val < q := ZMod.val_lt x
  unfold doubleModQ
  simp only [hx, ↓reduceIte]
  split_ifs with h2
  · have hcast : ((2 * x.val : ℕ) : ZMod q) = (2 : ZMod q) * x := by push_cast; simp
    rw [← hcast, ZMod.val_natCast_of_lt h2]
  · have hlt : 2 * x.val - q < q := by omega
    have hcast : ((2 * x.val - q : ℕ) : ZMod q) = (2 : ZMod q) * x := by
      rw [Nat.cast_sub (Nat.le_of_not_lt h2)]
      push_cast; simp
    rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma addModQ_val {q : ℕ} [NeZero q] (x y : ZMod q) :
    addModQ q x.val y.val = (x + y).val := by
  have hx : x.val < q := ZMod.val_lt x
  have hy : y.val < q := ZMod.val_lt y
  unfold addModQ
  simp only [hx, hy, and_self, ↓reduceIte]
  split_ifs with hs
  · have hcast : ((x.val + y.val : ℕ) : ZMod q) = x + y := by push_cast; simp
    rw [← hcast, ZMod.val_natCast_of_lt hs]
  · have hlt : x.val + y.val - q < q := by omega
    have hcast : ((x.val + y.val - q : ℕ) : ZMod q) = x + y := by
      rw [Nat.cast_sub (Nat.le_of_not_lt hs)]
      push_cast; simp
    rw [← hcast, ZMod.val_natCast_of_lt hlt]

private lemma subModQ_val {q : ℕ} [NeZero q] (x y : ZMod q) :
    subModQ q x.val y.val = (x - y).val := by
  have hx : x.val < q := ZMod.val_lt x
  have hy : y.val < q := ZMod.val_lt y
  unfold subModQ
  simp only [hx, hy, and_self, ↓reduceIte]
  split_ifs with hlt
  · have hlt' : x.val + q - y.val < q := by omega
    have hcast : ((x.val + q - y.val : ℕ) : ZMod q) = x - y := by
      rw [Nat.cast_sub (by omega)]
      push_cast; simp
    rw [← hcast, ZMod.val_natCast_of_lt hlt']
  · have hlt' : x.val - y.val < q := by omega
    have hcast : ((x.val - y.val : ℕ) : ZMod q) = x - y := by
      rw [Nat.cast_sub (Nat.le_of_not_lt hlt)]
      simp
    rw [← hcast, ZMod.val_natCast_of_lt hlt']

private lemma foldl_addModQ {q : ℕ} [NeZero q] (acc : ZMod q) (l : List (ZMod q)) :
    (l.map ZMod.val).foldl (addModQ q) acc.val = (acc + l.sum).val := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, addModQ_val, List.sum_cons, ih, add_assoc]

private lemma foldl_subModQ {q : ℕ} [NeZero q] (acc : ZMod q) (l : List (ZMod q)) :
    (l.map ZMod.val).foldl (subModQ q) acc.val = (acc - l.sum).val := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, subModQ_val, List.sum_cons, ih, sub_sub]

private lemma list_zipWith_ofFn {α β γ : Type*} {m : ℕ} (f : α → β → γ)
    (a : Fin m → α) (b : Fin m → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn fun i => f (a i) (b i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, ih]

private lemma binaryToSignAlg_correct {q n m : ℕ} [NeZero q] (hqodd : Odd q)
    (p : BinarySignSample q n m) :
    binaryToSignAlg (binarySignSampleData p) = binarySignSampleData (binaryToSign p) := by
  rcases p with ⟨A, b⟩
  simp only [binaryToSignAlg, binarySignSampleData, binaryToSign, Prod.mk.injEq, true_and]
  have hA : mapMat halfModQ q (List.ofFn fun i => List.ofFn fun j => (A i j).val) =
      List.ofFn fun i => List.ofFn fun j => (((2 : ZMod q)⁻¹ • A) i j).val := by
    simp only [mapMat, List.map_ofFn]
    congr 1; funext i
    simp only [Function.comp_apply, List.map_ofFn]
    congr 1; funext j
    simp only [Function.comp_apply, Matrix.smul_apply, smul_eq_mul, halfModQ_val hqodd]
  refine ⟨hA, ?_⟩
  rw [hA]
  have hcb : clampB q (List.ofFn fun i => (b i).val) = List.ofFn fun i => (b i).val := by
    simp only [clampB, List.map_ofFn]
    congr 1; funext i
    simp [ZMod.val_lt]
  rw [hcb]
  simp only [zipFold, list_zipWith_ofFn]
  congr 1; funext i
  have hrow : (List.ofFn fun j => (((2 : ZMod q)⁻¹ • A) i j).val) =
      (List.ofFn fun j => ((2 : ZMod q)⁻¹ • A) i j).map ZMod.val := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hrow, foldl_subModQ]
  congr 1
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_one, List.sum_ofFn]

private lemma signToBinaryAlg_correct {q n m : ℕ} [NeZero q]
    (p : BinarySignSample q n m) :
    signToBinaryAlg (binarySignSampleData p) = binarySignSampleData (signToBinary p) := by
  rcases p with ⟨A, b⟩
  simp only [signToBinaryAlg, binarySignSampleData, signToBinary, Prod.mk.injEq, true_and]
  have hA : mapMat doubleModQ q (List.ofFn fun i => List.ofFn fun j => (A i j).val) =
      List.ofFn fun i => List.ofFn fun j => (((2 : ZMod q) • A) i j).val := by
    simp only [mapMat, List.map_ofFn]
    congr 1; funext i
    simp only [Function.comp_apply, List.map_ofFn]
    congr 1; funext j
    simp only [Function.comp_apply, Matrix.smul_apply, smul_eq_mul, doubleModQ_val]
  refine ⟨hA, ?_⟩
  have hcb : clampB q (List.ofFn fun i => (b i).val) = List.ofFn fun i => (b i).val := by
    simp only [clampB, List.map_ofFn]
    congr 1; funext i
    simp [ZMod.val_lt]
  rw [hcb]
  simp only [zipFold, list_zipWith_ofFn]
  congr 1; funext i
  have hrow : (List.ofFn fun j => (A i j).val) =
      (List.ofFn fun j => A i j).map ZMod.val := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hrow, foldl_addModQ]
  congr 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, mul_one, List.sum_ofFn]

end PolyToolkit

/-- **Binary and sign secrets give equivalent LWE problems for odd moduli.**
For odd `q ≥ 3`, positive dimension `n` and sample count `m`, and any residue error law `χ`,
the maps `φ(A,b) = (2⁻¹ A, b - (2⁻¹ A)u)` and `ψ(A,b) = (2A, b + Au)`, where `u` is
the all-ones vector, send binary-secret LWE to sign-secret LWE and back, and preserve the
uniform public-sample law. The secrets become `2s - u` and `2⁻¹(s + u)`, respectively.
The coupling identities retain the same error vector, and composing any distinguisher with
the appropriate map preserves its advantage exactly, with independent uniform coins in any
finite nonempty coin type.

Both maps are computed by one pair of polynomial-time algorithms uniformly over all allowed
`q`, `n` and `m`. Their inputs and outputs are `(q,n,m,A,b)`, with residues represented by their
least nonnegative representatives, matrices by lists of rows and vectors by lists, using the
existing binary natural-number and self-delimiting product/list encodings. Time is polynomial
in the total encoded input length. Modulus, dimension, sample count and error law are unchanged;
no primality assumption is imposed.

Source: D. Micciancio, “On the Hardness of Learning With Errors with Binary Secrets”,
Theory of Computing 14(13):1–17, 2018, Lemmas 2.12–2.13 and the preceding remark,
https://doi.org/10.4086/toc.2018.v014a013. -/
theorem binaryAndSignSecretsEquivalent {q n m : ℕ} [NeZero q]
    (hq : 3 ≤ q) (hqodd : Odd q) (hn : 1 ≤ n) (hm : 1 ≤ m) (χ : PMF (ZMod q)) :
    let u : Fin n → ZMod q := fun _ => 1
    let σ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q) • s - u
    let τ : (Fin n → ZMod q) → (Fin n → ZMod q) := fun s => (2 : ZMod q)⁻¹ • (s + u)
    let μ₀₁ := modularSecrets q (binarySecrets n)
    let μsign := modularSecrets q (signSecrets n)
    let U := uniformOfFintype (BinarySignSample q n m)
    μ₀₁.map σ = μsign ∧
    μsign.map τ = μ₀₁ ∧
    (secretJoint (m := m) μ₀₁ χ).map (fun ω => (binaryToSign ω.1, σ ω.2)) =
      secretJoint (m := m) μsign χ ∧
    (secretJoint (m := m) μsign χ).map (fun ω => (signToBinary ω.1, τ ω.2)) =
      secretJoint (m := m) μ₀₁ χ ∧
    (secretLaw (m := m) μ₀₁ χ).map binaryToSign = secretLaw (m := m) μsign χ ∧
    (secretLaw (m := m) μsign χ).map signToBinary = secretLaw (m := m) μ₀₁ χ ∧
    U.map binaryToSign = U ∧
    U.map signToBinary = U ∧
    (∀ (A : Matrix (Fin m) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
      (e : Fin m → ZMod q),
      binaryToSign (A, A *ᵥ s + e) =
        ((2 : ZMod q)⁻¹ • A, ((2 : ZMod q)⁻¹ • A) *ᵥ σ s + e) ∧
      signToBinary (A, A *ᵥ s + e) =
        ((2 : ZMod q) • A, ((2 : ZMod q) • A) *ᵥ τ s + e)) ∧
    (∀ (S : Type) [Fintype S] [Nonempty S]
      (D : Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → S → Bool),
      secretAdvantage μ₀₁ χ
          (fun A b c => D (binaryToSign (A, b)).1 (binaryToSign (A, b)).2 c) =
        secretAdvantage μsign χ D ∧
      secretAdvantage μsign χ
          (fun A b c => D (signToBinary (A, b)).1 (signToBinary (A, b)).2 c) =
        secretAdvantage μ₀₁ χ D) ∧
    (∃ f g : (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ) →
        (ℕ × ℕ × ℕ × List (List ℕ) × List ℕ),
      IsPolyTime f ∧ IsPolyTime g ∧
      ∀ (q' n' m' : ℕ) [NeZero q'], 3 ≤ q' → Odd q' → 1 ≤ n' → 1 ≤ m' →
        ∀ p : BinarySignSample q' n' m',
          f (binarySignSampleData p) = binarySignSampleData (binaryToSign p) ∧
          g (binarySignSampleData p) = binarySignSampleData (signToBinary p)) := by
  have _ := hq; have _ := hn; have _ := hm
  refine ⟨modularSecrets_binary_map_sigma q n, modularSecrets_sign_map_tau hqodd,
    secretJoint_map_binaryToSign hqodd χ, secretJoint_map_signToBinary hqodd χ,
    secretLaw_map_binaryToSign hqodd χ, secretLaw_map_signToBinary hqodd χ,
    uniformOfFintype_map_bijective (binaryToSign_bijective hqodd),
    uniformOfFintype_map_bijective (signToBinary_bijective hqodd),
    fun A s e => ⟨coupling_binaryToSign hqodd A s e, coupling_signToBinary hqodd A s e⟩,
    fun S _ _ D => ⟨secretAdvantage_binaryToSign hqodd χ S D,
      secretAdvantage_signToBinary hqodd χ S D⟩,
    ⟨binaryToSignAlg, signToBinaryAlg, polyBinaryToSignAlg, polySignToBinaryAlg,
      fun _ _ _ _ _ hqodd' _ _ p =>
        ⟨binaryToSignAlg_correct hqodd' p, signToBinaryAlg_correct p⟩⟩⟩

end Cslib.Crypto.PublicKey.Assumptions.RestrictedSecret

end
