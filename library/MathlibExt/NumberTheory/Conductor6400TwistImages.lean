/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Conductor6400
open Matrix
public abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)
public abbrev GroupAt (n : ℕ) := (Mat n)ˣ
private def mat (n a b c d : ℕ) : Mat n := !![a,b;c,d]
private def unit {n : ℕ} (x y : Mat n) (e : x * y = 1 ∧ y * x = 1) : GroupAt n := ⟨x, y, e.1, e.2⟩
private def grp {G : Type*} [Group G] {m : ℕ} (a : Fin m → G) := Subgroup.closure (Set.range a)
private def word {G : Type*} [Group G] {m : ℕ} (gs : Fin m → G) (w : List (Fin m)) :=
    (w.map gs).prod
private lemma wordMem {G : Type*} [Group G] {m : ℕ} (gs : Fin m → G) (w : List
    (Fin m)) : word gs w∈grp gs := by
  induction w with
  | nil => exact (grp gs).one_mem
  | cons i w h => exact (grp gs).mul_mem (Subgroup.subset_closure ⟨i,rfl⟩) h
/-- One coset-enumeration step in a finite group `G`, with `t` representatives `rep i`, `t ≠ 0`.
Suppose every `b i` and every `rep i` is a word in the `a j` (`B`, `T`), `rep i * a j` is the
word `carry i j` in the `b`s times `rep (next i j)` (`step`), `rep 0 = 1` (`zero`), and the
homomorphism `π` kills every `b i` (`ki`) and is injective on the representatives (`distinct`).
If the `b i` generate a subgroup of order `c` (`size`), then the `a j` generate one of order
`c * t`. By default `decide +kernel` proves the six hypotheses after the data. -/
private lemma stage {G D : Type*} [Group G] [Finite G] [Group D] {m n t c : ℕ} [NeZero t]
    {a : Fin m → G} {b : Fin n → G} (size : Nat.card (grp b) = c) (rep : Fin t → G) (π : G →* D)
    (bw : Fin n → List (Fin m)) (tw : Fin t → List (Fin m))
    (next : Fin t → Fin m → Fin t) (carry : Fin t → Fin m → List (Fin n))
    (B : ∀ i, b i = word a (bw i) := by decide +kernel)
    (T : ∀ i, rep i = word a (tw i) := by decide +kernel)
    (step : ∀ i j, rep i * a j = word b (carry i j) * rep (next i j) := by decide +kernel)
    (zero : rep 0 = 1 := by decide +kernel) (ki : ∀ i, π (b i) = 1 := by decide +kernel)
    (distinct : ∀ i j, π (rep i) = π (rep j) → i = j := by decide +kernel) :
    Nat.card (grp a) = c * t := by
  have sub : grp b≤grp a := by
    apply (Subgroup.closure_le (grp a)).mpr; rintro _ ⟨i,rfl⟩
    exact (B i).symm ▸ wordMem a (bw i)
  have tr (i : Fin t) : rep i∈grp a := (T i).symm ▸ wordMem a (tw i)
  have ker : grp b≤π.ker := by apply (Subgroup.closure_le π.ker).mpr; rintro _ ⟨i,rfl⟩; exact ki i
  let f (z : grp b × Fin t) : grp a := ⟨z.1.val*rep z.2,(grp a).mul_mem (sub z.1.prop) (tr _)⟩
  have inj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h; have e : x.val*rep i=y.val*rep j := congrArg Subtype.val h
    have d := congrArg π e; have hx : π x.val=1 := ker x.prop; have hy : π y.val=1 := ker y.prop
    rw [map_mul,map_mul,hx,hy,one_mul,one_mul] at d; obtain rfl := distinct _ _ d
    exact Prod.ext (Subtype.ext (mul_right_cancel e)) rfl
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have h : x∈Submonoid.closure (Set.range a) := Subgroup.closure_toSubmonoid_of_finite
      (s:=Set.range a) ▸ hx
    suffices k : ∃ y : grp b,∃ i : Fin t,x=y.val*rep i by
      obtain ⟨y,i,eq⟩ := k; exact ⟨(y,i),Subtype.ext eq.symm⟩
    clear hx
    induction h using Submonoid.closure_induction_right with
    | one => exact ⟨1,0,by simp [zero]⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨k,i,rfl⟩ := ih
      exact ⟨⟨k.val*word b (carry i j),(grp b).mul_mem k.prop (wordMem b (carry i j))⟩,next i j,
        by
          change (k.val*rep i)*a j=(k.val*word b (carry i j))*rep (next i j)
          rw [mul_assoc,step,←mul_assoc]⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),Nat.card_prod,Nat.card_fin,size]
private lemma emp {G : Type*} [Group G] (a : Fin 0 → G) : Nat.card (grp a) = 1 := by
  have e : grp a=⊥ := by simp [grp,Set.range_eq_empty]
  rw [e]; simp
/-- Reduction between the matrix groups, from modulus n to a divisor d of n. -/
public def reduce {n d : ℕ} (h : d ∣ n) : GroupAt n →* GroupAt d :=
  Units.map ((ZMod.castHom h (ZMod d)).mapMatrix (m:=Fin 2)).toMonoidHom

private def eLift {n : ℕ} [NeZero n] (b : ZMod 2) (c : ZMod n) : ZMod (n*2) :=
    ((b.val+2*c.val:ℕ):ZMod (n*2))
private def hi {n : ℕ} [NeZero n] (x : ZMod (n * 2)) : ZMod n := (x.val / 2:ℕ)
private def lo (n : ℕ) : ZMod (n*2)→+*ZMod 2 := ZMod.castHom (dvd_mul_left _ _) _
private lemma loVal {n : ℕ} [NeZero n] (x : ZMod (n * 2)) : lo n x = (x.val:ZMod 2) := by
  rw [←map_natCast (lo n) x.val,ZMod.natCast_zmod_val]
private lemma bits {n : ℕ} [NeZero n] (b : ZMod 2) (c : ZMod n) : lo n (eLift b c)=b ∧ hi
    (eLift b c)=c := by
  have hb := b.val_lt; have hc := c.val_lt; have lt : b.val+2*c.val<n*2 := by omega
  constructor
  · unfold eLift; rw [map_natCast]; push_cast
    rw [show (2:ZMod 2)=0 by decide,zero_mul,add_zero,ZMod.natCast_zmod_val]
  · unfold hi eLift
    rw [ZMod.val_natCast_of_lt lt,show (b.val+2*c.val)/2=c.val by omega,ZMod.natCast_zmod_val]
private lemma join {n : ℕ} [NeZero n] (a : ZMod (n * 2)) : eLift (lo n a) (hi a) = a := by
  have lt := a.val_lt; have l : a.val/2<n := by omega
  unfold eLift hi
  rw [loVal,ZMod.val_natCast,ZMod.val_natCast_of_lt l,Nat.mod_add_div,ZMod.natCast_zmod_val]
private lemma ambient2 (k : ℕ) : Nat.card (GroupAt (2^k*2))=6*(2^k)^4 := by
  let n := 2^k; have nz : NeZero n := ⟨pow_ne_zero _ (by decide)⟩
  let lower := reduce (n:=n*2) (d:=2) (dvd_mul_left _ _)
  let raised (b : GroupAt 2) (c : Mat n) : Mat (n*2) := fun i j => eLift (b.val i j) (c i j)
  have low (b : GroupAt 2) (c : Mat n) : (raised b c).map (lo n)=b.val := by
    ext i j; exact (bits ..).1
  have invert (b : GroupAt 2) (c : Mat n) : IsUnit (raised b c) := by
    rw [Matrix.isUnit_iff_isUnit_det]; let x := (raised b c).det
    have good : lo n x≠0 := by
      have q := (Matrix.isUnit_iff_isUnit_det _).mp b.isUnit
      have q' : (lo n) x=b.val.det := by rw [←low b c]; exact (RingHom.map_det ..)
      rw [q']; exact isUnit_iff_ne_zero.mp q
    have nd : ¬2∣x.val := fun d => good ((loVal x).trans ((ZMod.natCast_eq_zero_iff ..).mpr d))
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr nd).symm.pow_right (k+1)
    change IsUnit x; rw [←ZMod.natCast_zmod_val x]
    exact (ZMod.isUnit_iff_coprime ..).mpr (by simpa only [pow_succ] using cop)
  let e : (GroupAt 2 × Mat n) ≃ GroupAt (n*2) := {
    toFun := fun ⟨b,c⟩ => (invert b c).unit
    invFun := fun a => (lower a,fun i j => hi (a.val i j))
    left_inv := by
      rintro ⟨b,c⟩; apply Prod.ext
      · apply Units.ext; ext i j; change lo n ((invert b c).unit.val i j)=_
        rw [IsUnit.unit_spec]; exact (bits ..).1
      · ext i j; change hi ((invert b c).unit.val i j)=_; rw [IsUnit.unit_spec]; exact (bits ..).2
    right_inv := by intro a; apply Units.ext; ext i j; rw [IsUnit.unit_spec]; exact join _ }
  have small : Nat.card (GroupAt 2)=6 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [←Nat.card_congr e,Nat.card_prod,small,Nat.card_eq_fintype_card (α:=Mat n)]
  change 6*Fintype.card (Fin 2→Fin 2→ZMod n)=6*n^4
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul]

public abbrev V2 (n : ℕ) := ZMod n × ZMod n
private def act {n : ℕ} (v : V2 n) (M : GroupAt n) : V2 n :=
  (v.1*M.val 0 0+v.2*M.val 1 0,v.1*M.val 0 1+v.2*M.val 1 1)
private lemma actOne {n : ℕ} (v : V2 n) : act v 1=v := by ext <;> simp [act]
private lemma actMul {n : ℕ} (v : V2 n) (M N : GroupAt n) : act v (M*N)=act (act v M) N := by
  ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
/-- The orbit of a coordinate pair (torsion for `n ≠ 0`) under the right action. -/
public def orbit {n : ℕ} (H : Subgroup (GroupAt n)) (v : V2 n) := Set.range (fun a : H => act
    v a.val)
private lemma orbitCert {n m t : ℕ} [NeZero n] [NeZero t] (gs : Fin m → GroupAt n)
    (v : Fin t → V2 n) (w : Fin t → List (Fin m)) (next : Fin t → Fin m → Fin t)
    (reach : ∀ i, act (v 0) (word gs (w i)) = v i) (step : ∀ i j, act (v i) (gs j) = v (next i j)) :
    orbit (grp gs) (v 0)=Set.range v := by
  ext x; constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩; change ∃ i,v i=act (v 0) a
    have mem : a∈Submonoid.closure (Set.range gs) := Subgroup.closure_toSubmonoid_of_finite
      (s:=Set.range gs) ▸ ha
    clear ha; induction mem using Submonoid.closure_induction_right with
    | one => exact ⟨0,(actOne _).symm⟩
    | mul_right a _ b h ih => obtain ⟨j,rfl⟩ := h; obtain ⟨i,e⟩ := ih
                              exact ⟨next i j,by rw [actMul,←e,step]⟩
  · rintro ⟨i,rfl⟩; exact ⟨⟨word gs (w i),wordMem gs _⟩,reach i⟩
/-- A point of exact order n for n=2^k with k≥1. -/
public abbrev primitive {n : ℕ} [NeZero n] (v : V2 n) := v.1.val%2=1 ∨ v.2.val%2=1
public abbrev Entries := ℕ × ℕ × ℕ × ℕ
private def readMat (n : ℕ) (a : Entries) := mat n a.1 a.2.1 a.2.2.1 a.2.2.2
/-- The subgroup generated by the specified invertible matrices at the modulus n. -/
public def generated (n : ℕ) (spec : List Entries) : Subgroup (GroupAt n) :=
  Subgroup.closure {u | u.val ∈ spec.map (readMat n)}
private lemma bridge {n m : ℕ} (spec : List Entries) (gs : Fin m → GroupAt n)
    (h : List.ofFn (fun i => (gs i).val) = spec.map (readMat n)) : grp gs = generated n spec := by
  unfold grp generated; congr 1; ext u; rw [←h]
  simp only [List.mem_ofFn,Set.mem_ofPred_eq,Set.mem_range]
  exact ⟨fun ⟨i,e⟩ => ⟨i,congrArg Units.val e⟩,fun ⟨i,e⟩ => ⟨i,Units.ext e⟩⟩
private lemma subgroup_in {G : Type*} [Group G] {m n : ℕ} (gs : Fin m → G) (ks : Fin n → G)
    (w : Fin n → List (Fin m)) (h : ∀ i, ks i = word gs (w i)) : grp ks ≤ grp gs := by
  apply (Subgroup.closure_le _).mpr; rintro _ ⟨i,rfl⟩; exact (h i).symm ▸ wordMem gs (w i)
/-- The lists `s` and `t` generate the same group modulo `n` if tuples `gs` and `ks` of the same
length generate the two groups (`hs`, `ht`) and the same words `w` write `gs` in terms of `ks` (`h`)
and `ks` in terms of `gs` (`h'`). -/
private lemma generated_eq {n m : ℕ} {s t : List Entries} {gs ks : Fin m → GroupAt n}
    (hs : grp gs = generated n s) (ht : grp ks = generated n t) (w : Fin m → List (Fin m))
    (h : ∀ i, gs i = word ks (w i) := by decide +kernel)
    (h' : ∀ i, ks i = word gs (w i) := by decide +kernel) : generated n s = generated n t := by
  rw [←hs,←ht]; exact le_antisymm (subgroup_in ks gs w h) (subgroup_in gs ks w h')
/-- For `n = 2 ^ k * 2` (`hn`), a subgroup of order `c` (`size`) of the matrix group modulo `n` has
index `i` if `i * c` is the order `6 * (2 ^ k) ^ 4` of the whole group (`e`). -/
private lemma index_of_card {n c i : ℕ} (k : ℕ) (hn : 2 ^ k * 2 = n) {H : Subgroup (GroupAt n)}
    (size : Nat.card H = c) (e : i * c = 6 * (2 ^ k) ^ 4) : H.index = i := by
  subst hn size
  have h := H.index_mul_card; rw [ambient2,←e] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h
/-- The integral generators, reduced at the chosen level. -/
@[expose] public def a6400 : List Entries :=
  [(10, 21, 3, 13), (15, 1, 27, 2), (7, 7, 0, 1)]
-- The words for the coset representatives, their multiplication tables and the empty carries that
-- several levels share. Level 32 also reuses some of the level-16 words and tables.
private def cosetWords6 : Fin 6 → List (Fin 3) :=
  ![[], [0], [1], [2], [0, 2], [1, 2]]
private def cosetNext6 : Fin 6 → Fin 3 → Fin 6 :=
  ![![1, 2, 3], ![2, 0, 4], ![0, 1, 5], ![5, 4, 0], ![3, 5, 1], ![4, 3, 2]]
private def cosetWords8 : Fin 8 → List (Fin 3) :=
  ![[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]]
private def cosetNext8 : Fin 8 → Fin 3 → Fin 8 :=
  ![![1, 2, 3], ![0, 4, 5], ![4, 0, 6], ![5, 6, 0], ![2, 1, 7], ![3, 7, 1], ![7, 3, 2], ![6, 5,
    4]]
private def cosetCarry8 : Fin 8 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []],
    ![[], [], []], ![[], [], []]]
private def a6400L2M0 : GroupAt 2 :=
  unit (mat 2 0 1 1 1) (mat 2 1 1 1 0) (by decide +kernel)
private def a6400L2M1 : GroupAt 2 :=
  unit (mat 2 1 1 1 0) (mat 2 0 1 1 1) (by decide +kernel)
private def a6400L2M2 : GroupAt 2 :=
  unit (mat 2 1 1 0 1) (mat 2 1 1 0 1) (by decide +kernel)
private def a6400L2S0 : Fin 3 → GroupAt 2 :=
  ![a6400L2M0, a6400L2M1, a6400L2M2]
private def a6400L2M3 : GroupAt 2 :=
  unit (mat 2 1 0 0 1) (mat 2 1 0 0 1) (by decide +kernel)
private def a6400L2M4 : GroupAt 2 :=
  unit (mat 2 0 1 1 0) (mat 2 0 1 1 0) (by decide +kernel)
private def a6400L2M5 : GroupAt 2 :=
  unit (mat 2 1 0 1 1) (mat 2 1 0 1 1) (by decide +kernel)
private def a6400L2S0R : Fin 6 → GroupAt 2 :=
  ![a6400L2M3, a6400L2M0, a6400L2M1, a6400L2M2, a6400L2M4, a6400L2M5]
private def a6400L2S0C : Fin 6 → Fin 3 → List (Fin 0) :=
  ![![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []], ![[], [], []]]
private lemma a6400L2S0Size : Nat.card (grp a6400L2S0)=6 :=
  stage (emp Fin.elim0) a6400L2S0R (reduce (d:=2) (by decide))
    Fin.elim0 cosetWords6 cosetNext6 a6400L2S0C
private lemma a6400L2Bridge : grp a6400L2S0=generated 2 a6400 := bridge a6400 a6400L2S0
    (by decide +kernel)
private lemma a6400L2Size : Nat.card (generated 2 a6400)=6 := a6400L2Bridge ▸ a6400L2S0Size
private lemma a6400L2Index : (generated 2 a6400).index=1 :=
  index_of_card 0 rfl a6400L2Size (by norm_num)
private def a6400L4M0 : GroupAt 4 :=
  unit (mat 4 2 1 3 1) (mat 4 3 1 3 2) (by decide +kernel)
private def a6400L4M1 : GroupAt 4 :=
  unit (mat 4 3 1 3 2) (mat 4 2 1 3 1) (by decide +kernel)
private def a6400L4M2 : GroupAt 4 :=
  unit (mat 4 3 3 0 1) (mat 4 3 3 0 1) (by decide +kernel)
private def a6400L4S0 : Fin 3 → GroupAt 4 :=
  ![a6400L4M0, a6400L4M1, a6400L4M2]
private def a6400L4M3 : GroupAt 4 :=
  unit (mat 4 3 2 2 1) (mat 4 3 2 2 1) (by decide +kernel)
private def a6400L4M4 : GroupAt 4 :=
  unit (mat 4 3 0 0 3) (mat 4 3 0 0 3) (by decide +kernel)
private def a6400L4S1 : Fin 2 → GroupAt 4 :=
  ![a6400L4M3, a6400L4M4]
private def a6400L4M5 : GroupAt 4 :=
  unit (mat 4 1 0 0 1) (mat 4 1 0 0 1) (by decide +kernel)
private def a6400L4M6 : GroupAt 4 :=
  unit (mat 4 1 2 2 3) (mat 4 1 2 2 3) (by decide +kernel)
private def a6400L4S1R : Fin 4 → GroupAt 4 :=
  ![a6400L4M5, a6400L4M3, a6400L4M4, a6400L4M6]
private def a6400L4S1T : Fin 4 → List (Fin 2) :=
  ![[], [0], [1], [0, 1]]
private def a6400L4S1N : Fin 4 → Fin 2 → Fin 4 :=
  ![![1, 2], ![0, 3], ![3, 0], ![2, 1]]
private def a6400L4S1C : Fin 4 → Fin 2 → List (Fin 0) :=
  ![![[], []], ![[], []], ![[], []], ![[], []]]
private lemma a6400L4S1Size : Nat.card (grp a6400L4S1)=4 :=
  stage (emp Fin.elim0) a6400L4S1R (reduce (d:=4) (by decide))
    Fin.elim0 a6400L4S1T a6400L4S1N a6400L4S1C
private def a6400L4M7 : GroupAt 4 :=
  unit (mat 4 2 3 1 2) (mat 4 2 1 3 2) (by decide +kernel)
private def a6400L4M8 : GroupAt 4 :=
  unit (mat 4 1 2 1 3) (mat 4 3 2 3 1) (by decide +kernel)
private def a6400L4S0R : Fin 6 → GroupAt 4 :=
  ![a6400L4M5, a6400L4M0, a6400L4M1, a6400L4M2, a6400L4M7, a6400L4M8]
private def a6400L4S0B : Fin 2 → List (Fin 3) :=
  ![[0, 0, 0], [0, 2, 0, 2]]
private def a6400L4S0C : Fin 6 → Fin 3 → List (Fin 2) :=
  ![![[], [], []], ![[0], [], []], ![[], [0], []], ![[1], [1], []], ![[1], [0, 1], []], ![[0,
    1], [1], []]]
private lemma a6400L4S0Size : Nat.card (grp a6400L4S0)=24 :=
  stage a6400L4S1Size a6400L4S0R (reduce (d:=2) (by decide))
    a6400L4S0B cosetWords6 cosetNext6 a6400L4S0C
private lemma a6400L4Bridge : grp a6400L4S0=generated 4 a6400 := bridge a6400 a6400L4S0
    (by decide +kernel)
private lemma a6400L4Size : Nat.card (generated 4 a6400)=24 := a6400L4Bridge ▸ a6400L4S0Size
private lemma a6400L4Index : (generated 4 a6400).index=4 :=
  index_of_card 1 rfl a6400L4Size (by norm_num)
private def a6400L8M0 : GroupAt 8 :=
  unit (mat 8 2 5 3 5) (mat 8 7 1 7 6) (by decide +kernel)
private def a6400L8M1 : GroupAt 8 :=
  unit (mat 8 7 1 3 2) (mat 8 6 5 7 5) (by decide +kernel)
private def a6400L8M2 : GroupAt 8 :=
  unit (mat 8 7 7 0 1) (mat 8 7 7 0 1) (by decide +kernel)
private def a6400L8S0 : Fin 3 → GroupAt 8 :=
  ![a6400L8M0, a6400L8M1, a6400L8M2]
private def a6400L8M3 : GroupAt 8 :=
  unit (mat 8 5 4 4 5) (mat 8 5 4 4 5) (by decide +kernel)
private def a6400L8M4 : GroupAt 8 :=
  unit (mat 8 1 0 4 1) (mat 8 1 0 4 1) (by decide +kernel)
private def a6400L8M5 : GroupAt 8 :=
  unit (mat 8 7 6 2 1) (mat 8 3 6 2 5) (by decide +kernel)
private def a6400L8M6 : GroupAt 8 :=
  unit (mat 8 3 0 0 3) (mat 8 3 0 0 3) (by decide +kernel)
private def a6400L8S1 : Fin 4 → GroupAt 8 :=
  ![a6400L8M3, a6400L8M4, a6400L8M5, a6400L8M6]
private def a6400L8M7 : GroupAt 8 :=
  unit (mat 8 5 0 0 5) (mat 8 5 0 0 5) (by decide +kernel)
private def a6400L8S2 : Fin 3 → GroupAt 8 :=
  ![a6400L8M3, a6400L8M4, a6400L8M7]
private def a6400L8M8 : GroupAt 8 :=
  unit (mat 8 1 0 0 1) (mat 8 1 0 0 1) (by decide +kernel)
private def a6400L8M9 : GroupAt 8 :=
  unit (mat 8 5 4 0 5) (mat 8 5 4 0 5) (by decide +kernel)
private def a6400L8M10 : GroupAt 8 :=
  unit (mat 8 1 4 4 1) (mat 8 1 4 4 1) (by decide +kernel)
private def a6400L8M11 : GroupAt 8 :=
  unit (mat 8 5 0 4 5) (mat 8 5 0 4 5) (by decide +kernel)
private def a6400L8M12 : GroupAt 8 :=
  unit (mat 8 1 4 0 1) (mat 8 1 4 0 1) (by decide +kernel)
private def a6400L8S2R : Fin 8 → GroupAt 8 :=
  ![a6400L8M8, a6400L8M3, a6400L8M4, a6400L8M7, a6400L8M9, a6400L8M10, a6400L8M11, a6400L8M12]
private lemma a6400L8S2Size : Nat.card (grp a6400L8S2)=8 :=
  stage (emp Fin.elim0) a6400L8S2R (reduce (d:=8) (by decide))
    Fin.elim0 cosetWords8 cosetNext8 cosetCarry8
private def a6400L8M13 : GroupAt 8 :=
  unit (mat 8 5 2 6 3) (mat 8 1 2 6 7) (by decide +kernel)
private def a6400L8S1R : Fin 4 → GroupAt 8 :=
  ![a6400L8M8, a6400L8M5, a6400L8M6, a6400L8M13]
private def a6400L8S1B : Fin 3 → List (Fin 4) :=
  ![[0], [1], [2, 2]]
private def a6400L8S1T : Fin 4 → List (Fin 4) :=
  ![[], [2], [3], [2, 3]]
private def a6400L8S1N : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 0, 1, 2], ![1, 1, 0, 3], ![2, 2, 3, 0], ![3, 3, 2, 1]]
private def a6400L8S1C : Fin 4 → Fin 4 → List (Fin 3) :=
  ![![[0], [1], [], []], ![[0], [1], [2], []], ![[0], [1], [], []], ![[0], [1], [2], []]]
private lemma a6400L8S1Size : Nat.card (grp a6400L8S1)=32 :=
  stage a6400L8S2Size a6400L8S1R (reduce (d:=4) (by decide))
    a6400L8S1B a6400L8S1T a6400L8S1N a6400L8S1C
private def a6400L8M14 : GroupAt 8 :=
  unit (mat 8 6 3 5 2) (mat 8 2 1 7 6) (by decide +kernel)
private def a6400L8M15 : GroupAt 8 :=
  unit (mat 8 1 2 5 7) (mat 8 3 6 7 5) (by decide +kernel)
private def a6400L8S0R : Fin 6 → GroupAt 8 :=
  ![a6400L8M8, a6400L8M0, a6400L8M1, a6400L8M2, a6400L8M14, a6400L8M15]
private def a6400L8S0B : Fin 4 → List (Fin 3) :=
  ![[0, 1], [1, 0], [0, 0, 0], [0, 2, 0, 2]]
private def a6400L8S0C : Fin 6 → Fin 3 → List (Fin 4) :=
  ![![[], [], []], ![[1, 2], [0], []], ![[1], [0, 2], []], ![[1, 3], [0, 3], []], ![[3], [0, 2,
    2, 2, 3], []], ![[1, 2, 2, 2, 3], [3], []]]
private lemma a6400L8S0Size : Nat.card (grp a6400L8S0)=192 :=
  stage a6400L8S1Size a6400L8S0R (reduce (d:=2) (by decide))
    a6400L8S0B cosetWords6 cosetNext6 a6400L8S0C
private lemma a6400L8Bridge : grp a6400L8S0=generated 8 a6400 := bridge a6400 a6400L8S0
    (by decide +kernel)
private lemma a6400L8Size : Nat.card (generated 8 a6400)=192 := a6400L8Bridge ▸ a6400L8S0Size
private lemma a6400L8Index : (generated 8 a6400).index=8 :=
  index_of_card 2 rfl a6400L8Size (by norm_num)
private def a6400L16M0 : GroupAt 16 :=
  unit (mat 16 10 5 3 13) (mat 16 15 9 15 14) (by decide +kernel)
private def a6400L16M1 : GroupAt 16 :=
  unit (mat 16 15 1 11 2) (mat 16 6 5 7 5) (by decide +kernel)
private def a6400L16M2 : GroupAt 16 :=
  unit (mat 16 7 7 0 1) (mat 16 7 15 0 1) (by decide +kernel)
private def a6400L16S0 : Fin 3 → GroupAt 16 :=
  ![a6400L16M0, a6400L16M1, a6400L16M2]
private def a6400L16M3 : GroupAt 16 :=
  unit (mat 16 13 4 12 13) (mat 16 5 12 4 5) (by decide +kernel)
private def a6400L16M4 : GroupAt 16 :=
  unit (mat 16 9 8 4 1) (mat 16 9 8 12 1) (by decide +kernel)
private def a6400L16M5 : GroupAt 16 :=
  unit (mat 16 1 8 0 1) (mat 16 1 8 0 1) (by decide +kernel)
private def a6400L16M6 : GroupAt 16 :=
  unit (mat 16 7 6 10 1) (mat 16 3 14 2 5) (by decide +kernel)
private def a6400L16M7 : GroupAt 16 :=
  unit (mat 16 11 8 8 11) (mat 16 3 8 8 3) (by decide +kernel)
private def a6400L16S1 : Fin 5 → GroupAt 16 :=
  ![a6400L16M3, a6400L16M4, a6400L16M5, a6400L16M6, a6400L16M7]
private def a6400L16M8 : GroupAt 16 :=
  unit (mat 16 13 0 0 13) (mat 16 5 0 0 5) (by decide +kernel)
private def a6400L16S2 : Fin 4 → GroupAt 16 :=
  ![a6400L16M3, a6400L16M4, a6400L16M5, a6400L16M8]
private def a6400L16M9 : GroupAt 16 :=
  unit (mat 16 9 8 8 9) (mat 16 9 8 8 9) (by decide +kernel)
private def a6400L16M10 : GroupAt 16 :=
  unit (mat 16 1 0 8 1) (mat 16 1 0 8 1) (by decide +kernel)
private def a6400L16S3 : Fin 3 → GroupAt 16 :=
  ![a6400L16M5, a6400L16M9, a6400L16M10]
private def a6400L16M11 : GroupAt 16 :=
  unit (mat 16 1 0 0 1) (mat 16 1 0 0 1) (by decide +kernel)
private def a6400L16M12 : GroupAt 16 :=
  unit (mat 16 9 0 8 9) (mat 16 9 0 8 9) (by decide +kernel)
private def a6400L16M13 : GroupAt 16 :=
  unit (mat 16 1 8 8 1) (mat 16 1 8 8 1) (by decide +kernel)
private def a6400L16M14 : GroupAt 16 :=
  unit (mat 16 9 8 0 9) (mat 16 9 8 0 9) (by decide +kernel)
private def a6400L16M15 : GroupAt 16 :=
  unit (mat 16 9 0 0 9) (mat 16 9 0 0 9) (by decide +kernel)
private def a6400L16S3R : Fin 8 → GroupAt 16 :=
  ![a6400L16M11, a6400L16M5, a6400L16M9, a6400L16M10, a6400L16M12, a6400L16M13, a6400L16M14,
    a6400L16M15]
private lemma a6400L16S3Size : Nat.card (grp a6400L16S3)=8 :=
  stage (emp Fin.elim0) a6400L16S3R (reduce (d:=16) (by decide))
    Fin.elim0 cosetWords8 cosetNext8 cosetCarry8
private def a6400L16M16 : GroupAt 16 :=
  unit (mat 16 5 12 0 13) (mat 16 13 4 0 5) (by decide +kernel)
private def a6400L16M17 : GroupAt 16 :=
  unit (mat 16 9 4 12 9) (mat 16 9 12 4 9) (by decide +kernel)
private def a6400L16M18 : GroupAt 16 :=
  unit (mat 16 5 8 4 13) (mat 16 13 8 12 5) (by decide +kernel)
private def a6400L16M19 : GroupAt 16 :=
  unit (mat 16 1 12 0 9) (mat 16 1 4 0 9) (by decide +kernel)
private def a6400L16S2R : Fin 8 → GroupAt 16 :=
  ![a6400L16M11, a6400L16M3, a6400L16M4, a6400L16M8, a6400L16M16, a6400L16M17, a6400L16M18,
    a6400L16M19]
private def a6400L16S2B : Fin 3 → List (Fin 4) :=
  ![[2], [0, 0], [1, 1]]
private def a6400L16S2T : Fin 8 → List (Fin 4) :=
  ![[], [0], [1], [3], [0, 1], [0, 3], [1, 3], [0, 1, 3]]
private def a6400L16S2N : Fin 8 → Fin 4 → Fin 8 :=
  ![![1, 2, 0, 3], ![0, 4, 1, 5], ![4, 0, 2, 6], ![5, 6, 3, 0], ![2, 1, 4, 7], ![3, 7, 5, 1],
    ![7, 3, 6, 2], ![6, 5, 7, 4]]
private def a6400L16S2C : Fin 8 → Fin 4 → List (Fin 3) :=
  ![![[], [], [0], []], ![[1], [], [0], []], ![[], [2], [0], []], ![[], [], [0], [0, 1, 2]],
    ![[1], [2], [0], []], ![[1], [], [0], [0, 1, 2]], ![[], [2], [0], [0, 1, 2]], ![[1], [2],
    [0], [0, 1, 2]]]
private lemma a6400L16S2Size : Nat.card (grp a6400L16S2)=64 :=
  stage a6400L16S3Size a6400L16S2R (reduce (d:=8) (by decide))
    a6400L16S2B a6400L16S2T a6400L16S2N a6400L16S2C
private def a6400L16M20 : GroupAt 16 :=
  unit (mat 16 13 10 6 11) (mat 16 9 2 14 15) (by decide +kernel)
private def a6400L16S1R : Fin 4 → GroupAt 16 :=
  ![a6400L16M11, a6400L16M6, a6400L16M7, a6400L16M20]
private def a6400L16S1B : Fin 4 → List (Fin 5) :=
  ![[0], [1], [2], [3, 3]]
private def a6400L16S1T : Fin 4 → List (Fin 5) :=
  ![[], [3], [4], [3, 4]]
private def a6400L16S1N : Fin 4 → Fin 5 → Fin 4 :=
  ![![0, 0, 0, 1, 2], ![1, 1, 1, 0, 3], ![2, 2, 2, 3, 0], ![3, 3, 3, 2, 1]]
private def a6400L16S1C : Fin 4 → Fin 5 → List (Fin 4) :=
  ![![[0], [1], [2], [], []], ![[0, 1, 1, 2], [0, 0, 1, 2], [2], [3], []], ![[0], [1], [2], [],
    [3, 3]], ![[0, 1, 1, 2], [0, 0, 1, 2], [2], [3], [3, 3]]]
private lemma a6400L16S1Size : Nat.card (grp a6400L16S1)=256 :=
  stage a6400L16S2Size a6400L16S1R (reduce (d:=4) (by decide))
    a6400L16S1B a6400L16S1T a6400L16S1N a6400L16S1C
private def a6400L16M21 : GroupAt 16 :=
  unit (mat 16 6 11 5 2) (mat 16 10 1 15 14) (by decide +kernel)
private def a6400L16M22 : GroupAt 16 :=
  unit (mat 16 9 10 13 15) (mat 16 3 14 7 5) (by decide +kernel)
private def a6400L16S0R : Fin 6 → GroupAt 16 :=
  ![a6400L16M11, a6400L16M0, a6400L16M1, a6400L16M2, a6400L16M21, a6400L16M22]
private def a6400L16S0B : Fin 5 → List (Fin 3) :=
  ![[0, 1], [1, 0], [2, 2], [0, 0, 0], [0, 2, 0, 2]]
private def a6400L16S0C : Fin 6 → Fin 3 → List (Fin 5) :=
  ![![[], [], []], ![[0, 1, 3, 0], [0], []], ![[1], [0, 2, 3], []], ![[1, 4], [0, 2, 4, 4, 4],
    [2]], ![[2, 4], [0, 3, 3, 3, 4], [1, 1]], ![[1, 3, 3, 3, 4], [4, 4, 4], [0, 0]]]
private lemma a6400L16S0Size : Nat.card (grp a6400L16S0)=1536 :=
  stage a6400L16S1Size a6400L16S0R (reduce (d:=2) (by decide))
    a6400L16S0B cosetWords6 cosetNext6 a6400L16S0C
private lemma a6400L16Bridge : grp a6400L16S0=generated 16 a6400 := bridge a6400 a6400L16S0
    (by decide +kernel)
private lemma a6400L16Size : Nat.card (generated 16 a6400)=1536 := a6400L16Bridge ▸ a6400L16S0Size
private lemma a6400L16Index : (generated 16 a6400).index=16 :=
  index_of_card 3 rfl a6400L16Size (by norm_num)
private def a6400L32M0 : GroupAt 32 :=
  unit (mat 32 10 21 3 13) (mat 32 15 25 31 14) (by decide +kernel)
private def a6400L32M1 : GroupAt 32 :=
  unit (mat 32 15 1 27 2) (mat 32 22 21 23 5) (by decide +kernel)
private def a6400L32M2 : GroupAt 32 :=
  unit (mat 32 7 7 0 1) (mat 32 23 31 0 1) (by decide +kernel)
private def a6400L32S0 : Fin 3 → GroupAt 32 :=
  ![a6400L32M0, a6400L32M1, a6400L32M2]
private def a6400L32M3 : GroupAt 32 :=
  unit (mat 32 13 20 12 29) (mat 32 21 12 20 5) (by decide +kernel)
private def a6400L32M4 : GroupAt 32 :=
  unit (mat 32 25 8 20 17) (mat 32 9 24 12 17) (by decide +kernel)
private def a6400L32M5 : GroupAt 32 :=
  unit (mat 32 17 24 0 1) (mat 32 17 8 0 1) (by decide +kernel)
private def a6400L32M6 : GroupAt 32 :=
  unit (mat 32 7 6 10 17) (mat 32 3 14 2 5) (by decide +kernel)
private def a6400L32M7 : GroupAt 32 :=
  unit (mat 32 27 24 8 27) (mat 32 19 8 24 19) (by decide +kernel)
private def a6400L32S1 : Fin 5 → GroupAt 32 :=
  ![a6400L32M3, a6400L32M4, a6400L32M5, a6400L32M6, a6400L32M7]
private def a6400L32M8 : GroupAt 32 :=
  unit (mat 32 13 16 16 29) (mat 32 5 16 16 21) (by decide +kernel)
private def a6400L32S2 : Fin 4 → GroupAt 32 :=
  ![a6400L32M3, a6400L32M4, a6400L32M5, a6400L32M8]
private def a6400L32M9 : GroupAt 32 :=
  unit (mat 32 25 8 24 25) (mat 32 9 24 8 9) (by decide +kernel)
private def a6400L32M10 : GroupAt 32 :=
  unit (mat 32 17 16 8 1) (mat 32 17 16 24 1) (by decide +kernel)
private def a6400L32S3 : Fin 3 → GroupAt 32 :=
  ![a6400L32M5, a6400L32M9, a6400L32M10]
private def a6400L32M11 : GroupAt 32 :=
  unit (mat 32 1 16 0 1) (mat 32 1 16 0 1) (by decide +kernel)
private def a6400L32M12 : GroupAt 32 :=
  unit (mat 32 17 16 16 17) (mat 32 17 16 16 17) (by decide +kernel)
private def a6400L32M13 : GroupAt 32 :=
  unit (mat 32 1 0 16 1) (mat 32 1 0 16 1) (by decide +kernel)
private def a6400L32S4 : Fin 3 → GroupAt 32 :=
  ![a6400L32M11, a6400L32M12, a6400L32M13]
private def a6400L32M14 : GroupAt 32 :=
  unit (mat 32 1 0 0 1) (mat 32 1 0 0 1) (by decide +kernel)
private def a6400L32M15 : GroupAt 32 :=
  unit (mat 32 17 0 16 17) (mat 32 17 0 16 17) (by decide +kernel)
private def a6400L32M16 : GroupAt 32 :=
  unit (mat 32 1 16 16 1) (mat 32 1 16 16 1) (by decide +kernel)
private def a6400L32M17 : GroupAt 32 :=
  unit (mat 32 17 16 0 17) (mat 32 17 16 0 17) (by decide +kernel)
private def a6400L32M18 : GroupAt 32 :=
  unit (mat 32 17 0 0 17) (mat 32 17 0 0 17) (by decide +kernel)
private def a6400L32S4R : Fin 8 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M11, a6400L32M12, a6400L32M13, a6400L32M15, a6400L32M16, a6400L32M17,
    a6400L32M18]
private lemma a6400L32S4Size : Nat.card (grp a6400L32S4)=8 :=
  stage (emp Fin.elim0) a6400L32S4R (reduce (d:=32) (by decide))
    Fin.elim0 cosetWords8 cosetNext8 cosetCarry8
private def a6400L32M19 : GroupAt 32 :=
  unit (mat 32 9 0 24 25) (mat 32 25 0 8 9) (by decide +kernel)
private def a6400L32M20 : GroupAt 32 :=
  unit (mat 32 1 8 8 1) (mat 32 1 24 24 1) (by decide +kernel)
private def a6400L32M21 : GroupAt 32 :=
  unit (mat 32 9 24 0 25) (mat 32 25 8 0 9) (by decide +kernel)
private def a6400L32M22 : GroupAt 32 :=
  unit (mat 32 25 16 0 25) (mat 32 9 16 0 9) (by decide +kernel)
private def a6400L32S3R : Fin 8 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M5, a6400L32M9, a6400L32M10, a6400L32M19, a6400L32M20, a6400L32M21,
    a6400L32M22]
private def a6400L32S3B : Fin 3 → List (Fin 3) :=
  ![[0, 0], [1, 1], [2, 2]]
private def a6400L32S3C : Fin 8 → Fin 3 → List (Fin 3) :=
  ![![[], [], []], ![[0], [], []], ![[], [1], []], ![[], [], [2]], ![[0], [1], []], ![[0], [],
    [2]], ![[], [1], [2]], ![[0], [1], [2]]]
private lemma a6400L32S3Size : Nat.card (grp a6400L32S3)=64 :=
  stage a6400L32S4Size a6400L32S3R (reduce (d:=16) (by decide))
    a6400L32S3B cosetWords8 cosetNext8 a6400L32S3C
private def a6400L32M23 : GroupAt 32 :=
  unit (mat 32 21 28 16 13) (mat 32 29 4 16 5) (by decide +kernel)
private def a6400L32M24 : GroupAt 32 :=
  unit (mat 32 9 20 12 9) (mat 32 9 12 20 9) (by decide +kernel)
private def a6400L32M25 : GroupAt 32 :=
  unit (mat 32 5 24 20 13) (mat 32 13 8 12 5) (by decide +kernel)
private def a6400L32M26 : GroupAt 32 :=
  unit (mat 32 17 28 0 25) (mat 32 17 4 0 9) (by decide +kernel)
private def a6400L32S2R : Fin 8 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M3, a6400L32M4, a6400L32M8, a6400L32M23, a6400L32M24, a6400L32M25,
    a6400L32M26]
private def a6400L32S2C : Fin 8 → Fin 4 → List (Fin 3) :=
  ![![[], [], [0], []], ![[1], [], [0], []], ![[0, 0, 1, 1, 2, 2], [2], [0], []], ![[], [],
    [0], [0, 1, 1, 1, 2, 2, 2]], ![[0, 0, 1, 1, 1, 2, 2], [2], [0], []], ![[1], [], [0], [0, 1,
    1, 1, 2, 2, 2]], ![[0, 0, 1, 1, 2, 2], [2], [0], [0, 1, 1, 1, 2, 2, 2]], ![[0, 0, 1, 1, 1,
    2, 2], [2], [0], [0, 1, 1, 1, 2, 2, 2]]]
private lemma a6400L32S2Size : Nat.card (grp a6400L32S2)=512 :=
  stage a6400L32S3Size a6400L32S2R (reduce (d:=8) (by decide))
    a6400L16S2B a6400L16S2T a6400L16S2N a6400L32S2C
private def a6400L32M27 : GroupAt 32 :=
  unit (mat 32 13 10 22 27) (mat 32 9 18 14 15) (by decide +kernel)
private def a6400L32S1R : Fin 4 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M6, a6400L32M7, a6400L32M27]
private def a6400L32S1C : Fin 4 → Fin 5 → List (Fin 4) :=
  ![![[0], [1], [2], [], []], ![[1, 0, 1, 2, 2, 2], [0, 1, 0, 2, 2, 2], [2, 2, 2, 3, 3, 3, 3],
    [3], []], ![[0], [1], [2], [1, 1, 1, 1, 2, 2], [0, 0, 0, 0, 3, 3]], ![[1, 0, 1, 2, 2, 2],
    [0, 1, 0, 2, 2, 2], [2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 3], [0, 0, 0, 0, 3, 3]]]
private lemma a6400L32S1Size : Nat.card (grp a6400L32S1)=2048 :=
  stage a6400L32S2Size a6400L32S1R (reduce (d:=4) (by decide))
    a6400L16S1B a6400L16S1T a6400L16S1N a6400L32S1C
private def a6400L32M28 : GroupAt 32 :=
  unit (mat 32 6 27 21 2) (mat 32 26 17 31 14) (by decide +kernel)
private def a6400L32M29 : GroupAt 32 :=
  unit (mat 32 9 10 29 31) (mat 32 3 30 23 5) (by decide +kernel)
private def a6400L32S0R : Fin 6 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M0, a6400L32M1, a6400L32M2, a6400L32M28, a6400L32M29]
private def a6400L32S0C : Fin 6 → Fin 3 → List (Fin 5) :=
  ![![[], [], []], ![[0, 1, 3, 0], [0], []], ![[1], [1, 1, 3, 0], []], ![[0, 0, 0, 0, 1, 2, 2,
    4], [0, 2, 3, 3, 3, 4, 3], [2]], ![[2, 2, 2, 4], [0, 2, 3, 2, 3, 4, 3], [1, 1, 2, 2]],
    ![[1, 3, 3, 4, 3], [0, 0, 1, 1, 2, 4], [0, 0, 2, 2]]]
private lemma a6400L32S0Size : Nat.card (grp a6400L32S0)=12288 :=
  stage a6400L32S1Size a6400L32S0R (reduce (d:=2) (by decide))
    a6400L16S0B cosetWords6 cosetNext6 a6400L32S0C
private lemma a6400L32Bridge : grp a6400L32S0=generated 32 a6400 := bridge a6400 a6400L32S0
    (by decide +kernel)
private lemma a6400L32Size : Nat.card (generated 32 a6400)=12288 := a6400L32Bridge ▸ a6400L32S0Size
private lemma a6400L32Index : (generated 32 a6400).index=32 :=
  index_of_card 4 rfl a6400L32Size (by norm_num)
/-- Exact finite orders and indices for these generators. -/
public def ImageData : Prop :=
    Nat.card (generated 2 a6400)=6 ∧ (generated 2 a6400).index=1 ∧
    Nat.card (generated 4 a6400)=24 ∧ (generated 4 a6400).index=4 ∧
    Nat.card (generated 8 a6400)=192 ∧ (generated 8 a6400).index=8 ∧
    Nat.card (generated 16 a6400)=1536 ∧ (generated 16 a6400).index=16 ∧
    Nat.card (generated 32 a6400)=12288 ∧ (generated 32 a6400).index=32
private lemma ImageDataProof : ImageData := by
  exact ⟨a6400L2Size,
    a6400L2Index,
    a6400L4Size,
    a6400L4Index,
    a6400L8Size,
    a6400L8Index,
    a6400L16Size,
    a6400L16Index,
    a6400L32Size,
    a6400L32Index⟩
/-- The integral generators, reduced at the chosen level. -/
@[expose] public def b6400 : List Entries :=
  [(10, 21, 3, 13), (15, 1, 27, 2), (25, 25, 0, 31)]
/-- The integral generators, reduced at the chosen level. -/
@[expose] public def swapped : List Entries :=
  [(13, 3, 21, 10), (2, 27, 1, 15), (1, 0, 7, 7)]
private lemma b6400L2Bridge : grp a6400L2S0=generated 2 b6400 := bridge b6400 a6400L2S0
    (by decide +kernel)
private def b6400L4M2 : GroupAt 4 :=
  unit (mat 4 1 1 0 3) (mat 4 1 1 0 3) (by decide +kernel)
private def b6400L4S0 : Fin 3 → GroupAt 4 := ![a6400L4M0, a6400L4M1, b6400L4M2]
private lemma b6400L4Bridge : grp b6400L4S0=generated 4 b6400 := bridge b6400 b6400L4S0
    (by decide +kernel)
private def b6400L8M2 : GroupAt 8 :=
  unit (mat 8 1 1 0 7) (mat 8 1 1 0 7) (by decide +kernel)
private def b6400L8S0 : Fin 3 → GroupAt 8 := ![a6400L8M0, a6400L8M1, b6400L8M2]
private lemma b6400L8Bridge : grp b6400L8S0=generated 8 b6400 := bridge b6400 b6400L8S0
    (by decide +kernel)
private def b6400L16M2 : GroupAt 16 :=
  unit (mat 16 9 9 0 15) (mat 16 9 1 0 15) (by decide +kernel)
private def b6400L16S0 : Fin 3 → GroupAt 16 := ![a6400L16M0, a6400L16M1, b6400L16M2]
private lemma b6400L16Bridge : grp b6400L16S0=generated 16 b6400 := bridge b6400 b6400L16S0
    (by decide +kernel)
private def b6400L32M2 : GroupAt 32 :=
  unit (mat 32 25 25 0 31) (mat 32 9 1 0 31) (by decide +kernel)
private def b6400L32S0 : Fin 3 → GroupAt 32 := ![a6400L32M0, a6400L32M1, b6400L32M2]
private lemma b6400L32Bridge : grp b6400L32S0=generated 32 b6400 := bridge b6400 b6400L32S0
    (by decide +kernel)
private def swappedL32M0 : GroupAt 32 :=
  unit (mat 32 13 3 21 10) (mat 32 14 31 25 15) (by decide +kernel)
private def swappedL32M1 : GroupAt 32 :=
  unit (mat 32 2 27 1 15) (mat 32 5 23 21 22) (by decide +kernel)
private def swappedL32M2 : GroupAt 32 :=
  unit (mat 32 1 0 7 7) (mat 32 1 0 31 23) (by decide +kernel)
private def swappedL32S0 : Fin 3 → GroupAt 32 := ![swappedL32M0, swappedL32M1, swappedL32M2]
private lemma swappedL32Bridge : grp swappedL32S0=generated 32 swapped :=
    bridge swapped swappedL32S0 (by decide +kernel)
private lemma a6400EqB6400L2 : generated 2 a6400 = generated 2 b6400 :=
  a6400L2Bridge.symm.trans b6400L2Bridge
private lemma a6400EqB6400L4 : generated 4 a6400 = generated 4 b6400 :=
  generated_eq a6400L4Bridge b6400L4Bridge ![[0], [1], [0, 2, 0]]
private lemma a6400EqB6400L8 : generated 8 a6400 = generated 8 b6400 :=
  generated_eq a6400L8Bridge b6400L8Bridge ![[0], [1], [0, 0, 0, 0, 0, 0, 0, 2, 0]]
private lemma a6400EqB6400L16 : generated 16 a6400 = generated 16 b6400 :=
  generated_eq a6400L16Bridge b6400L16Bridge ![[0], [1], [0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0]]
private lemma b6400EqSwappedL32 : generated 32 b6400 = generated 32 swapped :=
  generated_eq b6400L32Bridge swappedL32Bridge ![[1, 0, 2, 1, 2, 1, 1], [0, 0, 1, 1, 2, 1, 2],
    [1, 1, 1, 2, 0, 2, 2]]
/-- The integral generators, reduced at the chosen level. -/
@[expose] public def enlarged : List Entries :=
  [(10, 21, 3, 13), (15, 1, 27, 2), (7, 7, 0, 1), (31, 0, 0, 31)]
-- The other matrices at this level are those already named for `a6400`.
private def enlargedL32M3 : GroupAt 32 :=
  unit (mat 32 31 0 0 31) (mat 32 31 0 0 31) (by decide +kernel)
private def enlargedL32S0 : Fin 4 → GroupAt 32 :=
  ![a6400L32M0, a6400L32M1, a6400L32M2, enlargedL32M3]
private def enlargedL32S1 : Fin 6 → GroupAt 32 :=
  ![enlargedL32M3, a6400L32M3, a6400L32M4, a6400L32M5, a6400L32M6, a6400L32M7]
private def enlargedL32M9 : GroupAt 32 :=
  unit (mat 32 5 8 24 5) (mat 32 13 24 8 13) (by decide +kernel)
private def enlargedL32S2 : Fin 5 → GroupAt 32 :=
  ![a6400L32M3, a6400L32M4, a6400L32M5, enlargedL32M9, a6400L32M8]
private def enlargedL32M13 : GroupAt 32 :=
  unit (mat 32 1 24 8 17) (mat 32 1 8 24 17) (by decide +kernel)
private def enlargedL32S3 : Fin 4 → GroupAt 32 :=
  ![a6400L32M5, a6400L32M9, a6400L32M10, enlargedL32M13]
private def enlargedL32M17 : GroupAt 32 :=
  unit (mat 32 1 0 16 17) (mat 32 1 0 16 17) (by decide +kernel)
private def enlargedL32S4 : Fin 4 → GroupAt 32 :=
  ![a6400L32M11, a6400L32M12, a6400L32M13, enlargedL32M17]
private def enlargedL32M21 : GroupAt 32 :=
  unit (mat 32 1 16 16 17) (mat 32 1 16 16 17) (by decide +kernel)
private def enlargedL32M23 : GroupAt 32 :=
  unit (mat 32 17 16 0 1) (mat 32 17 16 0 1) (by decide +kernel)
private def enlargedL32M24 : GroupAt 32 :=
  unit (mat 32 1 0 0 17) (mat 32 1 0 0 17) (by decide +kernel)
private def enlargedL32M26 : GroupAt 32 :=
  unit (mat 32 17 0 0 1) (mat 32 17 0 0 1) (by decide +kernel)
private def enlargedL32M27 : GroupAt 32 :=
  unit (mat 32 1 16 0 17) (mat 32 1 16 0 17) (by decide +kernel)
private def enlargedL32M28 : GroupAt 32 :=
  unit (mat 32 17 16 16 1) (mat 32 17 16 16 1) (by decide +kernel)
private def enlargedL32M29 : GroupAt 32 :=
  unit (mat 32 17 0 16 1) (mat 32 17 0 16 1) (by decide +kernel)
private def enlargedL32S4R : Fin 16 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M11, a6400L32M12, a6400L32M13, enlargedL32M17,
    a6400L32M15, a6400L32M16, enlargedL32M21, a6400L32M17, enlargedL32M23,
    enlargedL32M24, a6400L32M18, enlargedL32M26, enlargedL32M27, enlargedL32M28,
    enlargedL32M29]
private def enlargedL32S4T : Fin 16 → List (Fin 4) :=
  ![[], [0], [1], [2], [3], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [0, 1, 2], [0, 1,
    3], [0, 2, 3], [1, 2, 3], [0, 1, 2, 3]]
private def enlargedL32S4N : Fin 16 → Fin 4 → Fin 16 :=
  ![![1, 2, 3, 4], ![0, 5, 6, 7], ![5, 0, 8, 9], ![6, 8, 0, 10], ![7, 9, 10, 0], ![2, 1, 11,
    12], ![3, 11, 1, 13], ![4, 12, 13, 1], ![11, 3, 2, 14], ![12, 4, 14, 2], ![13, 14, 4, 3],
    ![8, 6, 5, 15], ![9, 7, 15, 5], ![10, 15, 7, 6], ![15, 10, 9, 8], ![14, 13, 12, 11]]
private def enlargedL32S4C : Fin 16 → Fin 4 → List (Fin 0) :=
  ![![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[], [], [],
    []], ![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[], [],
    [], []], ![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[], [], [], []], ![[],
    [], [], []], ![[], [], [], []]]
private lemma enlargedL32S4Size : Nat.card (grp enlargedL32S4)=16 :=
  stage (emp Fin.elim0) enlargedL32S4R (reduce (d:=32) (by decide))
    Fin.elim0 enlargedL32S4T enlargedL32S4N enlargedL32S4C
private def enlargedL32M32 : GroupAt 32 :=
  unit (mat 32 25 0 0 9) (mat 32 9 0 0 25) (by decide +kernel)
private def enlargedL32S3R : Fin 8 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M5, a6400L32M9, a6400L32M10, enlargedL32M13,
    a6400L32M19, a6400L32M21, enlargedL32M32]
private def enlargedL32S3B : Fin 4 → List (Fin 4) :=
  ![[0, 0], [1, 1], [2, 2], [0, 2, 3]]
private def enlargedL32S3T : Fin 8 → List (Fin 4) :=
  ![[], [0], [1], [2], [3], [0, 1], [1, 2], [1, 3]]
private def enlargedL32S3N : Fin 8 → Fin 4 → Fin 8 :=
  ![![1, 2, 3, 4], ![0, 5, 4, 3], ![5, 0, 6, 7], ![4, 6, 0, 1], ![3, 7, 1, 0], ![2, 1, 7, 6],
    ![7, 3, 2, 5], ![6, 4, 5, 2]]
private def enlargedL32S3C : Fin 8 → Fin 4 → List (Fin 4) :=
  ![![[], [], [], []], ![[0], [], [0, 2, 3], [2, 3]], ![[], [1], [], []], ![[0, 2, 3], [], [2],
    [0, 3]], ![[2, 3], [], [0, 3], [0, 2]], ![[0], [1], [0, 2, 3], [2, 3]], ![[0, 2, 3], [1],
    [2], [0, 3]], ![[2, 3], [1], [0, 3], [0, 2]]]
private lemma enlargedL32S3Size : Nat.card (grp enlargedL32S3)=128 :=
  stage enlargedL32S4Size enlargedL32S3R (reduce (d:=16) (by decide))
    enlargedL32S3B enlargedL32S3T enlargedL32S3N enlargedL32S3C
private def enlargedL32M34 : GroupAt 32 :=
  unit (mat 32 1 12 20 17) (mat 32 17 20 12 1) (by decide +kernel)
private def enlargedL32M35 : GroupAt 32 :=
  unit (mat 32 29 16 28 21) (mat 32 21 16 4 29) (by decide +kernel)
private def enlargedL32M36 : GroupAt 32 :=
  unit (mat 32 9 20 8 1) (mat 32 25 12 24 1) (by decide +kernel)
private def enlargedL32S2R : Fin 8 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M3, a6400L32M4, enlargedL32M9, a6400L32M23,
    enlargedL32M34, enlargedL32M35, enlargedL32M36]
private def enlargedL32S2B : Fin 4 → List (Fin 5) :=
  ![[2], [0, 0], [1, 1], [3, 4]]
private def enlargedL32S2T : Fin 8 → List (Fin 5) :=
  ![[], [0], [1], [3], [0, 1], [0, 3], [1, 3], [0, 1, 3]]
private def enlargedL32S2N : Fin 8 → Fin 5 → Fin 8 :=
  ![![1, 2, 0, 3, 3], ![0, 4, 1, 5, 5], ![4, 0, 2, 6, 6], ![5, 6, 3, 0, 0], ![2, 1, 4, 7, 7],
    ![3, 7, 5, 1, 1], ![7, 3, 6, 2, 2], ![6, 5, 7, 4, 4]]
private def enlargedL32S2C : Fin 8 → Fin 5 → List (Fin 4) :=
  ![![[], [], [0], [], [0, 0, 0, 1, 1, 1, 2, 3]], ![[1], [], [0], [], [0, 0, 0, 1, 1, 1, 2,
    3]], ![[1, 1, 3, 3], [2], [0], [], [0, 0, 0, 1, 1, 1, 2, 3]], ![[], [], [0], [0, 1, 2, 2,
    2], [3]], ![[1, 1, 1, 3, 3], [2], [0], [], [0, 0, 0, 1, 1, 1, 2, 3]], ![[1], [], [0], [0,
    1, 2, 2, 2], [3]], ![[1, 1, 3, 3], [2], [0], [0, 1, 2, 2, 2], [3]], ![[1, 1, 1, 3, 3], [2],
    [0], [0, 1, 2, 2, 2], [3]]]
private lemma enlargedL32S2Size : Nat.card (grp enlargedL32S2)=1024 :=
  stage enlargedL32S3Size enlargedL32S2R (reduce (d:=8) (by decide))
    enlargedL32S2B enlargedL32S2T enlargedL32S2N enlargedL32S2C
private def enlargedL32M37 : GroupAt 32 :=
  unit (mat 32 25 26 22 15) (mat 32 29 18 30 27) (by decide +kernel)
private def enlargedL32S1R : Fin 4 → GroupAt 32 :=
  ![a6400L32M14, enlargedL32M3, a6400L32M6, enlargedL32M37]
private def enlargedL32S1B : Fin 5 → List (Fin 6) :=
  ![[1], [2], [3], [0, 5], [4, 4]]
private def enlargedL32S1T : Fin 4 → List (Fin 6) :=
  ![[], [0], [4], [0, 4]]
private def enlargedL32S1N : Fin 4 → Fin 6 → Fin 4 :=
  ![![1, 0, 0, 0, 2, 1], ![0, 1, 1, 1, 3, 0], ![3, 2, 2, 2, 0, 3], ![2, 3, 3, 3, 1, 2]]
private def enlargedL32S1C : Fin 4 → Fin 6 → List (Fin 5) :=
  ![![[], [0], [1], [2], [], [3]], ![[], [0], [1], [2], [], [3]], ![[], [0, 0, 0, 3, 3], [0, 1,
    0, 2, 2, 2], [2, 2, 2, 3, 3, 3, 3], [4], [3, 3, 3, 4, 4]], ![[], [0, 0, 0, 3, 3], [0, 1, 0,
    2, 2, 2], [2, 2, 2, 3, 3, 3, 3], [4], [3, 3, 3, 4, 4]]]
private lemma enlargedL32S1Size : Nat.card (grp enlargedL32S1)=4096 :=
  stage enlargedL32S2Size enlargedL32S1R (reduce (d:=4) (by decide))
    enlargedL32S1B enlargedL32S1T enlargedL32S1N enlargedL32S1C
private def enlargedL32S0R : Fin 6 → GroupAt 32 :=
  ![a6400L32M14, a6400L32M0, a6400L32M1, a6400L32M2, a6400L32M28, a6400L32M29]
private def enlargedL32S0B : Fin 6 → List (Fin 4) :=
  ![[3], [0, 1], [1, 0], [2, 2], [0, 0, 0], [0, 2, 0, 2]]
private def enlargedL32S0T : Fin 6 → List (Fin 4) :=
  ![[], [0], [1], [2], [0, 2], [1, 2]]
private def enlargedL32S0N : Fin 6 → Fin 4 → Fin 6 :=
  ![![1, 2, 3, 0], ![2, 0, 4, 1], ![0, 1, 5, 2], ![5, 4, 0, 3], ![3, 5, 1, 4], ![4, 3, 2, 5]]
private def enlargedL32S0C : Fin 6 → Fin 4 → List (Fin 6) :=
  ![![[], [], [], [0]], ![[1, 2, 4, 1], [1], [], [0]], ![[2], [2, 2, 4, 1], [], [0]], ![[1, 1,
    1, 1, 2, 3, 3, 5], [1, 3, 4, 4, 4, 5, 4], [3], [0]], ![[3, 3, 3, 5], [1, 3, 4, 3, 4, 5, 4],
    [2, 2, 3, 3], [0]], ![[2, 4, 4, 5, 4], [1, 1, 2, 2, 3, 5], [1, 1, 3, 3], [0]]]
private lemma enlargedL32S0Size : Nat.card (grp enlargedL32S0)=24576 :=
  stage enlargedL32S1Size enlargedL32S0R (reduce (d:=2) (by decide))
    enlargedL32S0B enlargedL32S0T enlargedL32S0N enlargedL32S0C
private lemma enlargedL32Bridge : grp enlargedL32S0=generated 32 enlarged :=
    bridge enlarged enlargedL32S0 (by decide +kernel)
private lemma a6400InenlargedL32 : generated 32 a6400 ≤ generated 32 enlarged := by
  rw [←enlargedL32Bridge,←a6400L32Bridge]
  apply subgroup_in enlargedL32S0 a6400L32S0 (![[0], [1], [2]])
  decide +kernel
private lemma grpMap {G H : Type*} [Group G] [Group H] {m : ℕ} (a : Fin m → G) (b : Fin m → H)
    (φ : G →* H) (eq : ∀ i, φ (a i) = b i) : (grp a).map φ = grp b := by
  rw [grp,MonoidHom.map_closure,←Set.range_comp,show ⇑φ ∘ a=b from funext eq,grp]
private def chi0 (d : (ZMod 32)ˣ) : Multiplicative (ZMod 2) := Multiplicative.ofAdd
  (if d.val.val%8=1 ∨ d.val.val%8=3 then 0 else 1)
private def chi : (ZMod 32)ˣ →* Multiplicative (ZMod 2) where
  toFun := chi0
  map_one' := by decide +kernel
  map_mul' := by decide +kernel
/-- The quadratic character of minus two on determinants. -/
public def ch : GroupAt 32 →* Multiplicative (ZMod 2) := chi.comp Matrix.GeneralLinearGroup.det
private def twistM (M : GroupAt 32) := if ch M=1 then M else -M
private lemma zeroOrOne (a b : Multiplicative (ZMod 2)) : a*b=1 ↔ (a=1 ↔ b=1) :=
  (by decide +kernel : ∀ a b : Multiplicative (ZMod 2),a*b=1 ↔ (a=1 ↔ b=1)) a b
/-- The determinant-character twist homomorphism. -/
public def twisting : GroupAt 32→*GroupAt 32 where
  toFun := twistM
  map_one' := by simp [twistM]
  map_mul' A B := by
    unfold twistM; simp only [map_mul,zeroOrOne]
    by_cases a : ch A=1 <;> by_cases b : ch B=1 <;> simp [a,b]
private lemma twistImage : (generated 32 a6400).map twisting=generated 32 b6400 := by
  rw [←a6400L32Bridge,←b6400L32Bridge]; exact grpMap _ _ _ (by decide +kernel)
/-- The basis interchange at modulus 32. -/
public def swapU : GroupAt 32 := unit (mat 32 0 1 1 0) (mat 32 0 1 1 0) (by decide +kernel)
private lemma conjugate : (generated 32 a6400).map (MulAut.conj swapU).toMonoidHom=generated
    32 b6400 := by
  rw [b6400EqSwappedL32,←a6400L32Bridge,←swappedL32Bridge]; exact grpMap _ _ _ (by decide +kernel)
private lemma minus : -(1:GroupAt 32)∉generated 32 a6400 := by
  intro bad; have sub : grp enlargedL32S0≤grp a6400L32S0 := by
    apply (Subgroup.closure_le _).mpr; rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Subgroup.subset_closure ⟨0,by decide +kernel⟩
    · exact Subgroup.subset_closure ⟨1,by decide +kernel⟩
    · exact Subgroup.subset_closure ⟨2,by decide +kernel⟩
    · rw [a6400L32Bridge]; exact (by decide +kernel : enlargedL32S0 3= -(1:GroupAt 32)) ▸ bad
  have eq := le_antisymm (enlargedL32Bridge ▸ a6400L32Bridge ▸ sub) a6400InenlargedL32
  have k := congrArg (fun H : Subgroup (GroupAt 32) => Nat.card H) eq
  rw [←enlargedL32Bridge,enlargedL32S0Size,a6400L32Size] at k; contradiction

private abbrev A := generated 32 a6400
private abbrev B := generated 32 b6400
private lemma negNot {a : GroupAt 32} (ha : a ∈ A) : -a∉A := by
  intro neg; have m := A.mul_mem neg (A.inv_mem ha)
  exact minus (by simpa only [neg_mul,mul_inv_cancel] using m)
private lemma inter : A⊓B=A⊓ch.ker := by
  ext M; change (M∈A ∧ M∈B) ↔ M∈A ∧ ch M=1
  change (M∈A ∧ M∈generated 32 b6400) ↔ _; rw [←twistImage]; constructor
  · rintro ⟨m,a,ha,e⟩; change (if ch a=1 then a else -a)=M at e
    split at e
    · rename_i h; exact ⟨m,e ▸ h⟩
    · exact (negNot ha (e ▸ m)).elim
  · rintro ⟨h,k⟩; exact ⟨h,M,h,show (if ch M=1 then M else -M)=M from ite_eq_left k⟩
/-- The kernel of `φ` restricted to a subgroup `H` is the set of elements of `H` that `φ` kills. -/
private def kerRestrict {G D : Type*} [Group G] [Group D] (H : Subgroup G) (φ : G →* D) :
    (φ.comp H.subtype).ker ≃ {x // x∈H ∧ φ x=1} where
  toFun x := ⟨x.val.val,x.val.prop,x.prop⟩
  invFun x := ⟨⟨x.val,x.prop.1⟩,x.prop.2⟩
private lemma sizeInter : Nat.card (A⊓B : Subgroup (GroupAt 32))=6144 := by
  let chiA := ch.comp A.subtype
  let negElt := a6400L32S0 2
  have mem : negElt∈A := by
    change negElt∈generated 32 a6400; rw [←a6400L32Bridge]; exact Subgroup.subset_closure ⟨2,rfl⟩
  have sur : Function.Surjective chiA := by
    intro t; by_cases z : t=1
    · exact ⟨1,(map_one chiA).trans z.symm⟩
    · refine ⟨⟨negElt,mem⟩,?_⟩; have v : ch negElt=Multiplicative.ofAdd (1:ZMod 2) := by
        decide +kernel
      have w := (by decide +kernel : ∀ t : Multiplicative (ZMod 2),t≠1 →
        t=Multiplicative.ofAdd (1:ZMod 2)) t z
      exact v.trans w.symm
  let equiv : chiA.ker ≃ (A⊓ch.ker : Subgroup (GroupAt 32)) := kerRestrict A ch
  have m := Subgroup.card_ker_mul_card_of_surjective sur
  have c : Nat.card (Multiplicative (ZMod 2))=2 := by
    change Nat.card (ZMod 2)=2; exact Nat.card_zmod _
  rw [Nat.card_congr equiv,c,a6400L32Size] at m; rw [inter]; omega
private lemma bSz : Nat.card B=12288 := by
  have k := Subgroup.card_map_of_injective (K:=A) (f:=(MulAut.conj swapU).toMonoidHom)
    (MulAut.conj swapU).injective
  rw [conjugate] at k; exact k.trans a6400L32Size
private lemma diff : A≠B := by
  intro e; have v := sizeInter; rw [←e,inf_idem,a6400L32Size] at v; contradiction
/-- A matrix in the last reduction kernel. -/
public def shift (i : Fin 8) : GroupAt 32 :=
  let a := i.val%2; let b := i.val/2%2; let c := i.val/4
  let m := mat 32 (1+16*a) (16*b) (16*c) (1+16*a)
  unit m m ((by decide +kernel : ∀ j : Fin 8,let a := j.val%2; let b := j.val/2%2; let c :=
    j.val/4; let m := mat 32 (1+16*a) (16*b) (16*c) (1+16*a); m*m=1 ∧ m*m=1) i)

private def shiftWord : Fin 8→List (Fin 3) := ![[], [1, 1, 2, 1, 2, 2, 2, 2, 1, 2], [2, 2, 2,
    2], [1, 2, 1, 1, 2, 1], [1, 0, 1, 0, 1, 0, 1, 0], [2, 1, 1, 2, 1, 1], [1, 1, 2, 1, 1, 2],
      [0, 1, 0, 1, 0, 1, 0, 1]]
private lemma shiftMem (i : Fin 8) : shift i∈A := by
  change shift i∈generated 32 a6400; rw [←a6400L32Bridge]
  have eq := (by decide +kernel : ∀ j : Fin 8,shift j=word a6400L32S0 (shiftWord j)) i
  exact eq.symm ▸ wordMem a6400L32S0 (shiftWord i)

private lemma kdata : {a : GroupAt 32 | a∈A ∧ reduce (by decide : 16∣32) a=1}=Set.range shift := by
  let ρ := (reduce (by decide : 16∣32)).comp A.subtype
  have r : A.map (reduce (by decide : 16∣32))=generated 16 a6400 := by
    change (generated 32 a6400).map _=_; rw [←a6400L32Bridge,←a6400L16Bridge]
    exact grpMap _ _ _ (by decide +kernel)
  have eq : ρ.range=generated 16 a6400 := by rw [←r,MonoidHom.range_comp,Subgroup.range_subtype]
  have mc := ρ.ker.index_mul_card; rw [Subgroup.index_ker,eq,a6400L16Size] at mc
  have cardA : Nat.card A=12288 := a6400L32Size; rw [cardA] at mc
  let V := {a : GroupAt 32 | a∈A ∧ reduce (by decide : 16∣32) a=1}
  let equiv : ρ.ker ≃ V := kerRestrict A _
  have sz : V.ncard=8 := by change Nat.card V=8; rw [←Nat.card_congr equiv]; omega
  have incl : Set.range shift⊆V := by
    rintro _ ⟨i,rfl⟩
    exact ⟨shiftMem i,(by decide +kernel : ∀ j : Fin 8,reduce (by decide : 16∣32) (shift j)=1) i⟩
  have unique : Function.Injective shift := by decide +kernel
  apply Eq.symm; apply Set.eq_of_subset_of_ncard_le incl
  rw [sz,Set.ncard_range_of_injective unique,Nat.card_fin]
/-- A rational model of the first conductor-6400 specialization. -/
@[expose] public def E : WeierstrassCurve ℚ := ⟨0,1,0,-83,713⟩
/-- The negative-two twist of the first conductor-6400 specialization. -/
@[expose] public def E' : WeierstrassCurve ℚ := ⟨0,1,0,-333,-6037⟩
private lemma changeVar {K : Type*} [Field K] [CharZero K] {s : K} (h : s ^ 2 = -2) (x y : K) :
    y^2=x^3+x^2-83*x+713 ↔ (-2*s*y)^2=(-2*x-1)^3+(-2*x-1)^2-333*(-2*x-1)-6037 := by
  constructor <;> intro eq
  · linear_combination 4*y^2*h-8*eq
  · linear_combination (4*y^2*h-eq)/8
end Conductor6400
open Conductor6400

/-- **The first separation of two conductor-6400 twist images at level 32.**
The curves E: y²=x³+x²−83x+713 and E′: v²=u³+u²−333u−6037 both have j=−320.
For s²=−2 take u=−2x−1, v=−2sy. Their discriminants are −200000000 and −12800000000.
In the basis of the classified H57a image for E at 32, the generators are
$\begin{pmatrix}10&21\\3&13\end{pmatrix}$, $\begin{pmatrix}15&1\\27&2\end{pmatrix}$ and
$\begin{pmatrix}7&7\\0&1\end{pmatrix}$. Twisting sends M to χ(det M)M; at determinants
1,3,5,7 mod 8 the signs are +,+,−,−. This twist rule and the identification of E are inputs.

In this same basis the groups agree at 2,4,8,16 with orders 6,24,192,1536. At 32 they
are distinct groups of order 12288, index 32, conjugate via
$\begin{pmatrix}0&1\\1&0\end{pmatrix}$. Their intersection has order 6144 and consists
of the elements of the first image with positive sign. Neither group contains −I. The
kernel from 32 to 16 consists of the eight matrices
$I+16\begin{pmatrix}a&b\\c&a\end{pmatrix}$ for a,b,c∈𝔽₂.

Source: J. Rouse and D. Zureick-Brown, *Elliptic curves over Q and 2-adic images of Galois*,
[Example 5.6, pp. 16–17](https://arxiv.org/pdf/1402.5997#page=17), identifies the models
and H57a. The comparison in one basis and the finite kernel computation are derived here. -/
public theorem the_first_separation_of_two_conductor_6400_twist_images_at_level_thirty_two :
    ImageData ∧ (generated 2 a6400=generated 2 b6400) ∧ (generated 4 a6400=generated 4 b6400) ∧
    (generated 8 a6400=generated 8 b6400) ∧ (generated 16 a6400=generated 16 b6400) ∧
    (generated 32 a6400).map twisting=generated 32 b6400 ∧ generated 32 a6400≠generated 32 b6400 ∧
    (generated 32 a6400).map (MulAut.conj swapU).toMonoidHom=generated 32 b6400 ∧
    Nat.card (generated 32 b6400)=12288 ∧
    Nat.card (generated 32 a6400 ⊓ generated 32 b6400 : Subgroup (GroupAt 32))=6144 ∧
    (generated 32 a6400 ⊓ generated 32 b6400)=(generated 32 a6400 ⊓ ch.ker) ∧
    {a : GroupAt 32 | a∈generated 32 a6400 ∧ reduce (by decide : 16∣32) a=1}=Set.range shift ∧
    (∀ (K : Type) [Field K] [CharZero K] (s x y : K),s^2= -2 →
      (y^2=x^3+x^2-83*x+713 ↔ (-2*s*y)^2=(-2*x-1)^3+(-2*x-1)^2-333*(-2*x-1)-6037)) ∧
    E.Δ= -200000000 ∧ E'.Δ= -12800000000 ∧ E.c₄^3/E.Δ= -320 ∧ E'.c₄^3/E'.Δ= -320 := by
  exact ⟨ImageDataProof,a6400EqB6400L2,a6400EqB6400L4,a6400EqB6400L8,a6400EqB6400L16,
    twistImage,diff,conjugate,bSz,sizeInter,inter,kdata,
    fun _ _ _ _ x y h => changeVar h x y,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel⟩
end MetaMathlibExt
