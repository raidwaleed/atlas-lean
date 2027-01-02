/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot

/-!
# Reduced row echelon form

This file proves existence and uniqueness of reduced row echelon representatives over a field,
and that invertible row operations preserve the kernel of the associated `mulVec` map.
-/

@[expose] public section

namespace Matrix.IsReducedRowEchelon

section

variable {R : Type*} [Zero R] [One R]
variable {m n : Type*}

/-- **Pivot columns of a reduced row echelon matrix.** Let $R$ be a type with elements $0$ and
$1$, and let $A$ be a matrix over $R$ in reduced row echelon form whose rows are indexed by a
linearly ordered set and whose columns are indexed by a set with a relation $<$. Suppose that the
leading entry of row $i$ of $A$ is in column $c$, that is, $A_{ic} \neq 0$ and $A_{ij} = 0$ for
every column $j < c$. Then column $c$ of $A$ is the standard basis vector $e_i$: $A_{ic} = 1$ and
$A_{kc} = 0$ for every row $k \neq i$. -/
theorem col_eq_single_of_isLeadingEntry
    [DecidableEq m] [LinearOrder m] [LT n]
    {A : Matrix m n R} (hA : A.IsReducedRowEchelon) {i : m} {c : n}
    (hc : A.IsLeadingEntry i c) : A.col c = Pi.single i 1 := by
  ext x
  by_cases hxi : x = i
  · subst x
    simpa using hA.eq_one hc
  · simpa [hxi] using hA.eq_zero_of_ne_of_isLeadingEntry hxi hc

/-- **Reindexing columns along a downward-closed order embedding preserves reduced row echelon
form.** Let $R$ be a type with elements $0$ and $1$, and let $A$ be a matrix over $R$ in reduced
row echelon form whose rows are indexed by a linearly ordered set and whose columns are indexed by
a linearly ordered set $N$. Let $e : O \to N$ be an order embedding from a linearly ordered set
$O$ whose range is downward closed: every $q \in N$ with $q < e(c)$ for some $c \in O$ is of the
form $e(k)$. Then the matrix $B$ with columns indexed by $O$ and entries $B_{ik} = A_{i\,e(k)}$
is in reduced row echelon form. -/
private theorem submatrix_orderEmbedding
    [LinearOrder m] [LinearOrder n] {o : Type*} [LinearOrder o]
    {A : Matrix m n R} (hA : A.IsReducedRowEchelon) (e : o ↪o n)
    (hlow : ∀ (c : o) (q : n), q < e c → ∃ k, e k = q) :
    (A.submatrix id e : Matrix m o R).IsReducedRowEchelon := by
  let B : Matrix m o R := A.submatrix id e
  have pullZero : ∀ {i : m} {c : o}, (∀ k < c, B i k = 0) → ∀ q < e c, A i q = 0 := by
    intro i c hz q hq
    obtain ⟨k, rfl⟩ := hlow c q hq
    exact hz k (e.lt_iff_lt.mp hq)
  have liftLeading : ∀ {i : m} {c : o}, B.IsLeadingEntry i c →
      A.IsLeadingEntry i (e c) :=
    fun hc ↦ ⟨pullZero hc.1, hc.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hi j hz
    exact hA.isRowEchelon hi (pullZero hz)
  · intro i c hc
    exact hA.eq_one (liftLeading hc)
  · intro i₁ i₂ c hi hc
    exact hA.eq_zero hi (liftLeading hc)

/-- **Order-preserving reindexing of columns preserves reduced row echelon form.** Let $R$ be a
type with elements $0$ and $1$, and let $A$ be a matrix over $R$ in reduced row echelon form whose
rows are indexed by a linearly ordered set and whose columns are indexed by a linearly ordered
set $N$. Let $e : O \to N$ be an order isomorphism from a linearly ordered set $O$. Then the
matrix $B$ with columns indexed by $O$ and entries $B_{ik} = A_{i\,e(k)}$ is in reduced row
echelon form. -/
theorem submatrix_orderIso
    [LinearOrder m] [LinearOrder n] {o : Type*} [LinearOrder o]
    {A : Matrix m n R} (hA : A.IsReducedRowEchelon)
    (e : o ≃o n) : (A.submatrix id e : Matrix m o R).IsReducedRowEchelon :=
  hA.submatrix_orderEmbedding e.toOrderEmbedding fun _ q _ ↦ ⟨e.symm q, e.apply_symm_apply q⟩

end

end Matrix.IsReducedRowEchelon

namespace MathlibExt.LinearAlgebra.Matrix.ReducedRowEchelonWanted

open scoped _root_.Matrix

variable {K : Type*} [Field K]
variable {m n : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
  [Fintype n] [LinearOrder n]

omit [DecidableEq m] [Fintype n] in
/-- Let `C` be a reduced row echelon matrix over a field `K`, with rows indexed by a finite linearly
ordered type and columns by a linearly ordered type whose `<` is well founded. Suppose that the
square matrix `P` fixes every column of `C` before column `j`, and that every row of `C` with a
nonzero entry in column `j` has a nonzero entry in an earlier column. Then `P` also fixes column
`j`, which is a combination of earlier pivot columns. -/
private theorem mulVec_col_eq_self [WellFoundedLT n] {C : Matrix m n K}
    (hC : C.IsReducedRowEchelon) {P : Matrix m m K} {j : n}
    (hP : ∀ c < j, P *ᵥ C.col c = C.col c) (h : ∀ i, C i j ≠ 0 → ∃ c < j, C i c ≠ 0) :
    P *ᵥ C.col j = C.col j := by
  classical
  ext x
  have hterm (i : m) : P x i * C i j = if x = i then C i j else 0 := by
    by_cases hi : C i j = 0
    · simp [hi]
    obtain ⟨c, hcj, hc⟩ := h i hi
    obtain ⟨p, hp⟩ :=
      Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 fun h0 : C i = 0 ↦ hc congr($h0 c)
    have hpc : p ≤ c := not_lt.1 fun hlt ↦ hc (hp.1 c hlt)
    have := congrFun (hP p (hpc.trans_lt hcj)) x
    rw [hC.col_eq_single_of_isLeadingEntry hp, Matrix.mulVec_single_one] at this
    simpa [Pi.single_apply] using congr($this * C i j)
  exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans (by simp)

omit [Fintype n] in
/-- Let `A` and `B` be reduced row echelon matrices over a field `K`, with rows indexed by a finite
linearly ordered type and columns by a linearly ordered type whose `<` is well founded, and let
`B = P * A` with `P` invertible. If `A` and `B` agree in every column before `j`, then they agree in
column `j`. -/
private theorem col_eq_of_forall_lt [WellFoundedLT n] {A B : Matrix m n K}
    (hA : A.IsReducedRowEchelon) (hB : B.IsReducedRowEchelon) {P : Matrix m m K} (hP : IsUnit P)
    (h : B = P * A) {j : n} (hlt : ∀ c < j, A.col c = B.col c) : A.col j = B.col j := by
  have hAB (c : n) : P *ᵥ A.col c = B.col c := by rw [h, Matrix.col_mul_eq_mulVec_col]
  have hentry (i : m) (c : n) (hc : c < j) : A i c = B i c := congrFun (hlt c hc) i
  by_cases h1 : ∀ i, A i j ≠ 0 → ∃ c < j, A i c ≠ 0
  · rw [← hAB, mulVec_col_eq_self hA (fun c hc ↦ (hAB c).trans (hlt c hc).symm) h1]
  by_cases h2 : ∀ i, B i j ≠ 0 → ∃ c < j, B i c ≠ 0
  · refine Matrix.mulVec_injective_iff_isUnit.2 hP
      ((hAB j).trans (mulVec_col_eq_self hB ?_ h2).symm)
    exact fun c hc ↦ by rw [← hlt c hc, hAB, hlt c hc]
  push Not at h1 h2
  obtain ⟨i, hi, hi0⟩ := h1
  obtain ⟨k, hk, hk0⟩ := h2
  -- Both matrices have a new pivot in column `j`, and the echelon shape puts it in the same row.
  obtain rfl : i = k := le_antisymm
    (not_lt.1 fun hki ↦ hi (hA.isRowEchelon hki fun c hc ↦ (hentry k c hc).trans (hk0 c hc)))
    (not_lt.1 fun hik ↦ hk (hB.isRowEchelon hik fun c hc ↦ (hentry i c hc).symm.trans (hi0 c hc)))
  rw [hA.col_eq_single_of_isLeadingEntry ⟨hi0, hi⟩, hB.col_eq_single_of_isLeadingEntry ⟨hk0, hk⟩]

/-- Let `A` and `B` be reduced row echelon matrices over a field `K`, with rows indexed by a finite
linearly ordered type and columns by `Fin d`. If `B = P * A` with `P` invertible, then `A = B`. -/
private theorem rref_fin_unique_of_rowEquivalent (d : ℕ) (A B : Matrix m (Fin d) K)
    (hA : A.IsReducedRowEchelon) (hB : B.IsReducedRowEchelon) (P : Matrix m m K) (hP : IsUnit P)
    (h : B = P * A) : A = B := by
  induction d with
  | zero => exact Matrix.ext fun _ j ↦ j.elim0
  | succ d ih =>
    have hlow (c : Fin d) (q : Fin (d + 1)) (hq : q < c.castSucc) : ∃ k : Fin d, k.castSucc = q :=
      ⟨q.castPred (hq.trans (Fin.castSucc_lt_last c)).ne, Fin.castSucc_castPred _ _⟩
    have hpre := ih (A.submatrix id Fin.castSucc) (B.submatrix id Fin.castSucc)
      (hA.submatrix_orderEmbedding Fin.castSuccOrderEmb hlow)
      (hB.submatrix_orderEmbedding Fin.castSuccOrderEmb hlow) (by rw [h]; rfl)
    have hcol (j : Fin d) : A.col j.castSucc = B.col j.castSucc := congr(($hpre).col j)
    have hlast := col_eq_of_forall_lt hA hB hP h (j := Fin.last d) fun c hc ↦ by
      rw [← Fin.castSucc_castPred c hc.ne, hcol]
    exact Matrix.ext fun i j ↦ congr($(Fin.lastCases (motive := fun j ↦ A.col j = B.col j)
      hlast hcol j) i)

/-- For a family `v` of vectors over a field `K`, indexed by a finite linearly ordered type, the
greedily chosen pivot indices: those `j` with `v j` outside the span of the earlier vectors. -/
private noncomputable def pivots {V : Type*} [AddCommGroup V] [Module K V] (v : n → V) :
    Finset n := by
  classical
  exact Finset.univ.filter fun j ↦ v j ∉ Submodule.span K (v '' Set.Iio j)

private theorem mem_pivots {V : Type*} [AddCommGroup V] [Module K V] {v : n → V} {j : n} :
    j ∈ pivots (K := K) v ↔ v j ∉ Submodule.span K (v '' Set.Iio j) := by
  simp [pivots]

/-- For a family `v` of vectors over a field `K`, indexed by a finite linearly ordered type, each
`v j` is in the span of the pivot vectors at indices at most `j`. -/
private theorem mem_span_pivots {V : Type*} [AddCommGroup V] [Module K V] (v : n → V) (j : n) :
    v j ∈ Submodule.span K (v '' {k | k ∈ pivots (K := K) v ∧ k ≤ j}) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : j ∈ pivots (K := K) v
    · exact Submodule.subset_span ⟨j, ⟨hj, le_rfl⟩, rfl⟩
    refine Submodule.span_le.2 ?_ (not_not.1 (mt mem_pivots.2 hj))
    rintro _ ⟨k, hk, rfl⟩
    have hsub : {p | p ∈ pivots (K := K) v ∧ p ≤ k} ⊆ {p | p ∈ pivots (K := K) v ∧ p ≤ j} :=
      fun p hp ↦ ⟨hp.1, hp.2.trans hk.le⟩
    exact Submodule.span_mono (Set.image_mono hsub) (ih k hk)

/-- For a family `v` of vectors over a field `K`, indexed by a finite linearly ordered type, the
vectors at the pivot indices are linearly independent. -/
private theorem linearIndepOn_pivots {V : Type*} [AddCommGroup V] [Module K V] (v : n → V) :
    LinearIndepOn K v (pivots (K := K) v : Set n) := by
  classical
  suffices ∀ t ⊆ pivots (K := K) v, LinearIndepOn K v (t : Set n) from this _ subset_rfl
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    intro hs
    rw [Finset.insert_subset_iff] at hs
    rw [Finset.coe_insert]
    have hsub : (s : Set n) ⊆ Set.Iio a := hmax
    exact (ih hs.2).insert fun h ↦ mem_pivots.1 hs.1 (Submodule.span_mono (Set.image_mono hsub) h)

omit [Fintype m] [DecidableEq m] [LinearOrder m] in
/-- Let `K` be a field, `m` a finite type, `f` a linearly independent family in `m → K` and `ρ` an
injective map from the index type of `f` to `m`. Then `m → K` has a basis indexed by `m` whose
vector at `ρ i` is `f i` for every `i`. -/
private theorem exists_basis_extending [Finite m] {ι : Type*} {ρ : ι → m}
    (hρ : Function.Injective ρ) {f : ι → m → K} (hf : LinearIndependent K f) :
    ∃ b : Module.Basis m K (m → K), ∀ i, b (ρ i) = f i := by
  classical
  have he : LinearIndependent K fun i ↦ (Pi.single (ρ i) 1 : m → K) :=
    (Pi.linearIndependent_single_one m K).comp ρ hρ
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    (he.linearCombinationEquiv.symm ≪≫ₗ hf.linearCombinationEquiv)
  refine ⟨.ofEquivFun g.symm, fun i ↦ ?_⟩
  have := hg (he.linearCombinationEquiv (Finsupp.single i 1))
  simpa using this.symm

/--
**Existence of the reduced row echelon form.** Let $K$ be a field, let $m$ and $n$ be finite
linearly ordered sets, and let $A$ be an $m \times n$ matrix over $K$. Then there are an
$m \times n$ matrix $R$ over $K$ in reduced row echelon form and an invertible $m \times m$
matrix $P$ over $K$ with $R = PA$. In other words, $A$ is row-equivalent to a matrix in reduced
row echelon form.

Proves `Wanted` entry `exists_isReducedRowEchelon_rowEquivalent`.

Proof: Choose pivot columns greedily (columns outside the span of the earlier ones), extend them
to a basis of $K^m$ whose order matches the order of the rows, and take $R$ to be the coordinate
matrix of the columns of $A$ in that basis and $P$ the matrix of the coordinate map.

Sources: Mathlib `docs/undergrad.yaml`, Linear algebra / Matrices / row-reduced matrices;
G. Strang, Introduction to Linear Algebra, 6th ed., Wellesley-Cambridge Press (2023),
Section 2.2.
-/
theorem exists_isReducedRowEchelon_rowEquivalent
    (A : Matrix m n K) :
    ∃ (R : Matrix m n K) (P : Matrix m m K),
      R.IsReducedRowEchelon ∧ IsUnit P ∧ R = P * A := by
  classical
  set S := pivots (K := K) A.col
  let e := S.orderIsoOfFin rfl
  have hli : LinearIndependent K fun i ↦ A.col (e i) :=
    (linearIndepOn_pivots A.col).linearIndependent_restrict.comp e e.injective
  have hcard : S.card ≤ Fintype.card m := by simpa using hli.fintype_card_le_finrank
  let o := Fintype.orderIsoFinOfCardEq m rfl
  let row (i : Fin S.card) : m := o (Fin.castLE hcard i)
  have hrow : StrictMono row := o.strictMono.comp (Fin.strictMono_castLE hcard)
  have hpiv : StrictMono fun i ↦ (e i : n) := e.strictMono
  obtain ⟨b, hb⟩ := exists_basis_extending hrow.injective hli
  let R : Matrix m n K := fun i j ↦ b.repr (A.col j) i
  have hR (i x) : R x (e i) = if row i = x then 1 else 0 := by
    simp only [R, ← hb i, b.repr_self, Finsupp.single_apply, eq_comm (a := x)]
  -- A nonzero entry lies in the row of a pivot that is weakly to its left.
  have hne {x : m} {j : n} (hx : R x j ≠ 0) : ∃ i, row i = x ∧ (e i : n) ≤ j := by
    by_contra! hcon
    refine hx (LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ (mem_span_pivots (K := K) A.col j) :
      A.col j ∈ LinearMap.ker (b.coord x)))
    rintro _ ⟨p, ⟨hp, hpj⟩, rfl⟩
    have hep : (e (e.symm ⟨p, hp⟩) : n) = p := by simp
    have := hR (e.symm ⟨p, hp⟩) x
    rw [hep, ite_eq_right fun h ↦ (hcon _ h).not_ge (hep.trans_le hpj)] at this
    exact this
  have hlead {i : m} {c : n} (hc : R.IsLeadingEntry i c) : ∃ k, row k = i ∧ (e k : n) = c := by
    obtain ⟨k, rfl, hk⟩ := hne hc.2
    refine ⟨k, rfl, hk.eq_of_not_lt fun hlt ↦ ?_⟩
    simpa [hR] using hc.1 _ hlt
  refine ⟨R, LinearMap.toMatrix' b.equivFun.toLinearMap, ⟨fun i₁ i₂ hi j hz ↦ ?_, fun i c hc ↦ ?_,
    fun i₁ i₂ c hi hc ↦ ?_⟩, LinearMap.isUnit_toMatrix'_iff.2
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun, rfl⟩, ?_⟩
  · by_contra hj
    obtain ⟨k, rfl, hk⟩ := hne hj
    have hlt : o.symm i₁ < Fin.castLE hcard k := o.symm_apply_lt.2 hi
    let l : Fin S.card := ⟨o.symm i₁, lt_trans hlt k.isLt⟩
    have hl : row l = i₁ := o.apply_symm_apply i₁
    simpa [hR, hl] using hz (e l) ((hpiv (show l < k from hlt)).trans_le hk)
  · obtain ⟨k, rfl, rfl⟩ := hlead hc
    simp [hR]
  · obtain ⟨k, rfl, rfl⟩ := hlead hc
    simp [hR, hi.ne']
  · ext i j
    change _ = (LinearMap.toMatrix' b.equivFun.toLinearMap *ᵥ A.col j) i
    rw [LinearMap.toMatrix'_mulVec]
    rfl

/--
**Uniqueness of the reduced row echelon form.** Let $K$ be a field, let $m$ and $n$ be finite
linearly ordered sets, and let $R_1$ and $R_2$ be $m \times n$ matrices over $K$ in reduced row
echelon form. If $R_2 = P R_1$ for some invertible $m \times m$ matrix $P$ over $K$, then
$R_1 = R_2$. In other words, a row-equivalence class contains at most one matrix in reduced row
echelon form.

Proves `Wanted` entry `isReducedRowEchelon_unique_of_rowEquivalent`.

Proof: Reindex the columns along the order isomorphism between $\{0, \dots, |n| - 1\}$ and $n$.
For columns indexed by an initial segment of the natural numbers, induct on the number of
columns: the matrices agree on all but the last column by induction, and that forces their last
columns to agree.

Sources: Mathlib `docs/undergrad.yaml`, Linear algebra / Matrices / row-reduced matrices;
G. Strang, Introduction to Linear Algebra, 6th ed., Wellesley-Cambridge Press (2023),
Section 2.2.
-/
theorem isReducedRowEchelon_unique_of_rowEquivalent
    (R₁ R₂ : Matrix m n K)
    (h₁ : R₁.IsReducedRowEchelon) (h₂ : R₂.IsReducedRowEchelon)
    (P : Matrix m m K) (hP : IsUnit P) (h : R₂ = P * R₁) :
    R₁ = R₂ := by
  let e : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  have h := rref_fin_unique_of_rowEquivalent _ (R₁.submatrix id e) (R₂.submatrix id e)
    (h₁.submatrix_orderIso e) (h₂.submatrix_orderIso e) P hP (by rw [h]; rfl)
  ext i j
  simpa using congr($h i (e.symm j))

omit [LinearOrder m] [LinearOrder n] in
/--
**Invertible row operations preserve the null space.** Let $K$ be a field, let $m$ and $n$ be
finite linearly ordered sets, let $A$ be an $m \times n$ matrix over $K$, and let $P$ be an
invertible $m \times m$ matrix over $K$. Then the linear maps $x \mapsto PAx$ and $x \mapsto Ax$
on $K^n$ have the same kernel; that is, the homogeneous systems $PAx = 0$ and $Ax = 0$ have the
same solutions.

Proves `Wanted` entry `ker_mulVecLin_mul_left_isUnit`.

Proof: For every $x \in K^n$ we have $(PA)x = P(Ax)$, and multiplication by $P$ is injective
because $P$ is invertible, so $(PA)x = 0$ if and only if $Ax = 0$.

Sources: Mathlib `docs/undergrad.yaml`, Linear algebra / Matrices / elementary row operations;
G. Strang, Introduction to Linear Algebra, 6th ed., Wellesley-Cambridge Press (2023),
Section 2.2.
-/
theorem ker_mulVecLin_mul_left_isUnit
    (P : Matrix m m K) (A : Matrix m n K) (hP : IsUnit P) :
    LinearMap.ker (Matrix.mulVecLin (P * A)) = LinearMap.ker (Matrix.mulVecLin A) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  have hinj : Function.Injective P.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hP
  simpa only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] using
    (hinj.eq_iff (a := A.mulVec x) (b := 0))

end MathlibExt.LinearAlgebra.Matrix.ReducedRowEchelonWanted
