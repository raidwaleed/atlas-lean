/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Fourier coefficients on the Boolean cube

The cube is represented by `Fin n → Bool`, with `true` representing `1` and
`false` representing `-1`. Fourier coefficients use the uniform probability measure.

The `FinsetFourier` section adds the `Finset`-indexed form of the same
transform (`fourierChar`/`fourierCoeff` over `E.powerset`), with bridges
(`fourierChar_eq_cubeChi`, `fourierCoeff_eq_boolFourierCoeff`) identifying
it with the canonical `Fin n` API after reindexing. The generic Fourier
laws for this transform — inversion (`fourier_inversion`) and Plancherel
(`fourier_plancherel`) — also live here, so callers needing only the
Fourier API do not import the KKL development.

These definitions are extracted, with their meanings unchanged, from
`OpenConjectures.ComputerScience.InversePolynomialInfluenceThreshold.Statement`,
originally formalized from the MFO-RIMS Tandem Workshop report, Oberwolfach Reports
(2025), DOI 10.4171/owr/2025/9, source record `OWR-14299088-012`.
UnsolvedMath record `OWR-14299088-012`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace BooleanCube

open scoped BigOperators

/-- **Boolean cube.** For $n \in \mathbb{N}$, the Boolean cube of dimension $n$ is the set of
functions $x : \{0, \dots, n-1\} \to \{\mathrm{true}, \mathrm{false}\}$. It represents
$\{-1, 1\}^n$, with true standing for $1$ and false for $-1$. -/
abbrev BoolCube (n : ℕ) : Type := Fin n → Bool

/-- **Sign of a Boolean coordinate.** The sign of a Boolean value $b$ is the real number
$\sigma(b)$ given by $\sigma(\text{true}) = 1$ and $\sigma(\text{false}) = -1$. -/
def cubeVal : Bool → ℝ
  | true => 1
  | false => -1

/-- **Fourier character on the Boolean cube.** For a set $S$ of coordinates among $n$, the Fourier
character $\chi_S$ is the real-valued function on the Boolean cube in $n$ coordinates given by
$\chi_S(x) = \prod_{i \in S} \sigma(x_i)$, where $\sigma$ is the sign of a coordinate:
$\sigma(\text{true}) = 1$ and $\sigma(\text{false}) = -1$. -/
def cubeChi (n : ℕ) (S : Finset (Fin n)) (x : BoolCube n) : ℝ :=
  ∏ i ∈ S, cubeVal (x i)

/-- **Fourier coefficient on the Boolean cube.** For $n \in \mathbb{N}$, a function
$f : \{-1, 1\}^n \to \mathbb{R}$ and a set $S \subseteq \{0, \dots, n-1\}$, the normalized Fourier
coefficient of $f$ at $S$ is
$\hat f(S) = \frac{1}{|\{-1, 1\}^n|} \sum_{x \in \{-1, 1\}^n} f(x) \chi_S(x)$, where
$\chi_S(x) = \prod_{i \in S} x_i$. That is, $\hat f(S)$ is the uniform expectation of $f \chi_S$. -/
noncomputable def boolFourierCoeff (n : ℕ) (f : BoolCube n → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∑ x : BoolCube n, f x * cubeChi n S x) / (Fintype.card (BoolCube n) : ℝ)

/-- **Fourier degree at most $d$.** A real-valued function $f$ on the Boolean cube of dimension
$n$ has Fourier degree at most a natural number $d$ when its Fourier coefficient $\hat f(S)$
vanishes for every set $S$ of coordinates with $|S| > d$.

This is the degree of the multilinear polynomial representing the function on the cube. -/
def MultilinearDegreeLE (n : ℕ) (f : BoolCube n → ℝ) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → boolFourierCoeff n f S = 0

/-- **Sign of true.** The sign $\sigma(\text{true})$ of the Boolean value true equals $1$. -/
@[simp] theorem cubeVal_true : cubeVal true = 1 := rfl

/-- **Sign of false.** The sign $\sigma(\text{false})$ of the Boolean value false equals $-1$. -/
@[simp] theorem cubeVal_false : cubeVal false = -1 := rfl

/-- **Coordinate signs square to one.** For every Boolean value $b$, its sign $\sigma(b)$ satisfies
$\sigma(b) \cdot \sigma(b) = 1$. -/
@[simp] theorem cubeVal_mul_self (b : Bool) : cubeVal b * cubeVal b = 1 := by
  cases b <;> simp

/-- **The empty Fourier character is constant one.** For every $n$ and every point $x$ of the
Boolean cube in $n$ coordinates, the Fourier character $\chi_\emptyset$ of the empty set of
coordinates satisfies $\chi_\emptyset(x) = 1$. -/
@[simp] theorem cubeChi_empty (n : ℕ) (x : BoolCube n) : cubeChi n ∅ x = 1 := by
  simp [cubeChi]

/-- **Singleton Fourier characters are coordinate signs.** For every $n$, every coordinate $i$ and
every point $x$ of the Boolean cube in $n$ coordinates, the Fourier character $\chi_{\{i\}}$ of
the singleton $\{i\}$ satisfies $\chi_{\{i\}}(x) = \sigma(x_i)$, where $\sigma$ is the sign of a
coordinate: $\sigma(\text{true}) = 1$ and $\sigma(\text{false}) = -1$. -/
@[simp] theorem cubeChi_singleton (n : ℕ) (i : Fin n) (x : BoolCube n) :
    cubeChi n {i} x = cubeVal (x i) := by
  simp [cubeChi]

/-- **Fourier characters square to one.** For every $n$, every set $S$ of the $n$ coordinates and
every point $x$ of the Boolean cube in $n$ coordinates, the Fourier character $\chi_S$ satisfies
$\chi_S(x) \cdot \chi_S(x) = 1$. -/
@[simp] theorem cubeChi_mul_self (n : ℕ) (S : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n S x * cubeChi n S x = 1 := by
  simp only [cubeChi, ← Finset.prod_mul_distrib, cubeVal_mul_self, Finset.prod_const_one]

/-- **The empty Fourier coefficient is the mean.** For every $n \in \mathbb{N}$ and every function
$f : \{-1, 1\}^n \to \mathbb{R}$, the normalized Fourier coefficient of $f$ at the empty set is the
uniform mean of $f$: $\hat f(\emptyset) = \frac{1}{|\{-1, 1\}^n|} \sum_{x \in \{-1, 1\}^n} f(x)$. -/
theorem boolFourierCoeff_empty (n : ℕ) (f : BoolCube n → ℝ) :
    boolFourierCoeff n f ∅ = (∑ x : BoolCube n, f x) / (Fintype.card (BoolCube n) : ℝ) := by
  simp [boolFourierCoeff]

/-- **Fourier coefficients of the zero function.** For every $n \in \mathbb{N}$ and every
$S \subseteq \{0, \dots, n-1\}$, the normalized Fourier coefficient at $S$ of the identically zero
function on $\{-1, 1\}^n$ is $0$. -/
@[simp] theorem boolFourierCoeff_zero (n : ℕ) (S : Finset (Fin n)) :
    boolFourierCoeff n (fun _ => 0) S = 0 := by
  simp [boolFourierCoeff]

/-- **A character's own Fourier coefficient.** For every $n \in \mathbb{N}$ and every
$S \subseteq \{0, \dots, n-1\}$, the normalized Fourier coefficient at $S$ of the character
$\chi_S(x) = \prod_{i \in S} x_i$ on $\{-1, 1\}^n$ equals $1$, that is,
$\widehat{\chi_S}(S) = 1$. -/
@[simp] theorem boolFourierCoeff_cubeChi_self (n : ℕ) (S : Finset (Fin n)) :
    boolFourierCoeff n (cubeChi n S) S = 1 := by
  simp [boolFourierCoeff]

/-- **Empty Fourier coefficient of a constant function.** For every $n \in \mathbb{N}$ and every
real $c$, the normalized Fourier coefficient at the empty set of the constant function
$x \mapsto c$ on the Boolean cube $\{-1, 1\}^n$ equals $c$. This includes dimension $n = 0$. -/
@[simp] theorem boolFourierCoeff_const_empty (n : ℕ) (c : ℝ) :
    boolFourierCoeff n (fun _ => c) ∅ = c := by
  simp [boolFourierCoeff]

/-- **The zero function satisfies every Fourier degree bound.** For all natural numbers $n$ and
$d$, the zero function on the Boolean cube of dimension $n$ has Fourier degree at most $d$. -/
@[simp] theorem multilinearDegreeLE_zero (n d : ℕ) :
    MultilinearDegreeLE n (fun _ => 0) d := by
  intro S _
  simp

/-- **Fourier degree bounds are monotone.** Let $f$ be a real-valued function on the Boolean
cube of dimension $n$, and let $d \le e$ be natural numbers. If $f$ has Fourier degree at most
$d$, then $f$ has Fourier degree at most $e$. -/
theorem MultilinearDegreeLE.mono {n d e : ℕ} {f : BoolCube n → ℝ}
    (h : MultilinearDegreeLE n f d) (hde : d ≤ e) : MultilinearDegreeLE n f e := by
  intro S hS
  exact h S (lt_of_le_of_lt hde hS)

/-- **Fourier degree is at most the dimension.** Let $f$ be a real-valued function on the
Boolean cube of dimension $n$, and let $d \ge n$ be a natural number. Then $f$ has Fourier
degree at most $d$. -/
theorem multilinearDegreeLE_of_dimension_le {n d : ℕ} (f : BoolCube n → ℝ)
    (hnd : n ≤ d) : MultilinearDegreeLE n f d := by
  intro S hS
  exact absurd ((card_finset_fin_le S).trans hnd) hS.not_ge

/-- **Lagrange basis polynomial of a cube point.** Let $x$ be a point of the Boolean cube in $n$
coordinates, indexed by $i \in \{0, \dots, n-1\}$. Its cube basis polynomial is the real
polynomial $\prod_{i=0}^{n-1} \ell_i$ in the variables $X_0, \dots, X_{n-1}$, where $\ell_i = X_i$
if $x_i$ is true and $\ell_i = 1 - X_i$ if $x_i$ is false. Reading true as $1$ and false as $0$,
it is the Lagrange basis polynomial of $x$ on the grid $\{0,1\}^n$. -/
noncomputable def cubeBasis {n : ℕ}
    (x : BoolCube n) : MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n,
    if x i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- **Multilinear extension.** Let $f$ be a Boolean-valued function on the Boolean cube of
dimension $n$, and read each coordinate and each value as $1$ for true and $0$ for false. The real
multilinear extension of $f$ is the polynomial in $\mathbb{R}[X_0, \dots, X_{n-1}]$
$$\sum_{x \in \{0,1\}^n} f(x) \prod_{i < n} \bigl(x_i X_i + (1 - x_i)(1 - X_i)\bigr).$$

For each cube point $x$ the product is its Lagrange basis polynomial: it evaluates to $1$ at $x$
and to $0$ at every other point of $\{0,1\}^n$. Hence the extension agrees with $f$ on
$\{0,1\}^n$, and it is the unique polynomial of degree at most one in each variable that does. -/
noncomputable def multilinearExtension {n : ℕ}
    (f : BoolCube n → Bool) : MvPolynomial (Fin n) ℝ := by
  classical
  exact
  ∑ x : BoolCube n,
    MvPolynomial.C (if f x then (1 : ℝ) else 0) *
      cubeBasis x

/-- **Lagrange basis polynomials on the cube are point indicators.** Let $x$ and $y$ be points
of the Boolean cube of dimension $n$, and identify $y$ with the point of
$\{0,1\}^n \subseteq \mathbb{R}^n$ whose $i$-th coordinate is $1$ when $y_i$ is true and $0$
when it is false. Then the cube basis polynomial of $x$ evaluated at $y$ equals $1$ if $x = y$
and $0$ otherwise. -/
theorem eval_cubeBasis {n : ℕ} (x y : BoolCube n) :
    MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0) (cubeBasis x) =
      if x = y then 1 else 0 := by
  have h (i : Fin n) : MvPolynomial.eval (fun j => if y j then (1 : ℝ) else 0)
      (if x i then MvPolynomial.X i else 1 - MvPolynomial.X i) = if x i = y i then 1 else 0 := by
    cases x i <;> cases hy : y i <;> simp [hy]
  simp [cubeBasis, h, Finset.prod_boole, funext_iff]

/-- **The multilinear extension agrees with its function on the cube.** Let $f$ be a Boolean
function on the Boolean cube of dimension $n$, and let $y$ be a point of the cube, identified
with the point of $\{0,1\}^n \subseteq \mathbb{R}^n$ whose $i$-th coordinate is $1$ when $y_i$
is true and $0$ when it is false. Then the real multilinear extension of $f$ evaluated at $y$
equals $1$ if $f(y)$ is true and $0$ if $f(y)$ is false. -/
theorem eval_multilinearExtension {n : ℕ}
    (f : BoolCube n → Bool) (y : BoolCube n) :
    MvPolynomial.eval (fun i => if y i then (1 : ℝ) else 0)
      (multilinearExtension f) = if f y then 1 else 0 := by
  simp only [multilinearExtension, map_sum, map_mul, MvPolynomial.eval_C, eval_cubeBasis]
  simp

/-- If `f x` is true exactly when `x i` is true for every `i ∈ S`, then the multilinear extension
of `f` is `∏ i ∈ S, X i`. -/
private theorem multilinearExtension_eq_prod {n : ℕ} (f : BoolCube n → Bool) (S : Finset (Fin n))
    (hf : ∀ x, f x = true ↔ ∀ i ∈ S, x i = true) :
    multilinearExtension f = ∏ i ∈ S, MvPolynomial.X i := by
  let g (i : Fin n) (b : Bool) : MvPolynomial (Fin n) ℝ :=
    (if i ∈ S then if b then 1 else 0 else 1) * if b then MvPolynomial.X i else 1 - MvPolynomial.X i
  have h (x : BoolCube n) :
      MvPolynomial.C (if f x then (1 : ℝ) else 0) * cubeBasis x = ∏ i, g i (x i) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_boole]
    simp [cubeBasis, hf, apply_ite MvPolynomial.C]
  simp only [multilinearExtension, h]
  rw [← Fintype.prod_sum]
  simp [g, add_ite]

/-- **Multilinear extension of a constant function.** For every natural number $n$ and every
Boolean value $b$, the real multilinear extension of the constant function $b$ on the Boolean
cube of dimension $n$ is the constant polynomial $1$ if $b$ is true and the constant
polynomial $0$ if $b$ is false. -/
theorem multilinearExtension_const {n : ℕ} (b : Bool) :
    multilinearExtension (n := n) (fun _ => b) =
      MvPolynomial.C (if b then (1 : ℝ) else 0) := by
  cases b
  · simp [multilinearExtension]
  · simpa using multilinearExtension_eq_prod (fun _ : BoolCube n => true) ∅ (by simp)

/-- **Multilinear extension of a coordinate projection.** For every coordinate $i$ of the
Boolean cube of dimension $n$, the real multilinear extension of the projection $x \mapsto x_i$
is the variable $X_i$. -/
theorem multilinearExtension_projection {n : ℕ} (i : Fin n) :
    multilinearExtension (fun x => x i) = MvPolynomial.X i := by
  simpa using multilinearExtension_eq_prod (fun x => x i) {i} (by simp)

/-- **Boolean degree.** Let $f$ be a Boolean-valued function on the Boolean cube in $n$
coordinates, and read true as $1$ and false as $0$. The Boolean degree of $f$ is the total degree
of the multilinear extension of $f$: the real multilinear polynomial in $n$ variables that takes
the value $f(x)$ at every point $x \in \{0,1\}^n$. -/
noncomputable def booleanDegree {n : ℕ}
    (f : BoolCube n → Bool) : ℕ :=
  (multilinearExtension f).totalDegree

/-- **Constant functions have Boolean degree zero.** For every $n \in \mathbb{N}$ and every Boolean
value $b$, the constant function $x \mapsto b$ on the Boolean cube of dimension $n$ has Boolean
degree $0$. -/
theorem booleanDegree_const {n : ℕ} (b : Bool) :
    booleanDegree (n := n) (fun _ => b) = 0 := by
  rw [booleanDegree, multilinearExtension_const]
  cases b <;> simp

/-- **Coordinate projections have Boolean degree one.** For every $n \in \mathbb{N}$ and every
$i < n$, the coordinate projection $x \mapsto x_i$ on the Boolean cube of dimension $n$ has
Boolean degree $1$. -/
theorem booleanDegree_projection {n : ℕ} (i : Fin n) :
    booleanDegree (fun x => x i) = 1 := by
  rw [booleanDegree, multilinearExtension_projection]
  simp

/-- **All-true function.** For $n \in \mathbb{N}$, the all-true function on the Boolean cube of
dimension $n$ is the Boolean AND of all coordinates: it sends $x = (x_0, \dots, x_{n-1})$ to true
exactly when $x_i$ is true for every $i < n$. In dimension $0$ it is constantly true. -/
def allTrueFunction {n : ℕ} (x : BoolCube n) : Bool :=
  decide (∀ i, x i = true)

/-- **Multilinear extension of the AND function.** For every natural number $n$, the real
multilinear extension of the AND function on the Boolean cube of dimension $n$ (true exactly
when every coordinate is true) is the monomial $\prod_{i=0}^{n-1} X_i$. -/
theorem multilinearExtension_allTrue (n : ℕ) :
    multilinearExtension (n := n) allTrueFunction =
      ∏ i : Fin n, MvPolynomial.X i := by
  apply multilinearExtension_eq_prod
  simp [allTrueFunction]

/-- **The two-bit AND has Boolean degree two.** The all-true function on the Boolean cube of
dimension $2$, $(x_0, x_1) \mapsto x_0 \wedge x_1$, has Boolean degree $2$; that is, its real
multilinear extension has total degree $2$. -/
theorem booleanDegree_allTrue_two :
    booleanDegree (allTrueFunction (n := 2)) = 2 := by
  rw [booleanDegree, multilinearExtension_allTrue, Fin.prod_univ_two]
  simp [MvPolynomial.X, Finsupp.sum_add_index]

private theorem sum_ind_pow_mul_cubeChi_eq_zero {n : ℕ} (m : Fin n →₀ ℕ)
    (S : Finset (Fin n)) (hS : m.sum (fun _ e => e) < S.card) :
    (∑ x : BoolCube n,
      (∏ i, (if x i then (1 : ℝ) else 0) ^ m i) * cubeChi n S x) = 0 := by
  obtain ⟨i, hiS, hi⟩ : ∃ i ∈ S, m i < 1 := Finset.exists_lt_of_sum_lt <|
    (Finset.sum_le_sum_of_ne_zero fun j _ hj => Finsupp.mem_support_iff.2 hj).trans_lt
      (hS.trans_eq (Finset.card_eq_sum_ones S))
  let g (i : Fin n) (b : Bool) : ℝ := (if b then 1 else 0) ^ m i * if i ∈ S then cubeVal b else 1
  have h (x : BoolCube n) :
      (∏ i, (if x i then (1 : ℝ) else 0) ^ m i) * cubeChi n S x = ∏ i, g i (x i) := by
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, cubeChi]
  simp only [h]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, Nat.lt_one_iff.1 hi, hiS])

/-- **Fourier degree is at most Boolean degree.** Let $f$ be a Boolean function on the Boolean
cube of dimension $n$, and let $g$ be the real function with $g(x) = 1$ if $f(x)$ is true and
$g(x) = 0$ otherwise. Then $g$ has Fourier degree at most the Boolean degree of $f$: every
Fourier coefficient $\hat g(S)$ with $|S|$ greater than the total degree of the multilinear
extension of $f$ vanishes. -/
theorem multilinearDegreeLE_indicator {n : ℕ} (f : BoolCube n → Bool) :
    MultilinearDegreeLE n (fun x => if f x then (1 : ℝ) else 0)
      (booleanDegree f) := by
  refine fun S hS => div_eq_zero_iff.2 (.inl ?_)
  simp only [← eval_multilinearExtension f, MvPolynomial.eval_eq', Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [← Finset.mul_sum, sum_ind_pow_mul_cubeChi_eq_zero m S
    ((MvPolynomial.le_totalDegree hm).trans_lt hS), mul_zero]

section FinsetFourier

variable {ι : Type*} [DecidableEq ι]

/-- The Fourier character on the subset lattice: `χ_S(T) = (−1)^|S ∩ T|`.
This is the `Finset`-indexed form of the uniform-cube transform;
`fourierChar_eq_cubeChi` identifies it with the canonical `cubeChi`
after reindexing. -/
noncomputable def fourierChar (S T : Finset ι) : ℝ :=
  (-1 : ℝ) ^ (S ∩ T).card

/-- The Fourier coefficient `f̂(S)`: the uniform average of `f · χ_S`
over the cube. `fourierCoeff_eq_boolFourierCoeff` identifies it with
the canonical `boolFourierCoeff` after reindexing. -/
noncomputable def fourierCoeff (E : Finset ι) (f : Finset ι → ℝ)
    (S : Finset ι) : ℝ :=
  (∑ U ∈ E.powerset, f U * fourierChar S U) / 2 ^ E.card

/-- The `n`-cube has `2 ^ n` points. -/
theorem card_boolCube (n : ℕ) : Fintype.card (BoolCube n) = 2 ^ n := by
  simp

/-- Subsets of `E` are indicator functions on `E` (members read `false`,
matching `cubeVal false = -1`). -/
noncomputable def powersetEquivIndicator (E : Finset ι) :
    ↥E.powerset ≃ (↥E → Bool) where
  toFun S i := decide (i.val ∉ S.val)
  invFun b :=
    ⟨E.filter (fun a => if h : a ∈ E then b ⟨a, h⟩ = false else False),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S := by
    obtain ⟨T, hT⟩ := S
    have hsub : T ⊆ E := Finset.mem_powerset.mp hT
    refine Subtype.ext ?_
    change E.filter (fun a =>
      if _h : a ∈ E then decide (a ∉ T) = false else False) = T
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨haE, hdec⟩
      rw [dite_eq_left haE] at hdec
      revert hdec
      by_cases haT : a ∈ T
      · intro _; exact haT
      · intro hdec; simp [haT] at hdec
    · intro haT
      refine ⟨hsub haT, ?_⟩
      rw [dite_eq_left (hsub haT)]
      show decide (a ∉ T) = false
      simp [haT]
  right_inv b := by
    funext i
    change decide (i.val ∉ E.filter
      (fun a => if h : a ∈ E then b ⟨a, h⟩ = false else False)) = b i
    have h2 : (i.val ∈ E ∧
          (if h : i.val ∈ E then b ⟨i.val, h⟩ = false else False))
        ↔ b i = false := by
      constructor
      · rintro ⟨-, hite⟩
        rw [dite_eq_left i.property] at hite
        exact hite
      · intro hbi
        refine ⟨i.property, ?_⟩
        rw [dite_eq_left i.property]
        exact hbi
    have hmem : (i.val ∉ E.filter
          (fun a => if h : a ∈ E then b ⟨a, h⟩ = false else False))
        ↔ b i = true := by
      simp only [Finset.mem_filter, h2]
      cases b i <;> simp
    simp only [hmem]
    cases b i <;> simp

/-- The cube over `E`, reindexed by `Fin E.card`. -/
noncomputable def powersetEquivBoolCube (E : Finset ι) :
    ↥E.powerset ≃ BoolCube E.card :=
  (powersetEquivIndicator E).trans
    ((Finset.equivFin E).arrowCongr (Equiv.refl Bool))

/-- Applying the reindexing equivalence reads off subset membership. -/
theorem powersetEquivBoolCube_apply (E : Finset ι) (T : Finset ι)
    (hT : T ∈ E.powerset) (j : Fin E.card) :
    powersetEquivBoolCube E ⟨T, hT⟩ j
      = decide (((Finset.equivFin E).symm j).val ∉ T) := rfl

/-- Reindex a sub-cube of `E` as a `Fin`-indexed set. -/
noncomputable def reindexFinset (E S : Finset ι) (hS : S ⊆ E) :
    Finset (Fin E.card) :=
  S.attach.map
    ⟨fun a => Finset.equivFin E ⟨a.val, hS a.property⟩,
      fun a b h => by
        have h' := (Finset.equivFin E).injective h
        simp only [Subtype.mk.injEq] at h'
        exact Subtype.ext h'⟩

/-- Decode a `Fin`-indexed cube point back to a subset of `E`. -/
noncomputable def decodeBoolCube (E : Finset ι) (x : BoolCube E.card) :
    Finset ι :=
  ((powersetEquivBoolCube E).symm x).val

/-- Decoding after encoding is the identity. -/
@[simp] theorem decode_encode (E : Finset ι) (T : Finset ι)
    (hT : T ∈ E.powerset) :
    decodeBoolCube E (powersetEquivBoolCube E ⟨T, hT⟩) = T := by
  simp [decodeBoolCube]

/-- `χ_S(T)` is the product over `a ∈ S` of `-1` if `a ∈ T` and `1` otherwise. -/
private theorem fourierChar_eq_prod (S T : Finset ι) :
    fourierChar S T = ∏ a ∈ S, if a ∈ T then (-1 : ℝ) else 1 := by
  simp [fourierChar]

/-- Reindexing identifies `fourierChar` with the canonical `cubeChi`. -/
theorem fourierChar_eq_cubeChi (E : Finset ι) (S T : Finset ι)
    (hS : S ⊆ E) (hT : T ∈ E.powerset) :
    fourierChar S T
      = cubeChi E.card (reindexFinset E S hS)
        (powersetEquivBoolCube E ⟨T, hT⟩) := by
  rw [fourierChar_eq_prod, ← Finset.prod_attach, cubeChi, reindexFinset, Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ => ?_
  change _ = cubeVal (decide ((E.equivFin.symm (E.equivFin ⟨a, hS a.2⟩)).1 ∉ T))
  by_cases h : a.1 ∈ T <;> simp [h]

/-- Reindexing identifies `fourierCoeff` with the canonical
`boolFourierCoeff`. -/
theorem fourierCoeff_eq_boolFourierCoeff (E : Finset ι)
    (f : Finset ι → ℝ) (S : Finset ι) (hS : S ⊆ E) :
    fourierCoeff E f S
      = boolFourierCoeff E.card (fun x => f (decodeBoolCube E x))
        (reindexFinset E S hS) := by
  rw [fourierCoeff, boolFourierCoeff, card_boolCube, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.sum_coe_sort]
  congr 1
  exact Fintype.sum_equiv (powersetEquivBoolCube E) _ _ fun ⟨T, hT⟩ => by
    rw [decode_encode, fourierChar_eq_cubeChi E S T hS hT]

section FourierLaws

/-- **Inserting a fresh character coordinate reverses its sign.** For $v\in V$ and
$v\notin S$, the character $\chi_V$ takes opposite values at $S$ and $S\cup\{v\}$.

Source: immediate from the subset-character definition $(-1)^{|V\cap S|}$. -/
public theorem fourierChar_insert_of_mem_of_notMem (V S : Finset ι) (v : ι)
    (hvV : v ∈ V) (hvS : v ∉ S) :
    fourierChar V (insert v S) = -fourierChar V S := by
  simp [fourierChar, hvV, hvS, pow_succ]

/-- Orthogonality over the characters: for `U, T ⊆ E`, the sum of `χ_S(U) χ_S(T)` over `S ⊆ E`
is `2 ^ |E|` if `U = T` and `0` otherwise. -/
private theorem sum_fourierChar_mul {E U T : Finset ι} (hU : U ∈ E.powerset)
    (hT : T ∈ E.powerset) :
    ∑ S ∈ E.powerset, fourierChar S U * fourierChar S T
      = if U = T then (2 ^ E.card : ℝ) else 0 := by
  rw [Finset.mem_powerset] at hU hT
  simp only [fourierChar_eq_prod, ← Finset.prod_mul_distrib, ← Finset.prod_one_add]
  split_ifs with h
  · subst h
    exact Finset.prod_eq_pow_card fun a _ => by split_ifs <;> norm_num
  · obtain ⟨a, ha⟩ := Finset.symmDiff_nonempty.2 h
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Finset.mem_symmDiff.1 ha
    · exact Finset.prod_eq_zero (hU h₁) (by simp [h₁, h₂])
    · exact Finset.prod_eq_zero (hT h₁) (by simp [h₁, h₂])

/-- Fourier inversion on the cube. -/
public theorem fourier_inversion (E : Finset ι) (f : Finset ι → ℝ)
    (T : Finset ι) (hT : T ∈ E.powerset) :
    f T = ∑ S ∈ E.powerset, fourierCoeff E f S * fourierChar S T := by
  simp only [fourierCoeff, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, eq_div_iff (by positivity), Finset.sum_congr rfl fun U hU => by
    rw [← Finset.mul_sum, sum_fourierChar_mul hU hT]]
  simp [Finset.mem_powerset.1 hT]

/-- Plancherel on the cube: the mean square equals the sum of squared
Fourier coefficients. -/
public theorem fourier_plancherel (E : Finset ι) (f : Finset ι → ℝ) :
    (∑ T ∈ E.powerset, f T ^ 2) / 2 ^ E.card
      = ∑ S ∈ E.powerset, fourierCoeff E f S ^ 2 := by
  have h (T) (hT : T ∈ E.powerset) :
      f T ^ 2 = ∑ S ∈ E.powerset, fourierCoeff E f S * (f T * fourierChar S T) := by
    simp only [mul_left_comm _ (f T), ← Finset.mul_sum, ← fourier_inversion E f T hT, sq]
  rw [Finset.sum_congr rfl h, Finset.sum_comm, Finset.sum_div]
  simp only [← Finset.mul_sum, mul_div_assoc, sq, fourierCoeff]

end FourierLaws

end FinsetFourier

end BooleanCube
