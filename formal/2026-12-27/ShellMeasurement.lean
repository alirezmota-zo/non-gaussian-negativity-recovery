import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Finite-support collective measurement bounds for the coherent shell.
Companion to Ali Reza Motavalli, Sharp moment thresholds and optical recovery
of non-Gaussian logarithmic negativity. Formal development assisted by OpenAI Codex.
-/
noncomputable section
namespace ShellMeasurement
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Schatten 1-norm defined by the genuine positive matrix square root. -/
def traceNorm (A : Matrix ι ι ℂ) : ℝ := (CFC.abs A).trace.re

/-- Real wave functions embedded in a complex Hilbert space. -/
def outer (x y : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (fun i => (x i : ℂ)) (fun i => (y i : ℂ))

def diff (x y : ι → ℝ) : Matrix ι ι ℂ := outer x x - outer y y

omit [DecidableEq ι] in
theorem outer_mul (x y u v : ι → ℝ) :
    outer x y * outer u v = ((y ⬝ᵥ u : ℝ) : ℂ) • outer x v := by
  simp [outer, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, dotProduct]

omit [DecidableEq ι] in
theorem outer_trace (x y : ι → ℝ) : (outer x y).trace = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [outer, dotProduct]

omit [DecidableEq ι] [Fintype ι] in
theorem diff_hermitian (x y : ι → ℝ) : (diff x y).IsHermitian := by
  rw [Matrix.IsHermitian, diff, Matrix.conjTranspose_sub]
  simp [outer, Matrix.conjTranspose_vecMulVec, Pi.star_def]

omit [DecidableEq ι] in
theorem diff_traceless (x y : ι → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    (diff x y).trace = 0 := by
  rw [diff, Matrix.trace_sub, outer_trace, outer_trace, hx, hy, sub_self]

omit [DecidableEq ι] in
theorem diff_square_trace (x y : ι → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    (diff x y * diff x y).trace = ((2 * (1 - (x ⬝ᵥ y) ^ 2) : ℝ) : ℂ) := by
  simp only [diff, sub_mul, mul_sub, outer_mul, Matrix.trace_sub, Matrix.trace_smul,
    outer_trace, hx, hy, dotProduct_comm y x, smul_eq_mul]
  push_cast
  ring

omit [DecidableEq ι] in
theorem diff_cube (x y : ι → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    diff x y * diff x y * diff x y =
    ((1 - (x ⬝ᵥ y) ^ 2 : ℝ) : ℂ) • diff x y := by
  simp only [diff, sub_mul, mul_sub, outer_mul, smul_mul_assoc, smul_smul,
    hx, hy, dotProduct_comm y x, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul,
    pow_two, one_smul, sub_smul, smul_sub]
  abel

theorem pure_trace_norm (x y : ι → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (h : 0 ≤ 1 - (x ⬝ᵥ y) ^ 2) :
    traceNorm (diff x y) = 2 * Real.sqrt (1 - (x ⬝ᵥ y) ^ 2) := by
  let A := diff x y
  let t := Real.sqrt (1 - (x ⬝ᵥ y) ^ 2)
  have he : t ^ 2 = 1 - (x ⬝ᵥ y) ^ 2 := Real.sq_sqrt h
  have hs : (A * A).trace = ((2 * t ^ 2 : ℝ) : ℂ) := by
    rw [he, diff_square_trace x y hx hy]
  have ha : Aᴴ = A := diff_hermitian x y
  have hz : 0 ≤ A * A := by
    simpa only [ha] using (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  change traceNorm A = 2 * t
  by_cases ht : t = 0
  · have h0 : A = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by rw [ha, hs, ht]; simp)
    simp [traceNorm, h0, ht]
  have h3 : A * A * A = (t : ℂ) ^ 2 • A := by
    rw [← Complex.ofReal_pow, he, diff_cube x y hx hy]
  have hp : 0 ≤ (t : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.nonneg_iff]
    exact ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), rfl⟩
  have habs : CFC.abs A = (t : ℂ)⁻¹ • (A * A) := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, ha,
      CFC.sqrt_eq_iff _ _ hz (hz.posSemidef.smul hp).nonneg, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_assoc, h3, smul_mul_assoc, smul_smul, smul_smul]
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [show (t : ℂ)⁻¹ * (t : ℂ)⁻¹ * (t : ℂ)^2 = 1 by field_simp, one_smul]
  rw [traceNorm, habs, Matrix.trace_smul, hs, smul_eq_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp

#print axioms outer_mul
#print axioms outer_trace
#print axioms diff_hermitian
#print axioms diff_traceless
#print axioms diff_square_trace
#print axioms diff_cube
#print axioms pure_trace_norm


/-- A positive effect has nonnegative pairing with a positive matrix. -/
theorem trace_pair_nonneg (A B : Matrix ι ι ℂ) (ha : A.PosSemidef)
    (hb : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have hp := ha.conjTranspose_mul_mul_same (CFC.sqrt B)
  have hh := (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq
  have ht := hp.trace_nonneg
  rw [Matrix.trace_mul_cycle, hh, CFC.sqrt_mul_sqrt_self B hb.nonneg,
    Matrix.trace_mul_comm] at ht
  exact (Complex.nonneg_iff.mp ht).1

/-- Trace distance controls every event of an arbitrary collective measurement. -/
theorem event_bound (D E : Matrix ι ι ℂ) (hd : D.IsHermitian) (ht : D.trace = 0)
    (he : E.PosSemidef) (hf : (1 - E).PosSemidef) :
    |(D * E).trace.re| ≤ traceNorm D / 2 := by
  have hs := Matrix.isHermitian_iff_isSelfAdjoint.mp hd
  have hp : (CFC.abs D + D).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, CFC.abs_add_self D hs, two_smul]
    exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)
  have hn : (CFC.abs D - D).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef, CFC.abs_sub_self D hs, two_smul]
    exact add_nonneg (CFC.negPart_nonneg _) (CFC.negPart_nonneg _)
  have h₁ := trace_pair_nonneg _ _ hp he
  have h₂ := trace_pair_nonneg _ _ hn he
  have h₃ := trace_pair_nonneg _ _ hp hf
  have h₄ := trace_pair_nonneg _ _ hn hf
  simp only [mul_sub, mul_one, add_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, ht, Complex.zero_re] at h₁ h₂ h₃ h₄
  unfold traceNorm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Tensor power of a finite-support wave function, indexed by words of length N. -/
def copies (N : ℕ) (x : ι → ℝ) (a : Fin N → ι) : ℝ := ∏ i, x (a i)

omit [DecidableEq ι] in
theorem tensor_inner (x y : ι → ℝ) (N : ℕ) :
    copies N x ⬝ᵥ copies N y = (x ⬝ᵥ y) ^ N := by
  classical
  have h := Fintype.prod_sum (ι := Fin N) (κ := fun _ => ι) (fun _ i => x i * y i)
  simpa [copies, dotProduct, Finset.prod_mul_distrib] using h.symm

/-- The shell parameter t controls the exact trace norm of the N-copy difference. -/
theorem copies_trace (x y : ι → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (t : ℝ) (ho : (x ⬝ᵥ y) ^ 2 = 1 - t ^ 2) (N : ℕ) :
    traceNorm (diff (copies N x) (copies N y)) = 2 * Real.sqrt (1 - (1 - t ^ 2) ^ N) := by
  have hs : (copies N x ⬝ᵥ copies N y) ^ 2 = (1 - t ^ 2) ^ N := by
    rw [tensor_inner, ← pow_mul, Nat.mul_comm, pow_mul, ho]
  have ha : 0 ≤ 1 - (1 - t ^ 2) ^ N :=
    sub_nonneg.mpr (pow_le_one₀ (by rw [← ho]; positivity) (sub_le_self _ (sq_nonneg _)))
  rw [pure_trace_norm, hs]
  · rw [tensor_inner, hx, one_pow]
  · rw [tensor_inner, hy, one_pow]
  · rwa [hs]

theorem shell_bernoulli (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Real.sqrt (1 - (1 - t ^ 2) ^ N) ≤ Real.sqrt N * t := by
  have ha := one_add_mul_le_pow (a := -(t ^ 2)) (by nlinarith) N
  rw [← sub_eq_add_neg] at ha
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  rw [Real.sq_sqrt (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (by nlinarith)

#print axioms trace_pair_nonneg
#print axioms event_bound
#print axioms tensor_inner
#print axioms copies_trace
#print axioms shell_bernoulli


/-- The represented amplitudes are on the matched Schmidt support. The
additional basis label none is the vacuum and each some j is one shell label. -/
abbrev Label (D : ℕ) := Option (Fin D)

def vacuum (D : ℕ) : Label D → ℝ
  | none => 1
  | some _ => 0

def shell (D : ℕ) (t : ℝ) : Label D → ℝ
  | none => Real.sqrt (1 - t ^ 2)
  | some _ => t / Real.sqrt D

theorem vacuum_norm (D : ℕ) : vacuum D ⬝ᵥ vacuum D = 1 := by
  simp [dotProduct, Fintype.sum_option, vacuum]

theorem shell_norm (D : ℕ) (hd : 0 < D) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    shell D t ⬝ᵥ shell D t = 1 := by
  have hz : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hd' : (D : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, Fintype.sum_option, shell, ← sq, Real.sq_sqrt hz, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg D), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem shell_overlap (D : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (vacuum D ⬝ᵥ shell D t) ^ 2 = 1 - t ^ 2 := by
  have hz : 0 ≤ 1 - t ^ 2 := by nlinarith
  simp [dotProduct, Fintype.sum_option, shell, vacuum, Real.sq_sqrt hz]

theorem shell_trace (D : ℕ) (hd : 0 < D) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    traceNorm (diff (vacuum D) (shell D t)) = 2 * t := by
  rw [pure_trace_norm _ _ (vacuum_norm D) (shell_norm D hd t ht hu),
    shell_overlap D t ht hu, sub_sub_cancel, Real.sqrt_sq ht]
  rw [shell_overlap D t ht hu, sub_sub_cancel]
  exact sq_nonneg _

/-- The compressed effect E may include all N copies and both parties jointly.
No tensor factorization is imposed on E. -/
theorem shell_event (D : ℕ) (hd : 0 < D) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (N : ℕ)
    (E : Matrix (Fin N → Label D) (Fin N → Label D) ℂ)
    (he : E.PosSemidef) (hf : (1 - E).PosSemidef) :
    |(diff (copies N (vacuum D)) (copies N (shell D t)) * E).trace.re| ≤
      Real.sqrt (1 - (1 - t ^ 2) ^ N) ∧
    Real.sqrt (1 - (1 - t ^ 2) ^ N) ≤ Real.sqrt N * t := by
  refine ⟨?_, shell_bernoulli N t ht hu⟩
  have hv : copies N (vacuum D) ⬝ᵥ copies N (vacuum D) = 1 := by
    rw [tensor_inner, vacuum_norm, one_pow]
  have hs : copies N (shell D t) ⬝ᵥ copies N (shell D t) = 1 := by
    rw [tensor_inner, shell_norm D hd t ht hu, one_pow]
  have h := event_bound _ E (diff_hermitian _ _) (diff_traceless _ _ hv hs) he hf
  rw [copies_trace _ _ (vacuum_norm D) (shell_norm D hd t ht hu) t
    (shell_overlap D t ht hu)] at h
  linarith

/-- A collective measurement restricted to a finite-dimensional support. -/
structure Measurement (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] where
  effect : κ → Matrix ι ι ℂ
  positive : ∀ k, (effect k).PosSemidef
  complete : ∑ k, effect k = 1

variable {κ : Type*} [Fintype κ]

def born (M : Measurement ι κ) (x : ι → ℝ) (k : κ) : ℝ :=
  (outer x x * M.effect k).trace.re

omit [DecidableEq ι] in
theorem outer_positive (x : ι → ℝ) : (outer x x).PosSemidef := by
  let A := Matrix.replicateRow Unit (fun i => (x i : ℂ))
  have h : Aᴴ * A = outer x x := by
    ext i j
    simp [A, Matrix.mul_apply, outer, Matrix.vecMulVec_apply]
  rw [← h]
  exact Matrix.posSemidef_conjTranspose_mul_self A

theorem born_nonneg (M : Measurement ι κ) (x : ι → ℝ) (k : κ) :
    0 ≤ born M x k :=
  trace_pair_nonneg _ _ (outer_positive x) (M.positive k)

theorem born_sum (M : Measurement ι κ) (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) :
    ∑ k, born M x k = 1 := by
  unfold born
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, M.complete,
    mul_one, outer_trace, hx, Complex.ofReal_re]

#print axioms vacuum_norm
#print axioms shell_norm
#print axioms shell_overlap
#print axioms shell_trace
#print axioms shell_event
#print axioms outer_positive
#print axioms born_nonneg
#print axioms born_sum


/-- Countable measurement events are modeled by individual effects above.
This section sums an arbitrary finite set of outcomes to form one effect. -/
theorem event_effect (M : Measurement ι κ) (S : Finset κ) :
    (∑ k ∈ S, M.effect k).PosSemidef ∧ (1 - ∑ k ∈ S, M.effect k).PosSemidef := by
  classical
  have hp (T : Finset κ) : 0 ≤ ∑ k ∈ T, M.effect k :=
    Finset.sum_nonneg fun k _ => (M.positive k).nonneg
  have hh := Finset.sum_add_sum_compl S M.effect
  rw [M.complete] at hh
  rw [← eq_sub_of_add_eq' hh]
  exact ⟨(hp S).posSemidef, (hp _).posSemidef⟩

theorem event_sum (M : Measurement ι κ) (x y : ι → ℝ) (S : Finset κ) :
    (∑ k ∈ S, (born M x k - born M y k)) =
    (diff x y * ∑ k ∈ S, M.effect k).trace.re := by
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [diff, sub_mul, Matrix.trace_sub, Complex.sub_re]
  rfl

def tv (p q : κ → ℝ) : ℝ := (∑ k, |p k - q k|) / 2

theorem tv_event (p q : κ → ℝ) (hp : ∑ k, p k = 1) (hq : ∑ k, q k = 1) :
    tv p q = ∑ k ∈ Finset.univ.filter (fun i => q i ≤ p i), (p k - q k) := by
  have he (k : κ) : |p k - q k| =
      2 * (if q k ≤ p k then p k - q k else 0) - (p k - q k) := by
    split
    · rename_i h
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rename_i h
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  rw [tv, Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp, hq]
  ring

/-- Total variation for the full finite outcome law of any collective POVM. -/
theorem shell_tv (D : ℕ) (hd : 0 < D) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (N : ℕ)
    (M : Measurement (Fin N → Label D) κ) :
    tv (born M (copies N (vacuum D))) (born M (copies N (shell D t))) ≤
      Real.sqrt (1 - (1 - t ^ 2) ^ N) ∧
    Real.sqrt (1 - (1 - t ^ 2) ^ N) ≤ Real.sqrt N * t := by
  have hv : copies N (vacuum D) ⬝ᵥ copies N (vacuum D) = 1 := by
    rw [tensor_inner, vacuum_norm, one_pow]
  have hs : copies N (shell D t) ⬝ᵥ copies N (shell D t) = 1 := by
    rw [tensor_inner, shell_norm D hd t ht hu, one_pow]
  rw [tv_event _ _ (born_sum M _ hv) (born_sum M _ hs), event_sum]
  refine ⟨(le_abs_self _).trans ?_, shell_bernoulli N t ht hu⟩
  exact (shell_event D hd t ht hu N _ (event_effect M _).1 (event_effect M _).2).1

def risk (p estimator : κ → ℝ) (target : ℝ) : ℝ :=
  ∑ k, p k * |estimator k - target|

/-- Two-point absolute risk lower bound without restrictions on the estimator. -/
theorem risk_sum (p q : κ → ℝ) (hp : ∑ k, p k = 1) (hq : ∑ k, q k = 1)
    (hp0 : ∀ k, 0 ≤ p k) (hq0 : ∀ k, 0 ≤ q k) (f : κ → ℝ) (a b : ℝ) :
    |a - b| * (1 - tv p q) ≤ risk p f a + risk q f b := by
  have hm : 1 - tv p q = ∑ k, min (p k) (q k) := by
    have he (k : κ) : |p k - q k| = p k + q k - 2 * min (p k) (q k) := by
      rcases le_total (p k) (q k) with h|h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    unfold tv
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq, ← Finset.mul_sum]
    ring
  rw [hm, Finset.mul_sum, risk, risk, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm]
  have ht : |a - b| ≤ |f k - a| + |f k - b| := by
    rw [abs_sub_comm (f k) a]
    exact abs_sub_le _ _ _
  apply (mul_le_mul_of_nonneg_left ht (le_min (hp0 k) (hq0 k))).trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

#print axioms event_effect
#print axioms event_sum
#print axioms tv_event
#print axioms shell_tv
#print axioms risk_sum


/-- The underlying bipartite Schmidt support with matched basis labels. -/
def matched (x : ι → ℝ) (i : ι × ι) : ℝ := if i.1 = i.2 then x i.1 else 0

def partialTranspose (A : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun i j => A (j.1, i.2) (i.1, j.2)

def ptPure (x : ι → ℝ) : Matrix (ι × ι) (ι × ι) ℂ :=
  partialTranspose (outer (matched x) (matched x))

def schmidtProducts (x : ι → ℝ) (i : ι × ι) : ℂ := ↑(x i.1 * x i.2)

omit [Fintype ι] in
theorem pt_entry (x : ι → ℝ) (i j : ι × ι) :
    ptPure x i j = if j = i.swap then schmidtProducts x i else 0 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,d⟩ := j
  by_cases h₁ : c = b <;> by_cases h₂ : a = d <;>
    simp [ptPure, partialTranspose, outer, Matrix.vecMulVec_apply, matched,
      schmidtProducts, h₁, h₂, Ne.symm, eq_comm, mul_comm]

theorem pt_square (x : ι → ℝ) :
    (ptPure x)ᴴ * ptPure x = diagonal (schmidtProducts x) * diagonal (schmidtProducts x) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
  · simp only [Matrix.conjTranspose_apply, pt_entry, Prod.swap_swap, ite_true,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases he : i = j
    · subst j
      simp [schmidtProducts, mul_comm]
    · simp [he, Ne.symm he]
  · intro k _ hk
    have hn : i ≠ k.swap := fun e => hk (by rw [e, Prod.swap_swap])
    simp [Matrix.conjTranspose_apply, pt_entry, hn]
  · simp

theorem pt_trace_norm (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    traceNorm (ptPure x) = (∑ i, x i) ^ 2 := by
  have hd : (diagonal (schmidtProducts x)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    exact Complex.nonneg_iff.mpr ⟨mul_nonneg (hx i.1) (hx i.2), rfl⟩
  have hh : CFC.abs (ptPure x) = diagonal (schmidtProducts x) := by
    rw [CFC.abs, Matrix.star_eq_conjTranspose, CFC.sqrt_eq_iff _ _
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg hd.nonneg, pt_square]
  rw [traceNorm, hh, Matrix.trace_diagonal, Fintype.sum_prod_type, Complex.re_sum,
    sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Finset.mul_sum]
  rfl

def logNeg (x : ι → ℝ) : ℝ := Real.log (traceNorm (ptPure x))

theorem vacuum_negativity (D : ℕ) : logNeg (vacuum D) = 0 := by
  have h : ∀ i, 0 ≤ vacuum D i := by intro i; cases i <;> simp [vacuum]
  simp [logNeg, pt_trace_norm _ h, Fintype.sum_option, vacuum]

theorem shell_negativity (D : ℕ) (hd : 0 < D) (t : ℝ) (ht : 0 ≤ t) :
    logNeg (shell D t) =
      2 * Real.log (Real.sqrt (1 - t ^ 2) + t * Real.sqrt D) := by
  have h : ∀ i, 0 ≤ shell D t i := by
    intro i
    cases i <;> simp only [shell] <;> positivity
  have he : (D : ℝ) * (t / Real.sqrt D) = t * Real.sqrt D := by
    have hs : Real.sqrt D ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg D)]
    ring
  rw [logNeg, pt_trace_norm _ h, Real.log_pow, Fintype.sum_option]
  simp [shell, he]

/-- The finite-outcome collective lower bound in the coherent shell experiment.
No input relation between the two outcome laws is assumed. -/
theorem shell_risk (D : ℕ) (hd : 0 < D) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (N : ℕ)
    (M : Measurement (Fin N → Label D) κ) (f : κ → ℝ) :
    |2 * Real.log (Real.sqrt (1 - t ^ 2) + t * Real.sqrt D)| *
        (1 - Real.sqrt N * t) / 2 ≤
      max (risk (born M (copies N (vacuum D))) f (logNeg (vacuum D)))
          (risk (born M (copies N (shell D t))) f (logNeg (shell D t))) := by
  have hv : copies N (vacuum D) ⬝ᵥ copies N (vacuum D) = 1 := by
    rw [tensor_inner, vacuum_norm, one_pow]
  have hs : copies N (shell D t) ⬝ᵥ copies N (shell D t) = 1 := by
    rw [tensor_inner, shell_norm D hd t ht hu, one_pow]
  have hr := risk_sum _ _ (born_sum M _ hv) (born_sum M _ hs)
    (born_nonneg M _) (born_nonneg M _) f (logNeg (vacuum D)) (logNeg (shell D t))
  have hh := shell_tv D hd t ht hu N M
  have hgap := (mul_le_mul_of_nonneg_left (sub_le_sub_left (hh.1.trans hh.2) 1)
    (abs_nonneg _)).trans hr
  rw [vacuum_negativity, shell_negativity D hd t ht] at hgap ⊢
  rw [zero_sub, abs_neg] at hgap
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (hgap.trans (by rw [mul_two]; exact add_le_add (le_max_left _ _) (le_max_right _ _)))

#print axioms pt_entry
#print axioms pt_square
#print axioms pt_trace_norm
#print axioms vacuum_negativity
#print axioms shell_negativity
#print axioms shell_risk


/-- Moment budget on the matched support. The only assumption on the weight
is the vacuum value and the common upper bound on shell labels. -/
theorem shell_moment (D : ℕ) (hd : 0 < D) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (w : Label D → ℝ) (B M : ℝ) (hv : w none = 1) (hs : ∀ j, w (some j) ≤ B)
    (hcap : t ^ 2 * B ≤ M - 1) :
    ∑ i, w i * (shell D t i) ^ 2 ≤ M := by
  have hnorm := shell_norm D hd t ht hu
  have hz : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hmass : ∑ i : Fin D, shell D t (some i) ^ 2 = t ^ 2 := by
    rw [dotProduct, Fintype.sum_option] at hnorm
    simp only [← sq, shell, Real.sq_sqrt hz] at hnorm
    simp only [shell]
    linarith
  rw [Fintype.sum_option, hv, one_mul, shell, Real.sq_sqrt hz]
  have hsum : (∑ j, w (some j) * (shell D t (some j)) ^ 2) ≤ B * t ^ 2 := by
    conv_rhs => rw [← hmass, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hs j) (sq_nonneg _)
  linarith [sq_nonneg t]

/-- Explicit shell count and occupancy bound for the d matched coordinates. -/
theorem shell_labels (d L : ℕ) :
    Fintype.card (Fin d → Fin L) = L ^ d ∧
    ∀ a : Fin d → Fin L, 2 * ∑ i, (L + (a i).val) ≤ 4 * d * L := by
  constructor
  · simp
  · intro a
    have h : (∑ i, (L + (a i).val)) ≤ ∑ _ : Fin d, (L + L) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add_left (a i).isLt.le L
    calc
      _ ≤ 2 * ∑ _ : Fin d, (L + L) := Nat.mul_le_mul_left _ h
      _ = _ := by simp; ring

#print axioms shell_moment
#print axioms shell_labels

end ShellMeasurement
