import ShellMeasurement

/-! Finite blocks with large logarithmic negativity when the sum of
inverse weights diverges. The none label is reserved for vacuum. -/
set_option autoImplicit false
noncomputable section
namespace ShellMeasurement
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix
variable {ι : Type*}

def ground : Option ι → ℝ
  | none => 1
  | some _ => 0

def level (w : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => w i

variable [Fintype ι] (w : ι → ℝ)

def tailSum := ∑ i, (w i)⁻¹
def amp (c : ℝ) (i : ι) := (c / Real.sqrt (tailSum w)) * (w i)⁻¹
def tailMass (c : ℝ) := ∑ i, (amp w c i)^2

def weighted (c : ℝ) : Option ι → ℝ
  | none => Real.sqrt (1 - tailMass w c)
  | some i => amp w c i

variable {w} {c : ℝ}

theorem amp_weight (hw : ∀ i, 1 ≤ w i) (hs : 0 < tailSum w) (c : ℝ) :
    ∑ i, w i * (amp w c i)^2 = c^2 := by
  calc
    _ = ∑ i, (c^2 / tailSum w) * (w i)⁻¹ := by
      apply sum_congr rfl
      intro i _
      have hi : 0 < w i := by linarith [hw i]
      unfold amp
      rw [mul_pow, div_pow, Real.sq_sqrt hs.le]
      field_simp
    _ = _ := by
      rw [← mul_sum]
      exact div_mul_cancel₀ _ hs.ne'

theorem mass_le (hw : ∀ i, 1 ≤ w i) (hs : 0 < tailSum w) (c : ℝ) :
    tailMass w c ≤ c^2 := by
  refine le_trans ?_ (amp_weight hw hs c).le
  exact sum_le_sum (fun i _ => le_mul_of_one_le_left (sq_nonneg _) (hw i))

theorem ground_norm : (ground (ι := ι)) ⬝ᵥ ground = 1 := by
  simp [dotProduct, Fintype.sum_option, ground]

theorem weighted_norm (hq : tailMass w c ≤ 1) : weighted w c ⬝ᵥ weighted w c = 1 := by
  simp only [dotProduct, Fintype.sum_option, weighted, Real.mul_self_sqrt (sub_nonneg.mpr hq)]
  simp only [tailMass, sq, sub_add_cancel]

theorem amplitude_overlap (hq : tailMass w c ≤ 1) :
    (ground ⬝ᵥ weighted w c)^2 = 1 - (Real.sqrt (tailMass w c))^2 := by
  have h0 : 0 ≤ tailMass w c := sum_nonneg fun _ _ => sq_nonneg _
  simp [dotProduct, Fintype.sum_option, ground, weighted, Real.sq_sqrt h0,
    Real.sq_sqrt (sub_nonneg.mpr hq)]

theorem weighted_moment (hw : ∀ i, 1 ≤ w i) (hs : 0 < tailSum w) (hq : tailMass w c ≤ 1) :
    ∑ i, level w i * (weighted w c i)^2 ≤ 1 + c^2 := by
  have h0 : 0 ≤ tailMass w c := sum_nonneg fun _ _ => sq_nonneg _
  rw [Fintype.sum_option]
  simp only [level, weighted, one_mul, Real.sq_sqrt (sub_nonneg.mpr hq), amp_weight hw hs]
  linarith

variable [DecidableEq ι]

theorem ground_log : logNeg (ground (ι := ι)) = 0 := by
  have hg : ∀ i : Option ι, 0 ≤ ground i := by rintro (_|i) <;> simp [ground]
  rw [logNeg, pt_trace_norm _ hg]
  simp [Fintype.sum_option, ground]

theorem weighted_log (hw : ∀ i, 1 ≤ w i) (hs : 0 < tailSum w) (hc : 0 < c) :
    2 * Real.log (c * Real.sqrt (tailSum w)) ≤ logNeg (weighted w c) := by
  have hn : ∀ i, 0 ≤ weighted w c i := by
    rintro (_|i)
    · exact Real.sqrt_nonneg _
    · have hi : 0 < w i := by linarith [hw i]
      simp only [weighted, amp]
      positivity
  have ha : ∑ i, amp w c i = c * Real.sqrt (tailSum w) := by
    unfold amp
    rw [← mul_sum]
    change c / Real.sqrt (tailSum w) * tailSum w = _
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt hs.le]
  rw [logNeg, pt_trace_norm _ hn, Real.log_pow, Fintype.sum_option]
  simp only [weighted, ha, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (le_add_of_nonneg_left (Real.sqrt_nonneg _))) (by norm_num)

/-- A bound against every two-outcome effect, including any event in a collective POVM. -/
theorem weighted_event (hw : ∀ i, 1 ≤ w i) (hs : 0 < tailSum w)
    (hc : 0 < c) (hu : c ≤ 1) (N : ℕ)
    (E : Matrix (Fin N → Option ι) (Fin N → Option ι) ℂ)
    (he : E.PosSemidef) (hf : (1 - E).PosSemidef) :
    |(diff (copies N ground) (copies N (weighted w c)) * E).trace.re| ≤ Real.sqrt N * c := by
  have hm := mass_le hw hs c
  have hq : tailMass w c ≤ 1 := by nlinarith
  have h0 : Real.sqrt (tailMass w c) ≤ c := Real.sqrt_le_iff.mpr ⟨hc.le, hm⟩
  have hv : copies N (ground (ι := ι)) ⬝ᵥ copies N ground = 1 := by
    rw [tensor_inner, ground_norm, one_pow]
  have hx : copies N (weighted w c) ⬝ᵥ copies N (weighted w c) = 1 := by
    rw [tensor_inner, weighted_norm hq, one_pow]
  have h := event_bound _ E (diff_hermitian _ _) (diff_traceless _ _ hv hx) he hf
  rw [copies_trace _ _ ground_norm (weighted_norm hq) _ (amplitude_overlap hq)] at h
  have h' := shell_bernoulli N _ (Real.sqrt_nonneg _) (h0.trans hu)
  exact le_trans (by linarith : _ ≤ Real.sqrt N * Real.sqrt (tailMass w c))
    (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _))

#print axioms amp_weight
#print axioms mass_le
#print axioms ground_norm
#print axioms weighted_norm
#print axioms amplitude_overlap
#print axioms weighted_moment
#print axioms ground_log
#print axioms weighted_log
#print axioms weighted_event
end ShellMeasurement
