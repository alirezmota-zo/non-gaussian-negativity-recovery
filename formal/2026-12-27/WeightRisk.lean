import WeightedTail
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Unbounded absolute error on finite matched supports.
Real-valued estimates may have arbitrary probability laws provided their
threshold events come from effects on the same finite input space. -/
set_option autoImplicit false
noncomputable section
namespace ShellMeasurement
open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix ENNReal

def loss (μ : Measure ℝ) (a : ℝ) := ∫⁻ x, ENNReal.ofReal |x - a| ∂μ

theorem event_loss {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {s : Set ℝ}
    (hb : 0 ≤ b) (hs : MeasurableSet s) (he : ∀ x ∈ s, b ≤ |x-a|) :
    ENNReal.ofReal (b * μ.real s) ≤ loss μ a := by
  rw [ENNReal.ofReal_mul hb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s),
    ← lintegral_indicator_const hs]
  exact lintegral_mono (Set.indicator_le fun x hx => ENNReal.ofReal_le_ofReal (he x hx))

theorem threshold_risk {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R y : ℝ} (hR : 0 ≤ R) (hy : 8*R ≤ y)
    (ht : |μ.real (Set.Ici (4*R)) - ν.real (Set.Ici (4*R))| ≤ 1/2) :
    ENNReal.ofReal R ≤ max (loss μ 0) (loss ν y) := by
  let S := Set.Ici (4*R)
  have hs : MeasurableSet S := measurableSet_Ici
  have hsum : ν.real S + ν.real Sᶜ = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), measure_add_measure_compl hs, measure_univ, ENNReal.toReal_one]
  have hd : -(1/2) ≤ μ.real S - ν.real S := (abs_le.mp ht).1
  by_cases h : 1/4 ≤ μ.real S
  · refine le_max_of_le_left ((ENNReal.ofReal_le_ofReal ?_).trans
      (event_loss (μ := μ) (by positivity : 0 ≤ 4*R) hs ?_))
    · nlinarith
    · intro x hx
      rw [sub_zero]
      exact (show 4*R ≤ x from hx).trans (le_abs_self _)
  · have h' : 1/4 ≤ ν.real Sᶜ := by linarith
    refine le_max_of_le_right ((ENNReal.ofReal_le_ofReal ?_).trans
      (event_loss (μ := ν) (by positivity : 0 ≤ 4*R) hs.compl ?_))
    · nlinarith
    · intro x hx
      have hh : x < 4*R := lt_of_not_ge hx
      linarith [neg_le_abs (x-y)]

variable {ι : Type*}

theorem divergent_block {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hd : ¬ Summable (fun i => (w i)⁻¹)) {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∃ J : Finset ι, let v := fun i : J => w i
      0 < tailSum v ∧ 8*R ≤ 2 * Real.log (c * Real.sqrt (tailSum v)) := by
  let B := (Real.exp (4*R) / c)^2
  obtain ⟨J,hJ⟩ : ∃ J : Finset ι, B < ∑ i ∈ J, (w i)⁻¹ := by
    by_contra! h
    exact hd (summable_of_sum_le (fun i => inv_nonneg.mpr (by linarith [hw i])) h)
  let v := fun i : J => w i
  have hsum : tailSum v = ∑ i ∈ J, (w i)⁻¹ :=
    Finset.sum_coe_sort J (fun i => (w i)⁻¹)
  have hs : 0 < tailSum v := by
    rw [hsum]
    exact lt_of_le_of_lt (sq_nonneg _) hJ
  refine ⟨J,hs,?_⟩
  have he : Real.exp (4*R) ≤ c * Real.sqrt (tailSum v) := by
    rw [mul_comm c, ← div_le_iff₀ hc, Real.le_sqrt (by positivity) hs.le, hsum]
    exact hJ.le
  have hb := (Real.le_log_iff_exp_le (by positivity)).mpr he
  change 8*R ≤ 2 * Real.log (c * Real.sqrt (tailSum v))
  linarith

theorem choose_scale {M : ℝ} (hM : 1 < M) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ 1+c^2 ≤ M ∧ Real.sqrt N * c ≤ 1/2 := by
  let a : ℝ := 1 / (2 * (Real.sqrt N + 1))
  let c := min a (Real.sqrt (M-1))
  have hh : 0 < M-1 := by linarith
  have hc : 0 < c := lt_min (by unfold a; positivity) (by positivity)
  have hu : c * (2 * (Real.sqrt N + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hs := (Real.le_sqrt hc.le hh.le).mp (show c ≤ Real.sqrt (M-1) from min_le_right _ _)
  refine ⟨c,hc,?_,by linarith,?_⟩
  · nlinarith [Real.sqrt_nonneg (N:ℝ)]
  · nlinarith

/-- Threshold events of an estimator on the common finite support.
Only the difference of the two probabilities is required. -/
def Thresholds {J : Type*} [Fintype J] [DecidableEq J] (N : ℕ)
    (x y : J → ℝ) (μ ν : Measure ℝ) : Prop :=
  ∀ r : ℝ, ∃ E : Matrix (Fin N → J) (Fin N → J) ℂ,
    E.PosSemidef ∧ (1 - E).PosSemidef ∧
    μ.real (Set.Ici r) - ν.real (Set.Ici r) =
      (diff (copies N x) (copies N y) * E).trace.re

/-- For every fixed copy count and requested error R there is a finite
pair within the cap forcing error at least R for any such estimator. -/
theorem divergent_risk [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hd : ¬ Summable (fun i => (w i)⁻¹)) {M : ℝ} (hM : 1 < M)
    (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (J : Finset ι) (x : Option J → ℝ),
      (∀ i, 0 ≤ x i) ∧ x ⬝ᵥ x = 1 ∧
      (∑ i, level (fun j : J => w j) i * (ground i)^2 ≤ M) ∧
      (∑ i, level (fun j : J => w j) i * (x i)^2 ≤ M) ∧
      8*R ≤ logNeg x ∧
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        Thresholds N ground x μ ν →
        ENNReal.ofReal R ≤ max (loss μ (logNeg (ground (ι := J)))) (loss ν (logNeg x)) := by
  obtain ⟨c,hc,hu,he,hb⟩ := choose_scale hM N
  obtain ⟨J,hs,hr⟩ := divergent_block hw hd hc R
  let v := fun j : J => w j
  have hv : ∀ j, 1 ≤ v j := fun j => hw j
  have hq : tailMass v c ≤ 1 := (mass_le hv hs c).trans (by nlinarith)
  have hl : 8*R ≤ logNeg (weighted v c) := hr.trans (weighted_log hv hs hc)
  refine ⟨J,weighted v c,?_,weighted_norm hq,?_,(weighted_moment hv hs hq).trans he,hl,?_⟩
  · rintro (_|j)
    · exact Real.sqrt_nonneg _
    · have hw' : 0 < v j := by linarith [hv j]
      simp only [weighted, amp]
      positivity
  · simpa [Fintype.sum_option, level, ground] using hM.le
  · intro μ ν _ _ ht
    obtain ⟨E,h₁,h₂,h₃⟩ := ht (4*R)
    rw [ground_log]
    apply threshold_risk hR hl
    rw [h₃]
    exact (weighted_event hv hs hc hu N E h₁ h₂).trans hb

#print axioms event_loss
#print axioms threshold_risk
#print axioms divergent_block
#print axioms choose_scale
#print axioms divergent_risk
end ShellMeasurement
