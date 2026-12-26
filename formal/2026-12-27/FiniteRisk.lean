import WeightRisk

/-! An explicit finite-outcome corollary without an event representation premise. -/
set_option autoImplicit false
noncomputable section
namespace ShellMeasurement
open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix

variable {ι : Type*}

theorem finite_divergent_risk [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hd : ¬ Summable (fun i => (w i)⁻¹)) {M : ℝ} (hM : 1 < M)
    (N : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (J : Finset ι) (x : Option J → ℝ),
      (∀ i, 0 ≤ x i) ∧ x ⬝ᵥ x = 1 ∧
      (∑ i, level (fun j : J => w j) i * (ground i)^2 ≤ M) ∧
      (∑ i, level (fun j : J => w j) i * (x i)^2 ≤ M) ∧
      ∀ {κ : Type} [Fintype κ] (B : Measurement (Fin N → Option J) κ) (f : κ → ℝ),
        R ≤ max (risk (born B (copies N ground)) f (logNeg (ground (ι := J))))
          (risk (born B (copies N x)) f (logNeg x)) := by
  obtain ⟨c,hc,hu,he,hb⟩ := choose_scale hM N
  obtain ⟨J,hs,hr⟩ := divergent_block hw hd hc R
  let v := fun j : J => w j
  have hv : ∀ j, 1 ≤ v j := fun j => hw j
  have hq : tailMass v c ≤ 1 := (mass_le hv hs c).trans (by nlinarith)
  let x := weighted v c
  have hl : 8*R ≤ logNeg x := hr.trans (weighted_log hv hs hc)
  refine ⟨J,x,?_,weighted_norm hq,?_,(weighted_moment hv hs hq).trans he,?_⟩
  · rintro (_|j)
    · exact Real.sqrt_nonneg _
    · have hw' : 0 < v j := by linarith [hv j]
      simp only [x,weighted,amp]
      positivity
  · simpa [Fintype.sum_option, level, ground] using hM.le
  · intro κ inst B f
    have h₁ : copies N (ground (ι := J)) ⬝ᵥ copies N ground = 1 := by
      rw [tensor_inner, ground_norm, one_pow]
    have h₂ : copies N x ⬝ᵥ copies N x = 1 := by
      rw [tensor_inner, weighted_norm hq, one_pow]
    have ht : tv (born B (copies N ground)) (born B (copies N x)) ≤ 1/2 := by
      rw [tv_event _ _ (born_sum B _ h₁) (born_sum B _ h₂), event_sum]
      exact (le_abs_self _).trans ((weighted_event hv hs hc hu N _
        (event_effect B _).1 (event_effect B _).2).trans hb)
    have h := risk_sum _ _ (born_sum B _ h₁) (born_sum B _ h₂)
      (born_nonneg B _) (born_nonneg B _) f 0 (logNeg x)
    rw [zero_sub, abs_neg, abs_of_nonneg (by linarith)] at h
    rw [ground_log]
    have hg := mul_le_mul hl (sub_le_sub_left ht 1) (by norm_num) (by linarith)
    have hl' := hg.trans h
    exact le_max_iff.mpr (by by_contra! hf; linarith [hf.1,hf.2])

#print axioms finite_divergent_risk
end ShellMeasurement
