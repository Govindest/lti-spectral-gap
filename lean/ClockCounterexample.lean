import PeriodicAttainment
import WindowHierarchy

namespace MathLab.LTIGap

open scoped BigOperators
noncomputable section

def periodicEnergy (q : ℕ) {N : ℕ} (word : Fin N → ZMod q) : ℝ :=
  ∑ i, bond q (word i) (word (finRotate N i))

def positiveSpectrum (q N : ℕ) : Set ℝ :=
  {e | 0 < e ∧ ∃ w : Fin N → ZMod q, periodicEnergy q w = e}

def feasibleBounds (q n R : ℕ) (hR : R ≤ n) : Set ℝ :=
  {δ | ∃ Y : (Fin (n+1) → ZMod q) → ℝ, ∀ w : Fin (n+2) → ZMod q,
      0 ≤ generator w R hR δ + Y (lastWindow w) - Y (firstWindow w)}

theorem bond_eq_scaled (q : ℕ) (hq : 0 < q) (a b : ZMod q) :
    bond q a b = (scaledCost q a b : ℝ) * (q : ℝ)⁻¹ := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold bond scaledCost
  by_cases eq : a = b
  · simp [eq]
  · by_cases step : b = a + 1
    · simp [step]
    · simp [eq, step, hqR]

theorem energy_eq_scaled (q : ℕ) (hq : 0 < q) {N : ℕ} (w : Fin N → ZMod q) :
    periodicEnergy q w =
      ((∑ i, scaledCost q (w i) (w (finRotate N i)) : ℕ) : ℝ) * (q : ℝ)⁻¹ := by
  unfold periodicEnergy
  simp_rw [bond_eq_scaled q hq]
  rw [Nat.cast_sum, Finset.sum_mul]

/-- The positive periodic spectrum has minimum 1 for every ring of length at
least q, but all locality-window certificates have exact maximum 1/q.
The retained forward-offset count R can use either source convention. -/
theorem clock_counterexample {q : ℕ} (hq : 3 ≤ q) :
    (∀ N, q ≤ N+1 → IsLeast (positiveSpectrum q (N+1)) 1) ∧
      ∀ n R (hR : R ≤ n), IsGreatest (feasibleBounds q n R hR) (q : ℝ)⁻¹ := by
  have hqN : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqN
  constructor
  · intro N hN
    obtain ⟨⟨w,hw⟩,bound⟩ := exact_periodic_gap hq hN
    constructor
    · refine ⟨zero_lt_one, w, ?_⟩
      rw [energy_eq_scaled q hqN, hw, mul_inv_cancel₀ hqR.ne']
    · rintro e ⟨he, v, hv⟩
      let k := ∑ i, scaledCost q (v i) (v (finRotate (N+1) i))
      have hk : 0 < k := by
        by_contra hn
        have hz : k = 0 := by omega
        have hh : periodicEnergy q v = (k : ℝ) * (q : ℝ)⁻¹ := energy_eq_scaled q hqN v
        rw [hv, hz] at hh
        simp at hh
        exact he.ne' hh
      have hbound : q ≤ k := bound v hk
      calc
        1 = (q : ℝ) * (q : ℝ)⁻¹ := (mul_inv_cancel₀ hqR.ne').symm
        _ ≤ (k : ℝ) * (q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbound) (inv_nonneg.mpr hqR.le)
        _ = e := (energy_eq_scaled q hqN v).symm.trans hv
  · intro n R hR
    exact ⟨(window_feasible_iff hq hR _).mpr le_rfl,
      fun _ h => (window_feasible_iff hq hR _).mp h⟩

#print axioms clock_counterexample

end
end MathLab.LTIGap
