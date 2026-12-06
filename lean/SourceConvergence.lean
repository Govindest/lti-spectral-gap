import HermitianSDP
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace MathLab.LTIGap.SourceConvergence

open Filter HermitianSDP
open scoped Topology

noncomputable section

/-- Section 2 uses the least positive energy of an unnormalized periodic sum. -/
def periodicGap (q : ℕ) [NeZero q] (N : ℕ) : ℝ := sInf (physicalSpectrum q (N+1))

/-- Section 3 maximizes the bound over all Hermitian corrections. The cutoff
may depend on the window, covering both printed cutoff conventions. -/
def bound (q : ℕ) [NeZero q] (R : ℕ → ℕ) (hR : ∀ n, R n ≤ n) (n : ℕ) : ℝ :=
  sSup {δ | feasible (q := q) (hR n) δ}

/-- The two limits disagree on the clock family, and the certified limit is
positive. The Section 5 exactness and positive detection questions therefore
have different logical content even on this one family. -/
theorem different_limits {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (R : ℕ → ℕ) (hR : ∀ n, R n ≤ n) :
    Tendsto (periodicGap q) atTop (𝓝 1) ∧
      Tendsto (bound q R hR) atTop (𝓝 ((q : ℝ)⁻¹)) ∧
      (q : ℝ)⁻¹ < 1 ∧ 0 < (q : ℝ)⁻¹ := by
  have h := clock_counterexample_hermitian hq
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hGap : (fun _ : ℕ => (1 : ℝ)) =ᶠ[atTop] periodicGap q :=
    (eventually_ge_atTop q).mono (fun n hn =>
      (h.1 n (by omega)).csInf_eq.symm)
  have hBound : (fun _ : ℕ => (q : ℝ)⁻¹) = bound q R hR := by
    funext n
    exact (h.2 n (R n) (hR n)).csSup_eq.symm
  refine ⟨tendsto_const_nhds.congr' hGap, ?_, inv_lt_one_of_one_lt₀ hq', inv_pos.mpr (by linarith)⟩
  rw [← hBound]
  exact tendsto_const_nhds

#print axioms different_limits

end
end MathLab.LTIGap.SourceConvergence
