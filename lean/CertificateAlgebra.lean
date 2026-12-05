import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

namespace MathLab.LTIGap

open scoped BigOperators

theorem local_generator_nonnegative {ι : Type*} [Fintype ι]
    (edge : ℚ) (later : ι → ℚ) (a : ℚ) (he : 0 ≤ edge)
    (ha : 0 < edge → a ≤ edge) (hl : ∀ i, 0 ≤ later i) :
    0 ≤ edge * (edge + 2 * (∑ i, later i) - a) := by
  rcases eq_or_lt_of_le he with hzero | hpos
  · simp [← hzero]
  · apply mul_nonneg he
    have hs : 0 ≤ ∑ i, later i := Finset.sum_nonneg (fun i _ => hl i)
    linarith [ha hpos]

/-- A nonzero energy profile with isolated defects of one common weight bounds
every feasible truncation, independently of the width of the retained pairs. -/
theorem isolated_defects_upper {ι κ : Type*} [Fintype ι] [Fintype κ]
    (edge : ι → ℚ) (shift : ι → κ → ι) (a delta : ℚ)
    (he : ∀ i, edge i = 0 ∨ edge i = a)
    (hsep : ∀ i j, edge i * edge (shift i j) = 0)
    (hpos : 0 < ∑ i, edge i)
    (hfeas : 0 ≤ ∑ i, edge i * (edge i + 2 * (∑ j, edge (shift i j)) - delta)) :
    delta ≤ a := by
  have hterm (i : ι) :
      edge i * (edge i + 2 * (∑ j, edge (shift i j)) - delta) =
        edge i * (a - delta) := by
    rcases he i with hz | ha
    · simp [hz]
    · have hsum : edge i * (∑ j, edge (shift i j)) = 0 := by
        simp [Finset.mul_sum, hsep]
      calc
        _ = edge i * (edge i - delta) + 2 * (edge i * (∑ j, edge (shift i j))) := by ring
        _ = _ := by rw [hsum, mul_zero, add_zero, ha]
  simp_rw [hterm] at hfeas
  rw [← Finset.sum_mul] at hfeas
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hfeas hpos)

#print axioms local_generator_nonnegative
#print axioms isolated_defects_upper

end MathLab.LTIGap
