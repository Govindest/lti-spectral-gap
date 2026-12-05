import PeriodicEnergy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

namespace MathLab.LTIGap
open scoped BigOperators

theorem attained_periodic_energy {q N : ℕ} (hq : 3 ≤ q) (hN : q ≤ N+1) :
    ∃ word : Fin (N+1) → ZMod q,
      (∑ i, scaledCost q (word i) (word (finRotate (N+1) i))) = q := by
  let : NeZero q := ⟨by omega⟩
  let : Fact (1 < q) := ⟨by omega⟩
  let word (i : Fin (N+1)) : ZMod q := (min i.val (q-1) : ℕ)
  refine ⟨word, ?_⟩
  have step (x : ZMod q) : scaledCost q x (x+1) = 1 := by
    have hne : x ≠ x+1 := by
      intro he
      exact zero_ne_one (add_left_cancel (show x+0 = x+1 from by rw [add_zero, ← he]))
    simp [scaledCost, hne]
  have wrap : scaledCost q (word (Fin.last N)) (word (finRotate (N+1) (Fin.last N))) = 1 := by
    rw [finRotate_last]
    have hadd : word 0 = word (Fin.last N) + 1 := by
      change ((min 0 (q-1) : ℕ) : ZMod q) = ((min N (q-1) : ℕ) : ZMod q) + 1
      rw [Nat.min_eq_right (show q-1 ≤ N by omega), Nat.zero_min, Nat.cast_zero]
      have hcast : (((q-1)+1 : ℕ) : ZMod q) = 0 := by
        rw [show q-1+1=q by omega, ZMod.natCast_self]
      simpa only [Nat.cast_add, Nat.cast_one] using hcast.symm
    rw [hadd, step]
  have ordinary (i : Fin N) : scaledCost q (word i.castSucc)
      (word (finRotate (N+1) i.castSucc)) = if i.val < q-1 then 1 else 0 := by
    rw [show finRotate (N+1) i.castSucc = ⟨i.val+1, by have := i.isLt; omega⟩ from
      finRotate_of_lt i.isLt]
    change scaledCost q ((min i.val (q-1) : ℕ) : ZMod q)
      ((min (i.val+1) (q-1) : ℕ) : ZMod q) = _
    split_ifs with hi
    · rw [Nat.min_eq_left hi.le, Nat.min_eq_left (by omega), Nat.cast_add, Nat.cast_one, step]
    · simp [Nat.min_eq_right (show q-1 ≤ i.val from le_of_not_gt hi),
        Nat.min_eq_right (show q-1 ≤ i.val+1 by omega), scaledCost]
  rw [Fin.sum_univ_castSucc, wrap]
  simp_rw [ordinary]
  rw [← Finset.card_filter, Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
  omega

theorem exact_periodic_gap {q N : ℕ} (hq : 3 ≤ q) (hN : q ≤ N+1) :
    (∃ word : Fin (N+1) → ZMod q,
      (∑ i, scaledCost q (word i) (word (finRotate (N+1) i))) = q) ∧
      ∀ word : Fin (N+1) → ZMod q,
        let energy := ∑ i, scaledCost q (word i) (word (finRotate (N+1) i))
        0 < energy → q ≤ energy :=
  ⟨attained_periodic_energy hq hN, fun word => positive_periodic_energy _ word⟩

#print axioms exact_periodic_gap
end MathLab.LTIGap
