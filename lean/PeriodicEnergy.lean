import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace MathLab.LTIGap

open scoped BigOperators

/-- Integer units of the directed clock interaction, with physical unit 1/q. -/
def scaledCost (q : ℕ) (a b : ZMod q) : ℕ :=
  if a = b then 0 else if b = a + 1 then 1 else q

/-- Positive periodic energy is at least one physical unit. A permutation of
the bonds' initial vertices gives the cancellation used for the period. -/
theorem positive_periodic_energy {ι : Type*} [Fintype ι] {q : ℕ}
    (next : Equiv.Perm ι) (word : ι → ZMod q)
    (hpos : 0 < ∑ i, scaledCost q (word i) (word (next i))) :
    q ≤ ∑ i, scaledCost q (word i) (word (next i)) := by
  classical
  by_cases hbig : ∃ i, scaledCost q (word i) (word (next i)) = q
  · obtain ⟨i, hi⟩ := hbig
    calc
      q = scaledCost q (word i) (word (next i)) := hi.symm
      _ ≤ ∑ j, scaledCost q (word j) (word (next j)) :=
        Finset.single_le_sum (f := fun j => scaledCost q (word j) (word (next j)))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · have hsmall (i : ι) : scaledCost q (word i) (word (next i)) ≠ q :=
      fun hi => hbig ⟨i, hi⟩
    have step (i : ι) :
        (scaledCost q (word i) (word (next i)) : ZMod q) = word (next i) - word i := by
      unfold scaledCost at hsmall ⊢
      split
      · rename_i he
        simp [he]
      · split
        · rename_i hs
          simp [hs]
        · exfalso
          exact hsmall i (by simp_all)
    have hzero : (∑ i, (scaledCost q (word i) (word (next i)) : ZMod q)) = 0 := by
      simp_rw [step]
      rw [Finset.sum_sub_distrib, Equiv.sum_comp next word, sub_self]
    apply Nat.le_of_dvd hpos
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hzero

#print axioms positive_periodic_energy

end MathLab.LTIGap
