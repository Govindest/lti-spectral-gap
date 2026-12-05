import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace MathLab.LTIGap
open scoped BigOperators

noncomputable section

def bond (q : ℕ) (a b : ZMod q) : ℝ :=
  if a = b then 0 else if b = a+1 then (q : ℝ)⁻¹ else 1

def splitWord {q m : ℕ} (a : ZMod q) (k : ℕ) : Fin m → ZMod q :=
  fun i => if i.val < k then a else a+1

def firstWindow {q n : ℕ} (w : Fin (n+2) → ZMod q) : Fin (n+1) → ZMod q :=
  fun i => w ⟨i.val, by omega⟩

def lastWindow {q n : ℕ} (w : Fin (n+2) → ZMod q) : Fin (n+1) → ZMod q :=
  fun i => w ⟨i.val+1, by omega⟩

def generator {q n : ℕ} (w : Fin (n+2) → ZMod q) (R : ℕ) (hR : R ≤ n)
    (δ : ℝ) : ℝ :=
  let e := bond q (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)
  e * (e + 2 * (∑ j : Fin R,
    bond q (w ⟨j.val+1, by have := j.isLt; omega⟩)
      (w ⟨j.val+2, by have := j.isLt; omega⟩)) - δ)

theorem window_feasible_iff {q n R : ℕ} (hq : 3 ≤ q) (hR : R ≤ n) (δ : ℝ) :
    (∃ Y : (Fin (n+1) → ZMod q) → ℝ, ∀ w : Fin (n+2) → ZMod q,
        0 ≤ generator w R hR δ + Y (lastWindow w) - Y (firstWindow w)) ↔ δ ≤ (q : ℝ)⁻¹ := by
  let : NeZero q := ⟨by omega⟩
  let : Fact (1 < q) := ⟨by omega⟩
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hinv : 0 < (q : ℝ)⁻¹ := inv_pos.mpr hqR
  have hunit : (q : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ q by omega)
  have hcost (a b : ZMod q) : bond q a b = 0 ∨ (q : ℝ)⁻¹ ≤ bond q a b := by
    unfold bond
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr le_rfl
      · exact Or.inr hunit
  constructor
  · rintro ⟨Y, hY⟩
    let t := (q : ℝ)⁻¹ * ((q : ℝ)⁻¹ - δ)
    have component (a : ZMod q) (k : ℕ) (hk : 1 ≤ k) :
        0 ≤ (if k = 1 then t else 0) +
           Y (splitWord a (k-1)) - Y (splitWord a k) := by
      let w : Fin (n+2) → ZMod q := splitWord a k
      have hp : firstWindow w = splitWord a k := rfl
      have hs : lastWindow w = splitWord a (k-1) := by
        funext i
        have hi : i.val + 1 < k ↔ i.val < k - 1 := by omega
        simp [w, lastWindow, splitWord, hi]
      have hg : generator w R hR δ = if k = 1 then t else 0 := by
        split_ifs with hk1
        · subst k
          have hne : a ≠ a+1 := by
            intro he
            have hz : (0 : ZMod q) = 1 := add_left_cancel (show a+0 = a+1 from by rw [add_zero, ← he])
            exact zero_ne_one hz
          have htail : (∑ j : Fin R, bond q (w ⟨j.val+1, by have := j.isLt; omega⟩)
              (w ⟨j.val+2, by have := j.isLt; omega⟩)) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            have ha : ¬ j.val+1 < 1 := by omega
            have hb : ¬ j.val+2 < 1 := by omega
            simp [w, splitWord, ha, hb, bond]
          unfold generator
          rw [htail]
          simp [w, splitWord, bond, hne, t]
        · have hlt : 1 < k := by omega
          have h0 : 0 < k := by omega
          simp [generator, w, splitWord, bond, hlt, h0]
      simpa only [hp, hs, hg] using hY w
    have total (a : ZMod q) (k : ℕ) :
        Y (splitWord a (k+1)) ≤ Y (splitWord a 0) + t := by
      induction k with
      | zero =>
        have h := component a 1 (by omega)
        norm_num at h ⊢
        linarith
      | succ k ih =>
        have h := component a (k+2) (by omega)
        have hk : k+2 ≠ 1 := by omega
        have he : k+2-1 = k+1 := by omega
        rw [ite_eq_right hk, he] at h
        linarith
    have hcolor (a : ZMod q) : Y (fun _ => a) ≤ Y (fun _ => a+1) + t := by
      have hc := total a n
      have hfirst : (splitWord a (n+1) : Fin (n+1) → ZMod q) = fun _ => a := by
        funext i
        exact ite_eq_left i.isLt
      have hlast : (splitWord a 0 : Fin (n+1) → ZMod q) = fun _ => a+1 := by
        funext i
        exact ite_eq_right (Nat.not_lt_zero i.val)
      rwa [hfirst, hlast] at hc
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod q)))
      (fun a _ => hcolor a)
    have hshift : (∑ a : ZMod q, Y (fun _ => a+1)) = ∑ a : ZMod q, Y (fun _ => a) := by
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun a => Y (fun _ => a))
    rw [Finset.sum_add_distrib, hshift] at hsum
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hnonneg : 0 ≤ (q : ℝ) * t := by linarith
    have ht : 0 ≤ t := nonneg_of_mul_nonneg_right hnonneg hqR
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht hinv)
  · intro hδ
    refine ⟨fun _ => 0, fun w => ?_⟩
    simp only [add_zero, sub_zero, generator]
    have hn (a b : ZMod q) : 0 ≤ bond q a b :=
      (hcost a b).elim (fun h => h ▸ le_rfl) (fun h => hinv.le.trans h)
    rcases hcost (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) with he | he
    · rw [he, zero_mul]
    · apply mul_nonneg (hn _ _)
      have hs : 0 ≤ ∑ j : Fin R, bond q (w ⟨j.val+1, by have := j.isLt; omega⟩)
          (w ⟨j.val+2, by have := j.isLt; omega⟩) :=
        Finset.sum_nonneg (fun _ _ => hn _ _)
      linarith

#print axioms window_feasible_iff

end
end MathLab.LTIGap
