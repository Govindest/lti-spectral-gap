module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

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


end MathLab.LTIGap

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

end MathLab.LTIGap

namespace MathLab.LTIGap
open scoped BigOperators

noncomputable section

def bond (q : ℕ) (a b : ZMod q) : ℝ :=
  if a = b then 0 else if b = a+1 then (q : ℝ)⁻¹ else 1

def splitWord {q m : ℕ} (a : ZMod q) (k : ℕ) : Fin m → ZMod q :=
  fun i => if i.val < k then a else a+1

def firstWindow {q n : ℕ} (w : Fin (n+2) → ZMod q) : Fin (n+1) → ZMod q :=
  fun i => w i.castSucc

def lastWindow {q n : ℕ} (w : Fin (n+2) → ZMod q) : Fin (n+1) → ZMod q :=
  fun i => w i.succ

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


end
end MathLab.LTIGap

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


end
end MathLab.LTIGap

namespace MathLab.LTIGap.HermitianSDP

open Matrix
open scoped ComplexOrder BigOperators
noncomputable section

abbrev Words (q n : ℕ) := Fin n → ZMod q

private theorem sum_diagonal {ι α : Type*} [Fintype ι] [DecidableEq α]
    (d : ι → α → ℂ) : (∑ j, diagonal (d j)) = diagonal (∑ j, d j) := by
  symm
  exact map_sum (diagonalAddMonoidHom α ℂ) d Finset.univ

/-- Site-local clock interaction lifted to the window. -/
def localBond {q n : ℕ} (i j : Fin n) : Matrix (Words q n) (Words q n) ℂ :=
  diagonal fun w => (bond q (w i) (w j) : ℂ)

/-- Tensor identity insertion, written in the product basis. -/
def embed {α β γ : Type*} [DecidableEq γ] (rest : α → β) (site : α → γ)
    (A : Matrix β β ℂ) : Matrix α α ℂ :=
  fun x y => if site x = site y then A (rest x) (rest y) else 0

theorem embed_diagonal {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (rest : α → β) (site : α → γ)
    (hinj : Function.Injective (fun x => (rest x, site x))) (d : β → ℂ) :
    embed rest site (diagonal d) = diagonal (d ∘ rest) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [embed]
  · by_cases hs : site x = site y
    · have hr : rest x ≠ rest y := fun e => h (hinj (Prod.ext e hs))
      simp [embed, hs, hr, h, diagonal_apply_ne]
    · simp [embed, hs, h, diagonal_apply_ne]

def windowBond {q n : ℕ} (j : ℕ) (hj : j ≤ n) :
    Matrix (Words q (n+2)) (Words q (n+2)) ℂ :=
  localBond ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_succ n))⟩
    ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩

/-- The matrix generator is the square and anticommutator formula in Eq. (9). -/
def matrixGenerator {q n : ℕ} [NeZero q] (R : ℕ) (hR : R ≤ n) (δ : ℝ) :
    Matrix (Words q (n+2)) (Words q (n+2)) ℂ :=
  let H := windowBond (q := q) 0 (Nat.zero_le n)
  H * H + (∑ j : Fin R,
    let K : Matrix (Words q (n+2)) (Words q (n+2)) ℂ := windowBond (q := q) (j.val+1) ((Nat.succ_le_of_lt j.isLt).trans hR)
    H * K + K * H) - (δ : ℂ) • H

theorem matrixGenerator_eq {q n R : ℕ} [NeZero q] (hR : R ≤ n) (δ : ℝ) :
    matrixGenerator (q := q) R hR δ =
      diagonal (fun w => (generator w R hR δ : ℂ)) := by
  unfold matrixGenerator
  simp only [windowBond, localBond, diagonal_mul_diagonal, diagonal_add,
    diagonal_sub, ← diagonal_smul, sum_diagonal]
  congr 1
  funext w
  simp only [generator, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_ofNat]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

def frontSite {q n : ℕ} (w : Words q (n+2)) : ZMod q := w 0
def backSite {q n : ℕ} (w : Words q (n+2)) : ZMod q := w (Fin.last (n+1))

theorem first_injective {q n : ℕ} :
    Function.Injective (fun w : Words q (n+2) => (firstWindow w, backSite w)) := by
  intro u v h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  funext i
  by_cases hi : i.val < n+1
  · exact congrFun h₁ (⟨i.val, hi⟩ : Fin (n+1))
  · have e : i = Fin.last (n+1) := Fin.ext (by have := i.isLt; simp; omega)
    subst i
    exact h₂

theorem last_injective {q n : ℕ} :
    Function.Injective (fun w : Words q (n+2) => (lastWindow w, frontSite w)) := by
  intro u v h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  funext i
  by_cases hi : i.val = 0
  · have e : i = 0 := Fin.ext hi
    subst i
    exact h₂
  · have e : (⟨(i.val-1)+1, by have := i.isLt; omega⟩ : Fin (n+2)) = i :=
      Fin.ext (by simp; omega)
    have hh := congrFun h₁ (⟨i.val-1, by have := i.isLt; omega⟩ : Fin (n+1))
    exact (congrArg u e).symm.trans (hh.trans (congrArg v e))

/-- Original Hermitian witness type and full PSD inequality, Eqs. (10)–(12). -/
def feasible {q n R : ℕ} [NeZero q] (hR : R ≤ n) (δ : ℝ) : Prop :=
  ∃ Y : Matrix (Words q (n+1)) (Words q (n+1)) ℂ, Y.IsHermitian ∧
    (matrixGenerator R hR δ + embed lastWindow frontSite Y -
      embed firstWindow backSite Y).PosSemidef

theorem feasible_iff_diagonal {q n R : ℕ} [NeZero q] (hR : R ≤ n) (δ : ℝ) :
    feasible (q := q) hR δ ↔ δ ∈ feasibleBounds q n R hR := by
  constructor
  · rintro ⟨Y, _, hY⟩
    refine ⟨fun w => (Y w w).re, fun w => ?_⟩
    have hp := hY.2 (.single w 1)
    have hval : (0 : ℂ) ≤ (generator w R hR δ : ℂ) + Y (lastWindow w) (lastWindow w) -
        Y (firstWindow w) (firstWindow w) := by simpa [matrixGenerator_eq, embed] using hp
    simpa using (RCLike.nonneg_iff.mp hval).1
  · rintro ⟨y,hy⟩
    refine ⟨diagonal fun w => (y w : ℂ), ?_, ?_⟩
    · exact isHermitian_diagonal_of_self_adjoint _ (funext fun w => by simp)
    · rw [matrixGenerator_eq, embed_diagonal _ _ last_injective, embed_diagonal _ _ first_injective,
        diagonal_add, diagonal_sub]
      apply Matrix.PosSemidef.diagonal
      intro w
      exact RCLike.nonneg_iff.mpr ⟨by simpa using hy w, by simp⟩

def hamiltonian (q N : ℕ) : Matrix (Words q N) (Words q N) ℂ :=
  ∑ i : Fin N, localBond i (finRotate N i)

theorem hamiltonian_eq (q N : ℕ) :
    hamiltonian q N = diagonal (fun w => (periodicEnergy q w : ℂ)) := by
  simp only [hamiltonian, localBond, sum_diagonal, periodicEnergy, Complex.ofReal_sum]
  congr 1
  funext w
  simp only [Finset.sum_apply]

/-- Positive real eigenvalues of the Hamiltonian in the full complex vector space. -/
def physicalSpectrum (q N : ℕ) [NeZero q] : Set ℝ :=
  {e | 0 < e ∧ ∃ v : Words q N → ℂ, v ≠ 0 ∧
    (hamiltonian q N).mulVec v = (e : ℂ) • v}

theorem physicalSpectrum_eq (q N : ℕ) [NeZero q] : physicalSpectrum q N = positiveSpectrum q N := by
  ext e
  constructor
  · rintro ⟨he, v, hv, heig⟩
    have hw : ∃ w, v w ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨w, hw⟩ := hw
    refine ⟨he, w, ?_⟩
    have hz := congrFun heig w
    rw [hamiltonian_eq] at hz
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hz
    exact Complex.ofReal_injective (mul_right_cancel₀ hw hz)
  · rintro ⟨he,w,rfl⟩
    refine ⟨he, Pi.single w 1, ?_, ?_⟩
    · intro h
      have hz := congrFun h w
      simp at hz
    · rw [hamiltonian_eq]
      funext x
      simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases h : x = w
      · subst x
        rfl
      · simp [Pi.single_eq_of_ne h]

theorem clock_counterexample_hermitian {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    (∀ N, q ≤ N+1 → IsLeast (physicalSpectrum q (N+1)) 1) ∧
      ∀ n R (hR : R ≤ n),
        IsGreatest {δ | feasible (q := q) hR δ} (q : ℝ)⁻¹ := by
  have h := clock_counterexample hq
  refine ⟨fun N hN => ?_, fun n R hR => ?_⟩
  · rw [physicalSpectrum_eq]
    exact h.1 N hN
  · have e : {δ | feasible (q := q) hR δ} = feasibleBounds q n R hR :=
      Set.ext fun δ => feasible_iff_diagonal hR δ
    rw [e]
    exact h.2 n R hR


end
end MathLab.LTIGap.HermitianSDP

#print axioms MathLab.LTIGap.HermitianSDP.clock_counterexample_hermitian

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


end
end MathLab.LTIGap.SourceConvergence
