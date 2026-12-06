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

noncomputable section

def bond (q : ℕ) (a b : ZMod q) : ℝ :=
  if a = b then 0 else if b = a+1 then (q : ℝ)⁻¹ else 1

def firstWindow {q n : ℕ} (w : Fin (n+2) → ZMod q) : Fin (n+1) → ZMod q :=
  fun i => w i.castSucc

def lastWindow {q n : ℕ} (w : Fin (n+2) → ZMod q) : Fin (n+1) → ZMod q :=
  fun i => w i.succ

end
end MathLab.LTIGap

namespace MathLab.LTIGap.HermitianSDP

open Matrix
open scoped ComplexOrder BigOperators
noncomputable section

abbrev Words (q n : ℕ) := Fin n → ZMod q

def localBond {q n : ℕ} (i j : Fin n) : Matrix (Words q n) (Words q n) ℂ :=
  diagonal fun w => (bond q (w i) (w j) : ℂ)

def embed {α β γ : Type*} [DecidableEq γ] (rest : α → β) (site : α → γ)
    (A : Matrix β β ℂ) : Matrix α α ℂ :=
  fun x y => if site x = site y then A (rest x) (rest y) else 0

def windowBond {q n : ℕ} (j : ℕ) (hj : j ≤ n) :
    Matrix (Words q (n+2)) (Words q (n+2)) ℂ :=
  localBond ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_succ n))⟩
    ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩

def matrixGenerator {q n : ℕ} [NeZero q] (R : ℕ) (hR : R ≤ n) (δ : ℝ) :
    Matrix (Words q (n+2)) (Words q (n+2)) ℂ :=
  let H := windowBond (q := q) 0 (Nat.zero_le n)
  H * H + (∑ j : Fin R,
    let K : Matrix (Words q (n+2)) (Words q (n+2)) ℂ := windowBond (q := q) (j.val+1) ((Nat.succ_le_of_lt j.isLt).trans hR)
    H * K + K * H) - (δ : ℂ) • H

def frontSite {q n : ℕ} (w : Words q (n+2)) : ZMod q := w 0
def backSite {q n : ℕ} (w : Words q (n+2)) : ZMod q := w (Fin.last (n+1))


def feasible {q n R : ℕ} [NeZero q] (hR : R ≤ n) (δ : ℝ) : Prop :=
  ∃ Y : Matrix (Words q (n+1)) (Words q (n+1)) ℂ, Y.IsHermitian ∧
    (matrixGenerator R hR δ + embed lastWindow frontSite Y -
      embed firstWindow backSite Y).PosSemidef

def hamiltonian (q N : ℕ) : Matrix (Words q N) (Words q N) ℂ :=
  ∑ i : Fin N, localBond i (finRotate N i)

def physicalSpectrum (q N : ℕ) [NeZero q] : Set ℝ :=
  {e | 0 < e ∧ ∃ v : Words q N → ℂ, v ≠ 0 ∧
    (hamiltonian q N).mulVec v = (e : ℂ) • v}

theorem clock_counterexample_hermitian {q : ℕ} [NeZero q] (hq : 3 ≤ q) :
    (∀ N, q ≤ N+1 → IsLeast (physicalSpectrum q (N+1)) 1) ∧
      ∀ n R (hR : R ≤ n),
        IsGreatest {δ | feasible (q := q) hR δ} (q : ℝ)⁻¹ := by
  sorry

end
end MathLab.LTIGap.HermitianSDP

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
  sorry

end
end MathLab.LTIGap.SourceConvergence
