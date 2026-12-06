import ClockCounterexample
import Mathlib.Analysis.Matrix.PosDef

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
  localBond ⟨j, by omega⟩ ⟨j+1, by omega⟩

/-- The matrix generator is the square and anticommutator formula in Eq. (9). -/
def matrixGenerator {q n : ℕ} [NeZero q] (R : ℕ) (hR : R ≤ n) (δ : ℝ) :
    Matrix (Words q (n+2)) (Words q (n+2)) ℂ :=
  let H := windowBond (q := q) 0 (Nat.zero_le n)
  H * H + (∑ j : Fin R,
    let K : Matrix (Words q (n+2)) (Words q (n+2)) ℂ := windowBond (q := q) (j.val+1) (by have := j.isLt; omega)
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

#print axioms feasible_iff_diagonal
#print axioms physicalSpectrum_eq
#print axioms clock_counterexample_hermitian

end
end MathLab.LTIGap.HermitianSDP
