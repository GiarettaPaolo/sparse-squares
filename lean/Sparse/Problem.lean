import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Real.Sqrt

/-!
Independent translation of Epoch AI, "Dense Polynomials Whose Squares Are Sparse".
https://epoch.ai/frontiermath/open-problems/polynomial-square-few-coefficients

This statement is independent of the construction.
-/
open Polynomial Finset
namespace EpochAudit

/-- Count coefficients directly from degree zero through twice the degree. -/
noncomputable def squarePositions (p : ℤ[X]) : Finset ℕ :=
  (range (2 * p.natDegree + 1)).filter fun i => (p ^ 2).coeff i ≠ 0

/-- The mathematical condition in the prompt, with the real square root. -/
def meetsPrompt (p : ℤ[X]) : Prop :=
  (∀ i : ℕ, i ≤ p.natDegree → p.coeff i ≠ 0) ∧
  ((squarePositions p).card : ℝ) < Real.sqrt (p.natDegree : ℝ)

theorem positions_eq (p : ℤ[X]) : squarePositions p = (p * p).support := by
  ext i
  rw [squarePositions, mem_filter, mem_range, Nat.lt_succ_iff, mem_support_iff, ← pow_two]
  exact ⟨And.right, fun h => ⟨(le_natDegree_of_ne_zero h).trans natDegree_pow_le, h⟩⟩

/-- Equivalence for each individual polynomial, including constants and zero. -/
theorem faithful (p : ℤ[X]) :
    meetsPrompt p ↔
      0 < p.natDegree ∧
      p.support = range (p.natDegree + 1) ∧
      (p * p).support.card * (p * p).support.card < p.natDegree := by
  have hd : (∀ i : ℕ, i ≤ p.natDegree → p.coeff i ≠ 0) ↔
      p.support = range (p.natDegree + 1) := by
    constructor
    · intro h
      ext i
      rw [mem_support_iff, mem_range, Nat.lt_succ_iff]
      exact ⟨le_natDegree_of_ne_zero, h i⟩
    · intro h i hi
      rw [← mem_support_iff, h, mem_range, Nat.lt_succ_iff]
      exact hi
  rw [meetsPrompt, hd, positions_eq, Real.lt_sqrt (Nat.cast_nonneg _), pow_two,
      ← Nat.cast_mul, Nat.cast_lt]
  exact ⟨fun h => ⟨Nat.zero_le _ |>.trans_lt h.2, h⟩, And.right⟩

/-- The coefficient of degree k obtained by ordinary zero-padded list convolution. -/
def convolution (a : List ℤ) (k : ℕ) : ℤ :=
  ∑ ij ∈ antidiagonal k, a[ij.1]?.getD 0 * a[ij.2]?.getD 0

/-- Existence of a finite array passing the arithmetic test. No JSON I/O is asserted. -/
def listAnswer : Prop :=
  ∃ (n : ℕ) (a : List ℤ), a.length = n + 1 ∧ (∀ z ∈ a, z ≠ 0) ∧
    (((range (2 * n + 1)).filter fun k => convolution a k ≠ 0).card : ℝ) <
      Real.sqrt (n : ℝ)

theorem toListAnswer (p : ℤ[X]) (h : meetsPrompt p) : listAnswer := by
  let a := List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i.val
  have ha (i : ℕ) : a[i]?.getD 0 = p.coeff i := by
    unfold a
    rw [List.getElem?_ofFn]
    split
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)).symm
  have hc : convolution a = (p ^ 2).coeff := by
    funext k
    simp only [convolution, ha, pow_two, coeff_mul]
  refine ⟨p.natDegree, a, List.length_ofFn, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact h.1 i.val (Nat.le_of_lt_succ i.isLt)
  · rw [hc]
    exact h.2

end EpochAudit
