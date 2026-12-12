import Sparse.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Rat.Cast.Order

open Polynomial Finset
noncomputable section
namespace Sparse.Local
def S (p : ℕ) : ℚ[X] := ∑ i ∈ range p, X^i

theorem geom (p : ℕ) : S p * (1-X) = 1-X^p := geom_sum_mul_neg X p
theorem eval_S (p : ℕ) : (S p).eval 1 = p := by simp [S,eval_geom_sum]

theorem sub_one {f : ℚ[X]} (h : f.eval 1 = 0) : (1-X) ∣ f := by
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show f.IsRoot 1 from h)
  exact ⟨-g, by rw [hg,map_one]; ring⟩

def cyclic (p : ℕ) := 1-C (2/(p:ℚ))*S p

theorem coeff_S {p i : ℕ} (hi : i < p) : (S p).coeff i = 1 := by
  simp [S,coeff_X_pow,hi]

end Sparse.Local
