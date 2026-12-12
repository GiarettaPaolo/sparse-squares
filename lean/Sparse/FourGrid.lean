import Sparse.FourJets
import Mathlib.Tactic.FieldSimp

/-! The normalized second differences are polynomials in the preceding
normalized second difference. These formulae apply to an arbitrary rational
algebra with two elements whose product is one. -/
open Polynomial
noncomputable section
namespace Sparse.Four

def tracePoly : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => 2 + (2-X) * tracePoly (n+1) - tracePoly n

theorem trace_zero (n : ℕ) : (tracePoly n).eval 0 = (n:ℚ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePoly]
  | one => simp [tracePoly]
  | more n h h' =>
    rw [tracePoly,eval_sub,eval_add,eval_mul,eval_sub,h,h',eval_X,eval_ofNat]
    push_cast
    ring

theorem trace_degree (n : ℕ) : (tracePoly n).natDegree ≤ n-1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePoly]
  | one => simp [tracePoly]
  | more n h h' =>
    rw [tracePoly]
    have hX : (2-X:ℚ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hA := natDegree_mul_le (p := (2-X:ℚ[X])) (q := tracePoly (n+1))
    have hB := natDegree_add_le 2 ((2-X)*tracePoly (n+1))
    rw [natDegree_ofNat] at hB
    exact (natDegree_sub_le _ _).trans (by omega)

variable {R : Type*} [CommRing R] (ι : ℚ →+* R)

theorem trace_id {x y : R} (h : x*y=1) (n : ℕ) :
    (2-x-y)*(tracePoly n).eval₂ ι (2-x-y) = 2-x^n-y^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [tracePoly]; ring
  | one => simp [tracePoly]
  | more n ha hb =>
    rw [tracePoly,eval₂_sub,eval₂_add,eval₂_mul,eval₂_sub,eval₂_ofNat,eval₂_X]
    calc
      _ = 2*(2-x-y)+(x+y)*((2-x-y)*(tracePoly (n+1)).eval₂ ι (2-x-y))
            - (2-x-y)*(tracePoly n).eval₂ ι (2-x-y) := by ring
      _ = 2-x^(n+2)-y^(n+2) + (1-x*y)*(x^n+y^n) := by
          rw [ha,hb]; ring
      _ = _ := by rw [h]; ring

/-- This is d_s when x and y are the s-th powers of the base and inverse. -/
def diff (s : ℕ) (x y : R) := ι (((s:ℚ)^2)⁻¹)*(2-x-y)

def gridPoly (s n : ℕ) : ℚ[X] :=
  C (((n:ℚ)^2)⁻¹) * (tracePoly n).comp (C ((s:ℚ)^2)*X)

theorem grid_zero (s : ℕ) {n : ℕ} (hn : 0 < n) :
    (gridPoly s n).eval 0 = 1 := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  simp [gridPoly,eval_comp,trace_zero,hn']

theorem grid_degree (s n : ℕ) : (gridPoly s n).natDegree ≤ n-1 := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_comp_le.trans
  have h := natDegree_C_mul_le (R:=ℚ) ((s:ℚ)^2) X
  rw [natDegree_X] at h
  exact (Nat.mul_le_mul (trace_degree n) h).trans_eq (mul_one _)

theorem grid_eval {s : ℕ} (hs : 0 < s) {x y : R} (h : x*y=1) (n : ℕ) :
    (X*gridPoly s n).eval₂ ι (diff ι s x y) = diff ι (s*n) (x^n) (y^n) := by
  have hs' : (s:ℚ) ≠ 0 := by positivity
  have he : ι ((s:ℚ)^2)*diff ι s x y = 2-x-y := by
    unfold diff
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (pow_ne_zero _ hs'),map_one,one_mul]
  have hsn : (((s*n:ℕ):ℚ)^2)⁻¹ = ((s:ℚ)^2)⁻¹*((n:ℚ)^2)⁻¹ := by
    rw [Nat.cast_mul,mul_pow,mul_inv]
  rw [eval₂_mul,eval₂_X,gridPoly,eval₂_mul,eval₂_C,eval₂_comp,eval₂_mul,
      eval₂_C,eval₂_X,he]
  unfold diff
  rw [hsn,map_mul,← trace_id ι h n]
  ring

def combined (m J K : ℕ) :=
  gridPoly m J * (gridPoly (m*J) K).comp (X*gridPoly m J)

theorem combined_zero (m : ℕ) {J K : ℕ} (hJ : 0<J) (hK : 0<K) :
    (combined m J K).eval 0 = 1 := by
  simp [combined,eval_comp,grid_zero _ hJ,grid_zero _ hK]

theorem combined_grid (m J K : ℕ) :
    X*combined m J K = (X*gridPoly (m*J) K).comp (X*gridPoly m J) := by
  rw [combined,mul_comp,X_comp,mul_assoc]

theorem combined_eval {m J : ℕ} (hm : 0<m) (hJ : 0<J)
    {x y : R} (h : x*y=1) (K : ℕ) :
    (X*combined m J K).eval₂ ι (diff ι m x y) =
      diff ι (m*J*K) ((x^J)^K) ((y^J)^K) := by
  rw [combined_grid,eval₂_comp,grid_eval ι hm h]
  exact grid_eval ι (Nat.mul_pos hm hJ) (by rw [← mul_pow,h,one_pow]) _

theorem grid_jets {m J K : ℕ} (hm : 0<m) (hJ : 0<J) (hK : 0<K) (δ : ℚ) :
    Nonempty (Jets (gridPoly 1 m) (combined m J K) δ) :=
  make_jets (grid_zero _ hm) (combined_zero _ hJ hK) δ

end Sparse.Four
