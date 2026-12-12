import Sparse.FourReach
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Coprime.Lemmas

/-! Order bounds in the two coordinates x and 1/x. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four.Frame
variable {K : Type*} [Field K] (r : Frame K)

def Laurent (f : K) := ∃ k : ℕ, ∃ P : ℚ[X], r.x^k*f=P.eval₂ r.ι r.x

def Low (a : ℤ) (f : K) := ∃ P : ℚ[X], f=r.x^a * P.eval₂ r.ι r.x

def revF : Frame K := ⟨r.ι,r.x⁻¹,inv_ne_zero r.nx,r.t⟩

abbrev Faithful := Function.Injective (eval₂RingHom r.ι r.x)

namespace Low
variable {r} {i j : ℤ} {u v : K}

theorem atom (r : Frame K) (j : ℤ) : r.Low j (r.x^j) := ⟨1,by simp⟩
theorem npow (r : Frame K) (j : ℕ) : r.Low j (r.x^j) := by simpa using atom r j
theorem ipow (r : Frame K) (j : ℕ) : r.Low (-j:ℤ) (r.x⁻¹^j) := by
  simpa [inv_pow] using atom r (-j)
theorem scalar (r : Frame K) (a : ℚ) : r.Low 0 (r.ι a) := ⟨C a,by simp⟩
theorem zero (r : Frame K) (i : ℤ) : r.Low i 0 := ⟨0,by simp⟩
theorem one (r : Frame K) : r.Low 0 1 := by simpa using scalar r 1
theorem num (r : Frame K) (n : ℕ) [n.AtLeastTwo] : r.Low 0 (OfNat.ofNat n) := by
  simpa using scalar r (OfNat.ofNat n)

theorem weaken (a : r.Low i u) (h : j ≤ i) : r.Low j u := by
  obtain ⟨p,hp⟩ := a
  refine ⟨X^(i-j).toNat * p,?_⟩
  rw [hp,eval₂_mul,eval₂_pow,eval₂_X,← mul_assoc,← zpow_natCast,
      ← zpow_add₀ r.nx,show j+↑(i-j).toNat=i by omega]

theorem plus (a : r.Low i u) (b : r.Low i v) : r.Low i (u+v) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p+q, by rw [hp,hq,eval₂_add,mul_add]⟩

theorem add (a : r.Low i u) (b : r.Low j v) : r.Low (min i j) (u+v) :=
  (a.weaken (min_le_left _ _)).plus (b.weaken (min_le_right _ _))

theorem neg (a : r.Low i u) : r.Low i (-u) := by
  obtain ⟨p,hp⟩ := a
  exact ⟨-p,by rw [hp,eval₂_neg,mul_neg]⟩

theorem sub (a : r.Low i u) (b : r.Low j v) : r.Low (min i j) (u-v) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem mul (a : r.Low i u) (b : r.Low j v) : r.Low (i+j) (u*v) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  exact ⟨p*q,by rw [hp,hq,eval₂_mul,zpow_add₀ r.nx,mul_mul_mul_comm]⟩

theorem pow (a : r.Low i u) (n : ℕ) : r.Low (n*i) (u^n) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨p^n,?_⟩
  rw [hp,mul_pow,eval₂_pow,mul_comm (n:ℤ),zpow_mul,zpow_natCast]

theorem sum {α : Type*} (s : Finset α) (a : α → K) (h : ∀ i ∈ s, r.Low j (a i)) :
    r.Low j (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _
  | insert x s hx ih =>
    rw [sum_insert hx]
    exact .plus (h _ (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem eval (a : r.Low i u) (h : i ≤ 0) (p : ℚ[X]) {d : ℕ} (hd : p.natDegree ≤ d) :
    r.Low (d*i) (p.eval₂ r.ι u) := by
  rw [eval₂_eq_sum_range]
  apply sum
  intro j hj
  apply ((scalar r _).mul (a.pow j)).weaken
  rw [zero_add]
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast
    ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hd)) h

end Low

variable {r} {f : K}

theorem Laurent.low (h : r.Laurent f) : ∃ n : ℕ, r.Low (-n) f := by
  obtain ⟨n,p,hp⟩ := h
  exact ⟨n,p,by rw [←hp,zpow_neg,zpow_natCast,inv_mul_cancel_left₀ (pow_ne_zero _ r.nx)]⟩

theorem Low.laurent {n : ℤ} (h : r.Low n f) : r.Laurent f := by
  obtain ⟨p,hp⟩ := h.weaken (show -↑(-n).toNat ≤ n by omega)
  refine ⟨(-n).toNat,p,?_⟩
  rw [hp,zpow_neg,zpow_natCast,mul_inv_cancel_left₀ (pow_ne_zero _ r.nx)]

end Sparse.Four.Frame
