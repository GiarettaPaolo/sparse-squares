import Sparse.FourOrient
import Sparse.FourCount
import Mathlib.Algebra.Order.Monoid.Prod

/-! Arithmetic of finite Laurent supports at the four scales. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
set_option maxRecDepth 8192

abbrev Dim := ℕ × ℕ × ℕ × ℕ
abbrev dx : Dim := (1,0,0,0)
abbrev du : Dim := (0,1,0,0)
abbrev dv : Dim := (0,0,1,0)
abbrev dz : Dim := (0,0,0,1)

structure Frame (K : Type*) [Field K] where
  ι : ℚ →+* K
  x : K
  nx : x ≠ 0
  t : ℕ

namespace Frame
variable {K : Type*} [Field K] (r : Frame K)
def idx (i j k l : ℤ) := i+j*r.t+k*(r.t*r.t:ℕ)+l*(p r.t r.t r.t)

/-- A finite sum of monomials with exponents in the projected box. -/
inductive Span (d : Dim) : K → Prop
  | atom (a : ℚ) (i j k l : ℤ)
      (hi : -(d.1:ℤ) ≤ i ∧ i ≤ d.1)
      (hj : -(d.2.1:ℤ) ≤ j ∧ j ≤ d.2.1)
      (hk : -(d.2.2.1:ℤ) ≤ k ∧ k ≤ d.2.2.1)
      (hl : -(d.2.2.2:ℤ) ≤ l ∧ l ≤ d.2.2.2) :
      Span d (r.ι a*r.x^(r.idx i j k l))
  | plus {a b : K} : Span d a → Span d b → Span d (a+b)

def Coeffs (d : Dim) (f : K[X]) : Prop := ∀ n, r.Span d (f.coeff n)

namespace Span
variable {r} {d e : Dim} {f g : K}

theorem extend (a : r.Span d f) (de : d ≤ e) : r.Span e f := by
  induction a with
  | atom c i j k l hi hj hk hl =>
    obtain ⟨h1,h2,h3,h4⟩ := de
    exact .atom c i j k l (by omega) (by omega) (by omega) (by omega)
  | plus _ _ ha hb => exact .plus ha hb

theorem scalar (r : Frame K) (c : ℚ) : r.Span 0 (r.ι c) := by
  simpa [idx] using (Span.atom (r:=r) (d:=0) c 0 0 0 0
    (by simp) (by simp) (by simp) (by simp))

theorem zero (r : Frame K) (d : Dim) : r.Span d 0 := by
  simpa using (scalar r 0).extend (show 0 ≤ d from zero_le)

theorem one (r : Frame K) : r.Span 0 1 := by simpa using scalar r 1

theorem num (r : Frame K) (n : ℕ) [n.AtLeastTwo] : r.Span 0 (OfNat.ofNat n) := by
  simpa using scalar r (OfNat.ofNat n)

theorem add (a : r.Span d f) (b : r.Span e g) : r.Span (d ⊔ e) (f+g) :=
  .plus (a.extend le_sup_left) (b.extend le_sup_right)

theorem neg (a : r.Span d f) : r.Span d (-f) := by
  induction a with
  | atom c i j k l hi hj hk hl =>
    simpa only [map_neg,neg_mul] using Span.atom (r:=r) (d:=d) (-c) i j k l hi hj hk hl
  | plus _ _ ha hb => rw [neg_add]; exact .plus ha hb

theorem sub (a : r.Span d f) (b : r.Span e g) : r.Span (d ⊔ e) (f-g) := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem mul (a : r.Span d f) (b : r.Span e g) : r.Span (d+e) (f*g) := by
  induction a with
  | plus _ _ ha hb => rw [add_mul]; exact .plus ha hb
  | atom c i j k l hi hj hk hl =>
    induction b with
    | plus _ _ ha hb => rw [mul_add]; exact .plus ha hb
    | atom c' i' j' k' l' hi' hj' hk' hl' =>
      have he : r.idx (i+i') (j+j') (k+k') (l+l') =
          r.idx i j k l + r.idx i' j' k' l' := by unfold idx; ring
      have h := Span.atom (r:=r) (d:=d+e) (c*c') (i+i') (j+j') (k+k') (l+l')
        (by simp only [Prod.fst_add]; omega) (by simp only [Prod.fst_add,Prod.snd_add]; omega)
        (by simp only [Prod.fst_add,Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega)
      rw [he,zpow_add₀ r.nx,map_mul,mul_mul_mul_comm] at h
      exact h

theorem pow (a : r.Span d f) (n : ℕ) : r.Span (n • d) (f^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact one r
  | succ n ih => rw [succ_nsmul,pow_succ]; exact ih.mul a

theorem sum {ι : Type*} (s : Finset ι) (a : ι → K) (h : ∀ i ∈ s, r.Span d (a i)) :
    r.Span d (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _
  | insert x s hx ih =>
    rw [sum_insert hx]
    exact .plus (h _ (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem eval (a : r.Span d f) (q : ℚ[X]) {n : ℕ} (hn : q.natDegree ≤ n) :
    r.Span (n • d) (q.eval₂ r.ι f) := by
  rw [eval₂_eq_sum_range]
  apply sum
  intro i hi
  apply ((scalar r _).mul (a.pow i)).extend
  rw [zero_add]
  exact nsmul_le_nsmul_left (zero_le) (Nat.lt_succ_iff.mp (mem_range.mp hi) |>.trans hn)

theorem base (r : Frame K) : r.Span dx r.x := by
  simpa [idx] using (Span.atom (r:=r) (d:=dx) 1 1 0 0 0
    (by simp) (by simp) (by simp) (by simp))

theorem invbase (r : Frame K) : r.Span dx r.x⁻¹ := by
  simpa [idx] using (Span.atom (r:=r) (d:=dx) 1 (-1) 0 0 0
    (by simp) (by simp) (by simp) (by simp))

theorem mid (r : Frame K) : r.Span du (r.x^r.t) := by
  simpa [idx] using (Span.atom (r:=r) (d:=du) 1 0 1 0 0
    (by simp) (by simp) (by simp) (by simp))

theorem invmid (r : Frame K) : r.Span du (r.x⁻¹^r.t) := by
  simpa [idx,inv_pow] using (Span.atom (r:=r) (d:=du) 1 0 (-1) 0 0
    (by simp) (by simp) (by simp) (by simp))

theorem coarse (r : Frame K) : r.Span dv ((r.x^r.t)^r.t) := by
  simpa only [idx,zero_mul,zero_add,one_mul,add_zero,map_one,zpow_natCast,pow_mul] using (Span.atom (r:=r) (d:=dv) 1 0 0 1 0
    (by simp) (by simp) (by simp) (by simp))

theorem invcoarse (r : Frame K) : r.Span dv ((r.x⁻¹^r.t)^r.t) := by
  simpa only [idx,zero_mul,zero_add,neg_one_mul,one_mul,add_zero,map_one,zpow_neg,zpow_natCast,pow_mul,inv_pow] using (Span.atom (r:=r) (d:=dv) 1 0 0 (-1) 0
    (by simp) (by simp) (by simp) (by simp))

theorem high (r : Frame K) : r.Span dz (r.x^(p r.t r.t r.t)) := by
  simpa [idx] using (Span.atom (r:=r) (d:=dz) 1 0 0 0 1
    (by simp) (by simp) (by simp) (by simp))

theorem invhigh (r : Frame K) : r.Span dz (r.x⁻¹^(p r.t r.t r.t)) := by
  simpa [idx,inv_pow] using (Span.atom (r:=r) (d:=dz) 1 0 0 0 (-1)
    (by simp) (by simp) (by simp) (by simp))

theorem diff' (a : r.Span d f) (b : r.Span d g) (n : ℕ) :
    r.Span d (diff r.ι n f g) := by
  apply ((scalar r _).mul (((num r 2).sub a).sub b)).extend
  simp

end Span

namespace Coeffs
variable {r} {d e : Dim} {f g : K[X]}

theorem extend (a : r.Coeffs d f) (h : d ≤ e) : r.Coeffs e f := fun i => (a i).extend h

theorem const {x : K} (a : r.Span d x) : r.Coeffs d (C x) := by
  intro n
  rw [coeff_C]
  split
  · exact a
  · exact Span.zero _ _

theorem mapped (r : Frame K) (f : ℚ[X]) : r.Coeffs 0 (f.map r.ι) := by
  intro n
  rw [coeff_map]
  exact Span.scalar _ _

theorem indet (r : Frame K) : r.Coeffs 0 X := by
  intro n
  rw [coeff_X]
  split
  · exact Span.one _
  · exact Span.zero _ _

theorem num (r : Frame K) (n : ℕ) [n.AtLeastTwo] : r.Coeffs 0 (OfNat.ofNat n) := by
  rw [← C_ofNat]
  exact const (Span.num r n)

theorem add (a : r.Coeffs d f) (b : r.Coeffs e g) : r.Coeffs (d ⊔ e) (f+g) := by
  intro n; rw [coeff_add]; exact (a n).add (b n)
theorem neg (a : r.Coeffs d f) : r.Coeffs d (-f) := by
  intro n; rw [coeff_neg]; exact (a n).neg
theorem sub (a : r.Coeffs d f) (b : r.Coeffs e g) : r.Coeffs (d ⊔ e) (f-g) := by
  intro n; rw [coeff_sub]; exact (a n).sub (b n)
theorem mul (a : r.Coeffs d f) (b : r.Coeffs e g) : r.Coeffs (d+e) (f*g) := by
  intro n
  rw [coeff_mul]
  apply Span.sum
  intro i _
  exact (a _).mul (b _)

theorem pow (a : r.Coeffs d f) (n : ℕ) : r.Coeffs (n • d) (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul,← C_1]; exact const (Span.one _)
  | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul a

theorem trunc (a : r.Coeffs d f) {n : ℕ} (dg : g.natDegree < n)
    (h : X^n ∣ f-g) : r.Coeffs d g := by
  intro i
  by_cases hi : i<n
  · have hc := X_pow_dvd_iff.mp h i hi
    rw [coeff_sub,sub_eq_zero] at hc
    rw [← hc]; exact a i
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Span.zero _ _

theorem shift (a : r.Coeffs d f) {n : ℕ} (h : f = X^n*g) : r.Coeffs d g := by
  intro i
  have he := a (i+n)
  rw [h,coeff_X_pow_mul] at he
  exact he

theorem eval {x : K} (a : r.Coeffs d f) (b : r.Span e x)
    {n : ℕ} (hn : f.natDegree ≤ n) : r.Span (d+n • e) (f.eval x) := by
  rw [eval_eq_sum_range]
  apply Span.sum
  intro i hi
  apply ((a _).mul (b.pow i)).extend
  exact add_le_add le_rfl (nsmul_le_nsmul_left (zero_le)
    ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hn))

end Coeffs
end Frame
end Sparse.Four
