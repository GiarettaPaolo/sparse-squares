import Sparse.FourGrid
import Sparse.FourBaseline

/-!
The actual baseline at the normalized second differences. Only positive
powers of X are needed after shifting by 6P.
-/
open Polynomial Finset Sparse.Local
noncomputable section
namespace Sparse.Four

variable {K : Type*} [Field K] (ι : ℚ →+* K) {x y : K}

theorem diff_one (h : x*y=1) :
    x * diff ι 1 x y = -(1-x)^2 := by
  simp only [diff,Nat.cast_one,one_pow,inv_one,map_one,one_mul]
  rw [mul_sub,h]; ring

/-- Clear a negative Laurent tail by a monomial of degree d. -/
theorem clear_eval (h : x*y=1) (a : ℚ[X]) {d : ℕ} (ha : a.natDegree ≤ d) :
    ∃ b : ℚ[X], b.natDegree ≤ d+a.natDegree ∧
      b.eval₂ ι x = x^d * a.eval₂ ι (diff ι 1 x y) := by
  let t (j : ℕ) : ℚ[X] := C (a.coeff j) * (X^(d-j) * (-((1-X)^2))^j)
  refine ⟨∑ j ∈ range (a.natDegree+1), t j,?_,?_⟩
  · apply (natDegree_sum_le _ _).trans
    apply Finset.sup_le
    intro i hi
    have hi' := mem_range.mp hi
    have hd : (1-X:ℚ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow,natDegree_pow,natDegree_neg,natDegree_pow]
    have := Nat.mul_le_mul_left i (Nat.mul_le_mul_left 2 hd)
    omega
  · rw [eval₂_finsetSum, eval₂_eq_sum_range, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    unfold t
    rw [eval₂_mul,eval₂_C,eval₂_mul,eval₂_pow,eval₂_X,eval₂_pow,eval₂_neg,eval₂_pow,
      eval₂_sub,eval₂_one,eval₂_X, ← diff_one ι h, mul_pow, ← mul_assoc (x^(d-j)),
      ← pow_add,Nat.sub_add_cancel (by omega : j ≤ d)]
    ring

private theorem w_ne (h : x*y=1) (hinj : Function.Injective (eval₂RingHom ι x)) :
    diff ι 1 x y ≠ 0 := by
  have hx : 1 - x ≠ 0 := by
    intro hh
    have he : (1-X:ℚ[X]) = 0 := hinj (by simp [hh])
    have := congrArg (fun f : ℚ[X] => f.coeff 0) he
    simp at this
  exact right_ne_zero_of_mul (show x * diff ι 1 x y ≠ 0 by
    rw [diff_one ι h]; exact neg_ne_zero.mpr (pow_ne_zero _ hx))

/-- The factor d_P/d_1, in geometric-sum coordinates. -/
theorem ratio_eq (h : x*y=1) (hinj : Function.Injective (eval₂RingHom ι x))
    {P : ℕ} (hp : 0 < P) {q : ℚ[X]}
    (hq : (X*q).eval₂ ι (diff ι 1 x y) = diff ι P (x^P) (y^P)) :
    x^(P-1) * q.eval₂ ι (diff ι 1 x y) =
      ι (((P:ℚ)^2)⁻¹) * (S P).eval₂ ι x ^ 2 := by
  have hS : (1-x) * (S P).eval₂ ι x = 1-x^P := by
    rw [mul_comm]; simpa using congrArg (eval₂RingHom ι x) (geom P)
  have he : x^P * diff ι P (x^P) (y^P) =
      ι (((P:ℚ)^2)⁻¹) * (-(1-x^P)^2) := by
    have hi : x^P * y^P = 1 := by rw [← mul_pow,h,one_pow]
    have hz : x^P * (2-x^P-y^P) = -(1-x^P)^2 := by rw [mul_sub,hi]; ring
    unfold diff
    rw [mul_left_comm,hz]
  rw [eval₂_mul,eval₂_X] at hq
  apply mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul (show x*y ≠ 0 by rw [h]; simp))
      (w_ne ι h hinj))
  calc
    _ = x^(P-1+1) * (diff ι 1 x y * q.eval₂ ι (diff ι 1 x y)) := by rw [pow_succ]; ring
    _ = _ := by
      rw [Nat.sub_add_cancel hp,hq,he,← hS,diff_one ι h]
      ring


/-- A sixth-order jet gives both order-twelve congruences and the degree
bound. The equality in the field identifies the polynomial with the formula. -/
theorem baseline_of_jet (h : x*y=1) (hinj : Function.Injective (eval₂RingHom ι x))
    {P : ℕ} (hp : 0 < P) {q k : ℚ[X]}
    (dq : q.natDegree ≤ P-1) (dk : k.natDegree < 6)
    (hq : (X*q).eval₂ ι (diff ι 1 x y) = diff ι P (x^P) (y^P))
    (hk : X^6 ∣ 1-q^6*k) :
    ∃ F : ℚ[X], Baseline P F ∧ F.eval₂ ι x =
      -2 * x^(6*P) * (q.eval₂ ι (diff ι 1 x y))^6 * k.eval₂ ι (diff ι 1 x y) := by
  obtain ⟨b,db,hb⟩ := clear_eval ι h k (d:=6) dk.le
  let F : ℚ[X] := C (-2:ℚ) * (C (((P:ℚ)^2)⁻¹) * (S P)^2)^6 * b
  have he : F.eval₂ ι x =
      -2 * x^(6*P) * (q.eval₂ ι (diff ι 1 x y))^6 * k.eval₂ ι (diff ι 1 x y) := by
    unfold F
    simp only [eval₂_mul,eval₂_C,eval₂_pow,hb]
    rw [map_neg,map_ofNat,← ratio_eq ι h hinj hp hq,mul_pow,← pow_mul,
        show 6*P=(P-1)*6+6 by omega, pow_add]
    ring
  refine ⟨F, ⟨?_,?_,?_⟩,he⟩
  · have hs : (S P).natDegree < P := by
      unfold S
      apply lt_of_le_of_lt (natDegree_sum_le _ _) _
      exact Finset.sup_lt_iff hp |>.mpr fun j hj => by
        simp only [Function.comp_apply,natDegree_X_pow]; exact mem_range.mp hj
    unfold F
    apply lt_of_le_of_lt natDegree_mul_le
    have dA := natDegree_C_mul_le (((P:ℚ)^2)⁻¹) ((S P)^2)
    have dB := natDegree_C_mul_le (-2:ℚ) ((C (((P:ℚ)^2)⁻¹) * (S P)^2)^6)
    rw [natDegree_pow] at dA dB
    omega
  · obtain ⟨r,hr⟩ := hk
    have dr : r.natDegree ≤ 6*(P-1) := by
      by_cases rz : r = 0
      · simp [rz]
      have hh := natDegree_sub_le 1 (q^6*k)
      rw [hr,natDegree_mul (pow_ne_zero _ X_ne_zero) rz,natDegree_X_pow,natDegree_one] at hh
      have hh' := natDegree_mul_le (p:=q^6) (q:=k)
      rw [natDegree_pow] at hh'
      omega
    obtain ⟨a,_,ha⟩ := clear_eval ι h r dr
    refine ⟨C 2 * a,hinj ?_⟩
    have hv := congrArg (eval₂RingHom ι (diff ι 1 x y)) hr
    simp only [coe_eval₂RingHom,eval₂_sub,eval₂_one,eval₂_mul,eval₂_pow,eval₂_X] at hv
    simp only [coe_eval₂RingHom,eval₂_add,he,eval₂_mul,eval₂_C,eval₂_pow,
      eval₂_sub,eval₂_one,eval₂_X,ha]
    rw [map_ofNat]
    calc
      _ = 2*x^(6*P)*(1-(q.eval₂ ι (diff ι 1 x y))^6*k.eval₂ ι (diff ι 1 x y)) := by ring
      _ = 2*x^(6*(P-1))*(x * diff ι 1 x y)^6*r.eval₂ ι (diff ι 1 x y) := by
        rw [hv,show 6*P=6*(P-1)+6 by omega,pow_add]; ring
      _ = _ := by rw [diff_one ι h]; ring
  · unfold F
    rw [mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _


private theorem link_degree {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {a b : ℚ[X]} (da : a.natDegree ≤ m-1) (db : b.natDegree ≤ n-1) :
    (a*b.comp (X*a)).natDegree ≤ m*n-1 := by
  apply natDegree_mul_le.trans
  have hd : (X*a).natDegree ≤ m := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have he : (b.comp (X*a)).natDegree ≤ (n-1)*m :=
    natDegree_comp_le.trans (Nat.mul_le_mul db hd)
  rw [Nat.mul_comm m n]
  have hh : (n-1)*m+m=n*m := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hn]
  omega

/-- Construction of the actual shifted baseline from any of the Taylor jets
for the three grid sizes. P is m*J*L. -/
theorem Jets.baseline (h : x*y=1) (hinj : Function.Injective (eval₂RingHom ι x))
    {m J L : ℕ} (hm : 0<m) (hJ : 0<J) (hL : 0<L) {δ : ℚ}
    (j : Jets (gridPoly 1 m) (combined m J L) δ) :
    let P := m*J*L
    let w := diff ι 1 x y
    let c := diff ι P (x^P) (y^P)
    ∃ F : ℚ[X], Baseline P F ∧ F.eval₂ ι x =
      -2 * x^(6*P) * (c/w)^6 * j.k.eval₂ ι w := by
  intro P w c
  let q := gridPoly 1 m * (combined m J L).comp (X*gridPoly 1 m)
  have hp : 0 < P := Nat.mul_pos (Nat.mul_pos hm hJ) hL
  have dq : q.natDegree ≤ P-1 := by
    unfold q P
    rw [Nat.mul_assoc]
    exact link_degree hm (Nat.mul_pos hJ hL) (grid_degree _ _)
      (link_degree hJ hL (grid_degree _ _) (grid_degree _ _))
  have he : (X*q).eval₂ ι w = c := by
    rw [show X*q = (X*combined m J L).comp (X*gridPoly 1 m) by
        unfold q; rw [mul_comp,X_comp,mul_assoc],eval₂_comp]
    unfold w c P
    rw [grid_eval ι (by decide : 0 < 1) h,Nat.one_mul,
        combined_eval ι hm hJ (by rw [← mul_pow,h,one_pow]),← pow_mul,← pow_mul,
        ← pow_mul,← pow_mul,Nat.mul_assoc m J L]
  obtain ⟨F,bF,eF⟩ := baseline_of_jet ι h hinj hp dq j.dk he j.kjet
  rw [eval₂_mul,eval₂_X] at he
  have hr : c/w = q.eval₂ ι w := (div_eq_iff (w_ne ι h hinj)).mpr (by rw [←he,mul_comm])
  rw [hr]
  exact ⟨F,bF,eF⟩

end Sparse.Four
