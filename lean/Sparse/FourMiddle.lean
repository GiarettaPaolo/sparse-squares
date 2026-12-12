import Sparse.FourBox

/-! Division of the middle error in the formal u variable, preserving the
bounds on the fine and period exponents in its coefficients. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
open Values
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {K : Type*} [Field K]

structure Middle {x : Values K} (b : WithU x) (j : K[X]) where
  s : K[X]
  h : K[X]
  ds : s.natDegree < 238
  div : b.vals.t*b.vals.Q - (C x.c-j)*s = X^238*h
  congr : X^238 ∣ -2*(C x.a)*b.g*quot6 (C x.c) j*b.vals.Q - s

namespace Middle
variable {x : Values K} {b : WithU x} {j : K[X]}

theorem construct (b : WithU x) (j : K[X]) (hf : X^238 ∣ j^6*b.g-b.f) :
    Nonempty (Middle b j) := by
  obtain ⟨e,he⟩ := hf
  let m₁ := -2*(C x.a)*b.g*quot6 (C x.c) j*b.vals.Q
  obtain ⟨s,ds,hs⟩ := truncate_at_zero m₁ (by decide : 0 < 238)
  refine ⟨⟨s,(C x.c-j)*((m₁-s) /ₘ X^238) - (2*C x.a*e*b.vals.Q),ds,?_,hs⟩⟩
  have hdiv : m₁-s=X^238*((m₁-s) /ₘ X^238) := by
    have hz := (modByMonic_eq_zero_iff_dvd (monic_X_pow 238)).mpr hs
    rw [modByMonic_eq_sub_mul_div,sub_eq_zero] at hz
    exact hz
  have ht : b.vals.t*b.vals.Q=(C x.c-j)*m₁+X^238*(-2*C x.a*e*b.vals.Q) :=
    split_m X (C x.c) j b.f b.g (C x.a) e b.vals.Q he
  rw [ht]
  calc
    _ = (C x.c-j)*(m₁-s)+X^238*(-2*C x.a*e*b.vals.Q) := by ring
    _ = _ := by nth_rw 1 [hdiv]; ring

theorem at_u (M : Middle b j) :
    x.t*x.Q-(x.c-j.eval x.u)*M.s.eval x.u=x.u^238*M.h.eval x.u := by
  simpa only [eval_sub,eval_mul,b.et,b.eQ,eval_C,eval_X,eval_pow] using
    congrArg (eval x.u) M.div

theorem degree (M : Middle b j) {J : ℕ} (hj : j.natDegree ≤ 237*J) :
    M.h.natDegree ≤ 1658+237*J := by
  obtain ⟨dt,_,dq,_⟩ := b.degrees
  have dc := natDegree_sub_le (C x.c) j
  rw [natDegree_C] at dc
  have ds := M.ds
  have hd := natDegree_mul_le (p:=b.vals.t) (q:=b.vals.Q)
  have he := natDegree_mul_le (p:=C x.c-j) (q:=M.s)
  apply quotient_degree M.div
  exact (natDegree_sub_le _ _).trans (by omega)

theorem support {r : Frame K} (M : Middle b j) (h : r.Shape x)
    (hf : r.Coeffs 0 b.f) (hG : r.Coeffs 0 b.g) (hj : r.Coeffs 0 j) :
    r.Coeffs (120,0,0,79) M.s ∧ r.Coeffs (120,0,0,80) M.h := by
  obtain ⟨ht,_,hQ,_⟩ := h.bounds hf hG
  have hc := Frame.Coeffs.const h.hc
  have ha := Frame.Coeffs.const h.ha
  have h6 : r.Coeffs (0,0,0,5) (quot6 (C x.c) j) :=
    (((((hc.pow 5).add ((hc.pow 4).mul hj)).add
        ((hc.pow 3).mul (hj.pow 2))).add ((hc.pow 2).mul (hj.pow 3))).add
        (hc.mul (hj.pow 4))).add (hj.pow 5)
  have hm : r.Coeffs (120,0,0,79) M.s :=
    (((((Frame.Coeffs.num r 2).neg.mul ha).mul hG).mul h6).mul hQ).trunc M.ds M.congr
  exact ⟨hm,((ht.mul hQ).sub ((hc.sub hj).mul hm)).shift M.div⟩

end Middle

abbrev AA (t : ℕ) := gridPoly 1 t
abbrev BB (t : ℕ) := gridPoly t t
abbrev CC (t : ℕ) := combined t t t
abbrev DD (t : ℕ) := gridPoly (t*t) t

structure Upper (t : ℕ) where
  j : ℚ[X]
  vq : ℚ[X]
  dj : j.natDegree < 238
  dq : vq.natDegree ≤ t-238
  vjet : X*DD t-j=X^238*vq

namespace Upper
variable {t : ℕ} {δ : ℚ} (a : Upper t)

theorem degree_grid (s t : ℕ) (ht : 0<t) :
    (X*gridPoly s t).natDegree ≤ t := by
  have hp := natDegree_mul_le (p:=X) (q:=gridPoly s t)
  rw [natDegree_X] at hp
  have := grid_degree s t
  omega

theorem construct (ht : 238≤t) : Nonempty (Upper t) := by
  obtain ⟨j,dj,vq,hv⟩ := truncate_at_zero (X*DD t) (by decide : 0<238)
  refine ⟨⟨j,vq,dj,?_,hv⟩⟩
  apply quotient_degree hv
  have := degree_grid (t*t) t (by omega)
  unfold DD
  exact (natDegree_sub_le _ _).trans (by omega)

def jc (a : Upper t) := a.j.comp (X*BB t)

theorem djc (ht : 0<t) : a.jc.natDegree ≤ 237*t :=
  natDegree_comp_le.trans (Nat.mul_le_mul (Nat.le_of_lt_succ a.dj) (degree_grid t t ht))

theorem jc_mod : X^238 ∣ X*CC t-a.jc := by
  have hh := congrArg (fun P : ℚ[X] => P.comp (X*BB t)) a.vjet
  rw [sub_comp,mul_comp (X^238),pow_comp,X_comp,mul_pow,← combined_grid] at hh
  exact ⟨(BB t)^238*a.vq.comp (X*BB t), by rw [← mul_assoc]; exact hh⟩

theorem jc_jet (j : Jets (AA t) (CC t) δ) : X^238 ∣ a.jc^6*j.g-j.f := by
  have hh := dvd_trans a.jc_mod (sub_dvd_pow_sub_pow (X*CC t) a.jc 6)
  rw [show a.jc^6*j.g-j.f =
    ((X*CC t)^6*j.g-j.f)-((X*CC t)^6-a.jc^6)*j.g by ring]
  exact dvd_sub j.fjet (dvd_mul_of_dvd_left hh _)

theorem map_jc_jet (j : Jets (AA t) (CC t) δ) (ι : ℚ →+* K) :
    X^238 ∣ (a.jc.map ι)^6*(j.g.map ι)-j.f.map ι := by
  obtain ⟨b,hb⟩ := a.jc_jet j
  refine ⟨b.map ι,?_⟩
  simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X] using
    congrArg (Polynomial.map ι) hb

end Upper
end Sparse.Four
