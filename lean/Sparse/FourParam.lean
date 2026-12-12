import Sparse.FourRealize
/-! Express the shifted input in the two free rational parameters.
The three inverse factors in the adjugate are absorbed by the cube of 1/λ. -/
open Polynomial
noncomputable section
namespace Sparse.Four
open Values
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {K : Type*} [Field K]

namespace Values
def yPoly (x : Values K) : K[X] :=
  let L := X*C (x.B*(x.w^6-2*x.c^6*x.k))-C (x.B^2*x.c*x.w^5*x.l)
  let T := X^2*C (2*(x.f-x.c^6*x.g))
  let R := C (2*x.u^17)*L+C (x.c^5*x.w^12)*T
  let I := C (x.u^17)*L+C (x.c^5*x.w^12)*T
  let b := C (x.B^2*x.c*x.u^34)
  (-C x.η)*R*(b^2-b*C (x.w^12)*I+C (x.w^24)*I^2)

theorem yPoly_eval (x : Values K) (h : x.a*x.lam=1) :
    x.yPoly.eval x.a = x.y := by
  have hL : x.a*(x.B*(x.w^6-2*x.c^6*x.k))-x.B^2*x.c*x.w^5*x.l = x.a*x.l6 := by
    unfold l6 tnum
    rw [mul_sub x.a (x.B * _) (x.lam * _ * _ * _ * _)]
    simp only [← mul_assoc,h,one_mul]
  have hT : x.a^2*(2*(x.f-x.c^6*x.g))=x.a*x.t := by unfold t; ring
  have hR : 2*x.u^17*(x.a*x.l6)+x.c^5*x.w^12*(x.a*x.t)=x.a*x.r := by
    unfold r rnum; ring
  have hI : x.u^17*(x.a*x.l6)+x.c^5*x.w^12*(x.a*x.t)=x.a*x.i := by
    unfold i inum; ring
  have hb : x.B^2*x.c*x.u^34=x.a*alpha x.u x.B x.c x.lam := by
    unfold alpha; simp only [← mul_assoc,h,one_mul]
  simp only [yPoly,eval_neg,eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_C,hL,hT,hR,hI,hb]
  unfold y adj
  ring
end Values

namespace Frame
variable (r : Frame K) {δ : ℚ} {j : Jets (AA r.t) (CC r.t) δ}

def rest (f : FineData j) : K[X] :=
  let W := -2*f.E.eval₂ r.ι r.u
  C (r.x^r.center) * (C (r.B^14*r.w^6*r.c^5*r.u^221*W) +
    C (r.B^8*r.w^18*r.c^2*r.u^119*W)*(r.vals j 1 1).yPoly)

private theorem param_identity (p a w u B c lam gam η gi k b D E y d vq s : K)
    (h : a*lam=1) :
    a * (p * input w u B c lam gam (η*gi) k b D (-2*a*E) y d vq s) =
      p*(B^16*c*w^6*D) + a*(p*(B^15*(1-2*b^6*k))) +
        a^2*(p*(B^14*w^6*c^5*u^221*(-2*E)+B^8*w^18*c^2*u^119*(-2*E)*y)) +
        gam*(p*a*B^14*c*w^18*u^119*d) + gi*(-p*a*η*c*w^18*u^119*vq*s) := by
  unfold input
  linear_combination p*B^16*c*w^6*D*h

variable {r} {f : FineData j} {h gam : ℚ}
theorem Ready.parameter (b : r.Ready j f) (hr : r.Faithful) (ht : 2 ≤ r.t)
    (up : Upper r.t) (o : OrientJets r.t) (hlam : h⁻¹ ≠ 0)
    (M : Middle (r.polys j h⁻¹) (up.jc.map r.ι)) (hgam : gam ≠ 0) :
    r.ι h * (r.x^r.center * block (r.rem ht f up o hlam M hgam)) =
      b.edge.eval₂ r.ι r.x + r.ι h * b.main.eval₂ r.ι r.x +
      (r.ι h)^2 * (r.rest f).eval (r.ι h) +
      r.ι gam * (r.x^r.center*r.ι h*r.B^14*r.c*r.w^18*r.u^119*r.den ht o) +
      r.ι gam⁻¹ * (-r.x^r.center*r.ι h*r.ι (2:ℚ)⁻¹*r.c*r.w^18*r.u^119*
        up.vq.eval₂ r.ι r.v*M.s.eval r.u) := by
  let e := r.rem ht f up o hlam M hgam
  have hw : r.w ≠ 0 := by
    intro hz
    have hh := diff_one r.ι (mul_inv_cancel₀ r.nx)
    change r.x*r.w= _ at hh
    rw [hz,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at hh
    have hn := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh)
    have hX : (1:ℚ[X])=X := hr (by simpa using hn)
    have := congrArg natDegree hX
    simp at this
  have hb : e.b = r.c/r.w := (eq_div_iff hw).mpr (by rw [mul_comm]; exact e.firstC.symm)
  have hunit : r.ι h*r.ι h⁻¹=1 := by
    rw [← map_mul,mul_inv_cancel₀ (by simpa using hlam),map_one]
  have hy : (r.vals j 1 1).yPoly.eval (r.ι h) = (r.vals j h⁻¹ gam).y := by
    have hu : (r.vals j h⁻¹ gam).a = r.ι h := by change r.ι h⁻¹⁻¹ = _; rw [inv_inv]
    have hx := (r.vals j h⁻¹ gam).yPoly_eval (by rw [hu]; exact hunit)
    rw [hu] at hx
    exact hx
  have hz : r.ι (2*gam)⁻¹ = r.ι (2:ℚ)⁻¹ * r.ι gam⁻¹ := by rw [mul_inv,map_mul]
  rw [b.edge_eval,b.main_eval]
  simp only [rest,eval_mul,eval_add,eval_C,hy]
  change r.ι h*(r.x^r.center*input r.w r.u r.B r.c (r.ι h⁻¹) (r.ι gam) (r.ι (2*gam)⁻¹)
    (j.k.eval₂ r.ι r.w) e.b (f.D.eval₂ r.ι r.w) (-2*r.ι h⁻¹⁻¹*f.E.eval₂ r.ι r.u)
    (r.vals j h⁻¹ gam).y (r.den ht o) (up.vq.eval₂ r.ι r.v) (M.s.eval r.u)) = _
  rw [hb,hz,inv_inv]
  exact param_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hunit

end Frame
end Sparse.Four
