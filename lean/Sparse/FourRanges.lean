import Sparse.FourInstance
import Sparse.FourLow

/-! The three boxes for the instantiated construction. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
open Values
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {K : Type*} [Field K] {δ : ℚ} {t : ℕ}

theorem FineData.degrees {j : Jets (AA t) (CC t) δ} (f : FineData j) (ht : 0<t) :
    f.D.natDegree ≤ 17*t ∧ f.F.natDegree ≤ 237*t ∧ f.G.natDegree ≤ 11*t := by
  have hh : (X*AA t).natDegree ≤ t := Upper.degree_grid _ _ ht
  have hk := j.dk
  have hl := j.dl
  have ha : (AA t).natDegree ≤ t-1 := grid_degree _ _
  refine ⟨quotient_degree f.hD ?_,quotient_degree f.hF ?_,quotient_degree f.hG ?_⟩
  · exact (natDegree_sub_le _ _).trans (by rw [natDegree_pow]; omega)
  · have hd : (j.f.comp (X*AA t)).natDegree ≤ 237*t :=
      natDegree_comp_le.trans (Nat.mul_le_mul (Nat.le_of_lt_succ j.df) hh)
    have h := natDegree_mul_le (p:=(X:ℚ[X])^6) (q:=j.k)
    rw [natDegree_X_pow] at h
    exact (natDegree_sub_le _ _).trans (by omega)
  · have hd : (j.g.comp (X*AA t)).natDegree ≤ 11*t :=
      natDegree_comp_le.trans (Nat.mul_le_mul (Nat.le_of_lt_succ j.dg) hh)
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_pow]; omega)

namespace Frame

local macro "dims" : tactic => `(tactic|
  (simp only [dx,du,dv,dz,show (0:Dim)=(0,0,0,0) from rfl,Prod.mk_add_mk,Prod.mk_sup_mk,
    Prod.smul_mk,smul_eq_mul,Prod.mk_le_mk,Nat.mul_zero,mul_one,zero_add,add_zero,
    Nat.zero_mul,le_refl,true_and,and_true] <;> omega))

variable (r : Frame K) {j : Jets (AA r.t) (CC r.t) δ} {lam gam : ℚ}

theorem s_span {up : Upper r.t}
    (M : Middle (r.polys j lam) (up.jc.map r.ι)) :
    r.Span (120,237,0,79) (M.s.eval r.u) := by
  have hs := (M.support (r.shape j lam 1) (Coeffs.mapped r j.f) (Coeffs.mapped r j.g)
    (Coeffs.mapped r up.jc)).1
  exact hs.eval (r.shape j lam 1).hu (Nat.le_of_lt_succ M.ds)

theorem h_span (ht : 0<r.t) {up : Upper r.t}
    (M : Middle (r.polys j lam) (up.jc.map r.ι)) :
    r.Span (120,1658+237*r.t,0,80) (M.h.eval r.u) := by
  have hs := (M.support (r.shape j lam 1) (Coeffs.mapped r j.f) (Coeffs.mapped r j.g)
    (Coeffs.mapped r up.jc)).2
  have hd := M.degree (natDegree_map_le.trans (up.djc ht))
  exact (hs.eval (r.shape j lam 1).hu hd).extend (by dims)

theorem y_span (j : Jets (AA r.t) (CC r.t) δ) (lam gam : ℚ) :
    r.Span (60,711,0,33) (r.vals j lam gam).y := by
  let b := r.polys j lam
  have hs := ((r.shape j lam 1).bounds (b:=b) (Coeffs.mapped r j.f)
    (Coeffs.mapped r j.g)).2.1
  have h := hs.eval (r.shape j lam 1).hu b.degrees.2.1
  rw [b.ey] at h
  exact h

theorem U_span (j : Jets (AA r.t) (CC r.t) δ) (lam gam : ℚ) :
    r.Span (96,948,0,41) (r.vals j lam gam).U := by
  let b := r.polys j lam
  have hs := ((r.shape j lam 1).bounds (b:=b) (Coeffs.mapped r j.f)
    (Coeffs.mapped r j.g)).2.2.2
  have h := hs.eval (r.shape j lam 1).hu b.degrees.2.2.2
  rw [b.eU] at h
  exact h

theorem vq_span (up : Upper r.t) :
    r.Span (0,0,r.t-238,0) (up.vq.eval₂ r.ι r.v) := by
  exact (((Span.coarse r).diff' (Span.invcoarse r) _).eval _ up.dq).extend (by dims)

theorem j_span (ht : 0<r.t) (up : Upper r.t) :
    r.Span (0,237*r.t,0,0) (up.j.eval₂ r.ι r.v) := by
  rw [r.grid1 ht,← eval₂_comp r.ι]
  exact (((Span.mid r).diff' (Span.invmid r) _).eval _ (up.djc ht)).extend (by dims)

theorem Bp_span : r.Span (0,0,0,10) r.Bp :=
  ((Span.high r).pow 10).add (Span.num _ 2)

theorem Bm_span : r.Span (0,0,0,10) r.Bm := (Span.invhigh r).pow 10

theorem orientation_spans {x y : K} (ht : 2 ≤ r.t) (o : OrientJets r.t)
    (hxy : x*y=1) (hx : r.Span du x) (hy : r.Span du y) :
    let a := orient r.ι (by omega : 0 < r.t) ht o x y hxy
    r.Span (0,238*r.t,0,0) a.dθ ∧ r.Span (0,594,0,0) a.ob ∧
      r.Span (0,476*r.t,0,0) a.d := by
  let R := r.ι ((r.t:ℚ)^2)
  let b := r.ι ((((r.t*r.t:ℕ):ℚ)^2)⁻¹)
  have hR : r.Span 0 R := Span.scalar r _
  have hb : r.Span 0 b := Span.scalar r _
  have h1 : r.Span du (1-x) := (Span.one r).sub hx
  refine ⟨?_,?_,?_⟩
  · exact ((((hR.pow 238).neg.mul (hx.pow 238)).mul (h1.eval _ o.degD))).extend (by dims)
  · exact ((((hb.mul hR).pow 238).mul (hy.pow 119)).mul
      (h1.eval _ (Nat.le_of_lt_succ o.degH))).extend (by decide)
  · exact ((((hb.mul (hR.pow 2)).pow 238).mul (hx.pow 119)).mul
      (h1.eval _ o.degG)).extend (by dims)

theorem oriented (ht : 2 ≤ r.t) (o : OrientJets r.t) :
    let a := r.plus ht o
    let m := r.minus ht o
    r.Span (0,238*r.t,0,10) (r.Bp*a.dθ+r.Bm*m.dθ) ∧
    r.Span (0,594,0,10) (r.Bp*a.ob+r.Bm*m.ob) ∧
    r.Span (0,476*r.t,0,10) (r.den ht o) := by
  obtain ⟨a,b,c⟩ := r.orientation_spans ht o (r.cancel_mid) (Span.mid r) (Span.invmid r)
  obtain ⟨A,B,C⟩ := r.orientation_spans ht o
    (by rw [mul_comm,r.cancel_mid] : r.x⁻¹^r.t*r.x^r.t=1) (Span.invmid r) (Span.mid r)
  exact ⟨((r.Bp_span.mul A).plus (r.Bm_span.mul a)).extend (by dims),
    (r.Bp_span.mul B).plus (r.Bm_span.mul b),
    ((r.Bp_span.mul C).plus (r.Bm_span.mul c)).extend (by dims)⟩


def rad (d : Dim) : ℤ :=
  ((d.1 + d.2.1*r.t + d.2.2.1*(r.t*r.t) + d.2.2.2*r.P : ℕ) : ℤ)

theorem Span.low {r : Frame K} {d : Dim} {f : K} (h : r.Span d f) :
    r.Low (-r.rad d) f ∧ r.revF.Low (-r.rad d) f := by
  induction h with
  | plus _ _ ha hb => exact ⟨ha.1.plus hb.1,ha.2.plus hb.2⟩
  | atom a i j k l hi hj hk hl =>
    have h1 := mul_le_mul_of_nonneg_right hj.1 (Int.natCast_nonneg r.t)
    have h2 := mul_le_mul_of_nonneg_right hj.2 (Int.natCast_nonneg r.t)
    have h3 := mul_le_mul_of_nonneg_right hk.1 (Int.natCast_nonneg (r.t*r.t))
    have h4 := mul_le_mul_of_nonneg_right hk.2 (Int.natCast_nonneg (r.t*r.t))
    have h5 := mul_le_mul_of_nonneg_right hl.1 (Int.natCast_nonneg r.P)
    have h6 := mul_le_mul_of_nonneg_right hl.2 (Int.natCast_nonneg r.P)
    have bound : -r.rad d ≤ r.idx i j k l ∧ r.idx i j k l ≤ r.rad d := by
      unfold rad idx
      unfold P at *
      push_cast at *
      rw [neg_mul] at h1 h3 h5
      omega
    constructor
    · exact ((Low.scalar r a).mul (Low.atom r _)).weaken (by rw [zero_add]; exact bound.1)
    · have he : r.x^(r.idx i j k l)=r.revF.x^(-r.idx i j k l) := by
        unfold revF
        dsimp
        rw [zpow_neg,inv_zpow,inv_inv]
      rw [he]
      exact ((Low.scalar r.revF a).mul (Low.atom r.revF _)).weaken
        (by rw [zero_add]; exact neg_le_neg bound.2)

theorem Span.laurent {r : Frame K} {d : Dim} {f : K} (h : r.Span d f) :
    r.Laurent f := h.low.1.laurent

theorem err_boxes (ht : 2 ≤ r.t) (f : FineData j) (up : Upper r.t) (o : OrientJets r.t)
    (hlam : lam ≠ 0) (M : Middle (r.polys j lam) (up.jc.map r.ι))
    (hgam : gam ≠ 0) :
    let e := r.rem ht f up o hlam M hgam
    r.Span (237*r.t+12,0,0,162) (fine e) ∧
    r.Span (156,2000+952*r.t,0,162) (mid e) ∧
    r.Span (276,1200,2*r.t,162) (coarse e) := by
  intro e
  have h := r.shape j lam gam
  have h0 : 0<r.t := by omega
  obtain ⟨hd,hF,hG⟩ := f.degrees h0
  have hD' : r.Span (17*r.t,0,0,0) e.D := (h.hw.eval f.D hd).extend (by dims)
  have hF' : r.Span (237*r.t,0,0,0) e.F := (h.hw.eval f.F hF).extend (by dims)
  have hG' : r.Span (11*r.t,0,0,0) e.G := (h.hw.eval f.G hG).extend (by dims)
  have hs : r.Span (120,237,0,79) e.s := r.s_span M
  have hh : r.Span (120,1658+237*r.t,0,80) e.h := r.h_span h0 M
  have hJ : r.Span (0,237*r.t,0,0) e.j := r.j_span h0 up
  have hV : r.Span (0,0,r.t-238,0) e.vq := r.vq_span up
  have hU := r.U_span j lam gam
  have hθ : r.Span (0,238*r.t,0,10) e.dθ := (r.oriented ht o).1
  have hob : r.Span (0,594,0,10) e.ob := (r.oriented ht o).2.1
  have hd' : r.Span (0,476*r.t,0,10) e.d := (r.oriented ht o).2.2
  have h2 := Span.num r 2
  have h4 := Span.num r 4
  have hw := h.hw
  have hu := h.hu
  have hc := h.hc
  have hb := h.hB
  have hl := h.hl
  have hg := h.hg
  have hz := h.hz
  refine ⟨?_,?_,?_⟩
  · have a := ((((h2.mul hl).mul (hb.pow 3)).mul
      ((hw.pow 6).sub ((h2.mul (hc.pow 6)).mul h.hk))).mul hD')
    have b := (((((hl.pow 2).mul (hb.pow 4)).mul hc).mul (hw.pow 12)).mul (hD'.pow 2))
    have d := (((h4.mul (hb.pow 2)).mul (hc.pow 5)).mul (((hc.pow 6).mul hG').sub hF'))
    exact ((hb.pow 28).mul ((a.add b).add d)).extend (by dims)
  · have a := ((((hb.pow 14).mul hc).mul (hw.pow 36)).mul
       (((hb.pow 2).mul hh).sub ((hθ.mul (hc.sub hJ)).mul hs)))
    have b := ((((h2.mul hg).mul (hb.pow 22)).mul hd').mul hU)
    have d := ((((((hg.pow 2).mul (hb.pow 28)).mul hc).mul (hw.pow 36)).mul
      (hu.pow 238)).mul (hd'.pow 2))
    exact ((a.add b).add d).extend (by dims)
  · have a := (((((h2.neg.mul hz).mul (hb.pow 8)).mul hV).mul hs).mul
       (hU.sub ((((hg.mul hc).mul (hb.pow 6)).mul (hw.pow 36)).mul hob)))
    have b := ((((((hz.pow 2).mul hc).mul (hw.pow 36)).mul (hu.pow 238)).mul
       (hV.pow 2)).mul (hs.pow 2))
    exact (a.add b).extend (by dims)

end Frame
end Sparse.Four
