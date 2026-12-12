import Sparse.FourReach

/-! Polynomial arithmetic in the intermediate variable. The coefficient
bounds only involve the fine and period variables, so the division at u=0
does not enlarge either of those supports. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
open Values
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {K : Type*} [Field K]

structure WithU (x : Values K) where
  f : K[X]
  g : K[X]
  df : f.natDegree ≤ 237
  dg : g.natDegree ≤ 11
  ef : f.eval x.u = x.f
  eg : g.eval x.u = x.g

namespace WithU
variable {x : Values K} (b : WithU x)

def vals (b : WithU x) : Values K[X] :=
  ⟨C x.w,X,C x.v,C x.c,C x.B,C x.lam,C x.gam,C x.a,C x.η,C x.z,
    C x.k,C x.l,b.f,b.g⟩

theorem et : (b.vals.t).eval x.u=x.t := by
  simp [Values.t,vals,b.ef,b.eg]

theorem ey : (b.vals.y).eval x.u=x.y := by
  simp only [Values.y,adj,Values.i,Values.r,inum,rnum,alpha,Values.l6,tnum,Values.t,vals,
    eval_sub,eval_neg,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add,b.ef,b.eg]

theorem eQ : (b.vals.Q).eval x.u=x.Q := by
  unfold Values.Q mq
  simp only [eval_neg,eval_mul,eval_pow,eval_add,b.ey,b.et]
  simp only [Values.i,Values.r,inum,rnum,Values.l6,tnum,Values.t,vals,
    eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat,eval_add,b.ef,b.eg]

theorem eU : (b.vals.U).eval x.u=x.U := by
  unfold Values.U middleBase
  simp only [eval_mul,eval_pow,eval_add,b.ey,b.et]
  simp only [Values.l6,tnum,vals,eval_sub,eval_mul,
    eval_pow,eval_C,eval_X,eval_ofNat]

theorem eL : b.vals.l6=C x.l6 := by
  simp [vals,Values.l6,tnum,C_ofNat]

end WithU

section
variable {a b : K[X]} {i j : ℕ}

private theorem md (ha : a.natDegree ≤ i) (hb : b.natDegree ≤ j) :
    (a*b).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add ha hb)
private theorem ad (ha : a.natDegree ≤ i) (hb : b.natDegree ≤ j) :
    (a+b).natDegree ≤ max i j := (natDegree_add_le _ _).trans (max_le_max ha hb)
private theorem sd (ha : a.natDegree ≤ i) (hb : b.natDegree ≤ j) :
    (a-b).natDegree ≤ max i j := (natDegree_sub_le _ _).trans (max_le_max ha hb)
private theorem pd (ha : a.natDegree ≤ i) (n : ℕ) :
    (a^n).natDegree ≤ n*i := by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ ha
private theorem nd (ha : a.natDegree ≤ i) : (-a).natDegree ≤ i := by
  rwa [natDegree_neg]

end

namespace WithU
variable {x : Values K} (b : WithU x)

theorem degrees :
    b.vals.t.natDegree ≤ 237 ∧ b.vals.y.natDegree ≤ 711 ∧
    b.vals.Q.natDegree ≤ 1659 ∧ b.vals.U.natDegree ≤ 948 := by
  have hc : b.vals.c.natDegree ≤ 0 := (natDegree_C _).le
  have hw : b.vals.w.natDegree ≤ 0 := (natDegree_C _).le
  have ha : b.vals.a.natDegree ≤ 0 := (natDegree_C _).le
  have he : b.vals.η.natDegree ≤ 0 := (natDegree_C _).le
  have hl : b.vals.lam.natDegree ≤ 0 := (natDegree_C _).le
  have hb : b.vals.B.natDegree ≤ 0 := (natDegree_C _).le
  have hu : b.vals.u.natDegree ≤ 1 := natDegree_X.le
  have hL : b.vals.l6.natDegree ≤ 0 := by rw [b.eL]; exact (natDegree_C _).le
  have h2 : (2:K[X]).natDegree ≤ 0 := (natDegree_ofNat _).le
  have ht : b.vals.t.natDegree ≤ 237 :=
    md (md h2 ha) (sd b.df (md (pd hc 6) b.dg))
  have hr : b.vals.r.natDegree ≤ 237 :=
    ad (md (md h2 hL) (pd hu 17)) (md (md (pd hc 5) (pd hw 12)) ht)
  have hi : b.vals.i.natDegree ≤ 237 :=
    ad (md hL (pd hu 17)) (md (md (pd hc 5) (pd hw 12)) ht)
  have hα : (alpha b.vals.u b.vals.B b.vals.c b.vals.lam).natDegree ≤ 34 :=
    md (md (md hl (pd hb 2)) hc) (pd hu 34)
  have hy : b.vals.y.natDegree ≤ 711 :=
    md (md (md (nd he) (pd ha 3)) hr)
      (ad (sd (pd hα 2) (md (md hα (pd hw 12)) hi)) (md (pd hw 24) (pd hi 2)))
  have hQ : b.vals.Q.natDegree ≤ 1659 :=
    ad (md (md (md (md (nd (pd hb 6)) (pd ha 3)) (pd hu 102)) hr) (pd hi 3))
       (md (md (pd hc 2) ht) (pd hy 2))
  have hU : b.vals.U.natDegree ≤ 948 :=
    ad (md (pd hb 6)
      (ad (ad (md (md (pd hw 12) (pd hu 119)) hL)
        (md (md (md (pd hw 24) (pd hu 102)) (pd hc 5)) ht))
        (md (md (md hl (pd hb 2)) hc) (pd hu 136))))
      (md (md (md (pd hw 36) (pd hc 2)) ht) hy)
  exact ⟨ht,hy,hQ,hU⟩

end WithU

namespace Frame
variable {r : Frame K} {x : Values K}

structure Shape (r : Frame K) (x : Values K) : Prop where
  hw : r.Span dx x.w
  hu : r.Span du x.u
  hv : r.Span dv x.v
  hc : r.Span dz x.c
  hB : r.Span (0,0,0,5) x.B
  hl : r.Span 0 x.lam
  hg : r.Span 0 x.gam
  ha : r.Span 0 x.a
  he : r.Span 0 x.η
  hz : r.Span 0 x.z
  hk : r.Span (5,0,0,0) x.k
  hL : r.Span (7,0,0,0) x.l

theorem Shape.bounds (h : r.Shape x) {b : WithU x}
    (hf : r.Coeffs 0 b.f) (hG : r.Coeffs 0 b.g) :
    r.Coeffs (0,0,0,6) b.vals.t ∧
    r.Coeffs (60,0,0,33) b.vals.y ∧
    r.Coeffs (120,0,0,74) b.vals.Q ∧
    r.Coeffs (96,0,0,41) b.vals.U := by
  have hw : r.Coeffs dx b.vals.w := Coeffs.const h.hw
  have hu : r.Coeffs 0 b.vals.u := Coeffs.indet _
  have hc : r.Coeffs dz b.vals.c := Coeffs.const h.hc
  have hb : r.Coeffs (0,0,0,5) b.vals.B := Coeffs.const h.hB
  have hl : r.Coeffs 0 b.vals.lam := Coeffs.const h.hl
  have ha : r.Coeffs 0 b.vals.a := Coeffs.const h.ha
  have he : r.Coeffs 0 b.vals.η := Coeffs.const h.he
  have hk : r.Coeffs (5,0,0,0) b.vals.k := Coeffs.const h.hk
  have hL : r.Coeffs (7,0,0,0) b.vals.l := Coeffs.const h.hL
  have h2 := Coeffs.num r 2
  have hℓ : r.Coeffs (12,0,0,11) b.vals.l6 := by
    exact (hb.mul ((hw.pow 6).sub ((h2.mul (hc.pow 6)).mul hk))).sub
      ((((hl.mul (hb.pow 2)).mul hc).mul (hw.pow 5)).mul hL)
  have ht : r.Coeffs (0,0,0,6) b.vals.t := (h2.mul ha).mul (hf.sub ((hc.pow 6).mul hG))
  have hr : r.Coeffs (12,0,0,11) b.vals.r :=
    ((h2.mul hℓ).mul (hu.pow 17)).add (((hc.pow 5).mul (hw.pow 12)).mul ht)
  have hi : r.Coeffs (12,0,0,11) b.vals.i :=
    (hℓ.mul (hu.pow 17)).add (((hc.pow 5).mul (hw.pow 12)).mul ht)
  have hα : r.Coeffs (0,0,0,11) (alpha b.vals.u b.vals.B b.vals.c b.vals.lam) :=
    (((hl.mul (hb.pow 2)).mul hc).mul (hu.pow 34))
  have hy : r.Coeffs (60,0,0,33) b.vals.y :=
    ((he.neg.mul (ha.pow 3)).mul hr).mul (((hα.pow 2).sub
      ((hα.mul (hw.pow 12)).mul hi)).add ((hw.pow 24).mul (hi.pow 2)))
  have hQ : r.Coeffs (120,0,0,74) b.vals.Q :=
    (((((hb.pow 6).neg.mul (ha.pow 3)).mul (hu.pow 102)).mul hr).mul (hi.pow 3)).add
      (((hc.pow 2).mul ht).mul (hy.pow 2))
  have hU : r.Coeffs (96,0,0,41) b.vals.U :=
    ((hb.pow 6).mul ((((hw.pow 12).mul (hu.pow 119)).mul hℓ).add
      ((((hw.pow 24).mul (hu.pow 102)).mul (hc.pow 5)).mul ht) |>.add
      (((hl.mul (hb.pow 2)).mul hc).mul (hu.pow 136)))).add
      ((((hw.pow 36).mul (hc.pow 2)).mul ht).mul hy)
  exact ⟨ht,hy,hQ,hU⟩

end Frame
end Sparse.Four
