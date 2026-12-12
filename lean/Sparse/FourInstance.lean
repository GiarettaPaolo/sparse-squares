import Sparse.FourMiddle

/-! Specialization of the Taylor constructions to a single grid. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
open Values
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {K : Type*} [Field K] {δ : ℚ} {t : ℕ}

structure FineData (j : Jets (AA t) (CC t) δ) where
  D : ℚ[X]
  F : ℚ[X]
  G : ℚ[X]
  E : ℚ[X]
  hD : AA t ^ 17 - j.l = X^7*D
  hF : X^6*j.k-j.f.comp (X*AA t) = X^12*F
  hG : j.k^2-j.g.comp (X*AA t) = X^12*G
  hE : (X*CC t)^6*j.g-j.f = X^238*E

theorem makeFine {j : Jets (AA t) (CC t) δ} {D : ℚ[X]}
    (hd : AA t ^ 17 - j.l = X^7*D) :
    ∃ f : FineData j, f.D=D := by
  obtain ⟨F,hF⟩ := j.fine
  obtain ⟨G,hG⟩ := j.gjet
  obtain ⟨E,hE⟩ := j.fjet
  exact ⟨⟨D,F,G,E,hd,hF,hG,hE⟩,rfl⟩

namespace Frame
variable (r : Frame K)
def P := p r.t r.t r.t
def Z := r.x^r.P
def Zi := r.x⁻¹^r.P
def B := r.Z^5+r.Zi^5
def Bp := r.Z^10+2
def Bm := r.Zi^10
def w := diff r.ι 1 r.x r.x⁻¹
def u := diff r.ι r.t (r.x^r.t) (r.x⁻¹^r.t)
def v := diff r.ι (r.t*r.t) ((r.x^r.t)^r.t) ((r.x⁻¹^r.t)^r.t)
def c := diff r.ι r.P r.Z r.Zi

def vals (j : Jets (AA r.t) (CC r.t) δ) (lam gam : ℚ) : Values K :=
  ⟨r.w,r.u,r.v,r.c,r.B,r.ι lam,r.ι gam,r.ι lam⁻¹,r.ι (2:ℚ)⁻¹,r.ι (2*gam)⁻¹,
    j.k.eval₂ r.ι r.w,j.l.eval₂ r.ι r.w,j.f.eval₂ r.ι r.u,j.g.eval₂ r.ι r.u⟩

def polys (j : Jets (AA r.t) (CC r.t) δ) (lam : ℚ) : WithU (r.vals j lam 1) :=
  ⟨j.f.map r.ι,j.g.map r.ι,natDegree_map_le.trans (Nat.le_of_lt_succ j.df),
   natDegree_map_le.trans (Nat.le_of_lt_succ j.dg),eval_map _ _,eval_map _ _⟩

theorem grid0 : r.u=r.w*(AA r.t).eval₂ r.ι r.w := by
  have hh := grid_eval r.ι (by decide : 0 < 1) (mul_inv_cancel₀ r.nx) r.t
  rw [eval₂_mul,eval₂_X,one_mul] at hh
  exact hh.symm

theorem grid1 (ht : 0<r.t) : r.v=(X*BB r.t).eval₂ r.ι r.u := by
  have he : r.x^r.t*(r.x⁻¹^r.t)=1 := by rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
  exact (grid_eval r.ι ht he r.t).symm

theorem grid2 (ht : 0<r.t) : r.c=(X*DD r.t).eval₂ r.ι r.v := by
  have he : (r.x^r.t)^r.t*((r.x⁻¹^r.t)^r.t)=1 := by
    rw [← mul_pow,← mul_pow,mul_inv_cancel₀ r.nx,one_pow,one_pow]
  have h := (grid_eval r.ι (Nat.mul_pos ht ht) he r.t).symm
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← Nat.mul_assoc] at h
  exact h

theorem grid12 (ht : 0<r.t) : r.c=(X*CC r.t).eval₂ r.ι r.u := by
  rw [grid2 _ ht,grid1 _ ht,CC,combined_grid,eval₂_comp]

theorem Bsq : r.Bp + r.Bm = r.B^2 := by
  have h : r.Z*r.Zi=1 := by unfold Z Zi; rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
  unfold Bp Bm B
  calc
    _ = r.Z^10+2*(r.Z*r.Zi)^5+r.Zi^10 := by rw [h,one_pow,mul_one]
    _ = _ := by ring

theorem shape (j : Jets (AA r.t) (CC r.t) δ) (lam gam : ℚ) :
    r.Shape (r.vals j lam gam) where
  hw := (Span.base r).diff' (Span.invbase r) 1
  hu := (Span.mid r).diff' (Span.invmid r) _
  hv := (Span.coarse r).diff' (Span.invcoarse r) _
  hc := (Span.high r).diff' (Span.invhigh r) _
  hB := ((Span.high r).pow 5).add ((Span.invhigh r).pow 5)
  hl := Span.scalar _ _
  hg := Span.scalar _ _
  ha := Span.scalar _ _
  he := Span.scalar _ _
  hz := Span.scalar _ _
  hk := ((Span.base r).diff' (Span.invbase r) 1).eval _ (Nat.le_of_lt_succ j.dk)
  hL := ((Span.base r).diff' (Span.invbase r) 1).eval _ j.dl

theorem cancel_mid : r.x^r.t*(r.x⁻¹^r.t)=1 := by
  rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]

def plus (ht : 2 ≤ r.t) (o : OrientJets r.t) : Orientation r.u r.v := by
  have h : r.x⁻¹^r.t*(r.x^r.t)=1 := by rw [mul_comm,r.cancel_mid]
  let a := orient r.ι (by omega : 0 < r.t) ht o _ _ h
  have hu : diff r.ι r.t (r.x⁻¹^r.t) (r.x^r.t)=r.u := by unfold u diff; ring
  have hv : diff r.ι (r.t*r.t) ((r.x⁻¹^r.t)^r.t) ((r.x^r.t)^r.t)=r.v := by unfold v diff; ring
  exact ⟨a.theta,a.dθ,a.ob,a.d,by rw [← hu]; exact a.orient,by rw [← hu,← hv]; exact a.compensate⟩

def minus (ht : 2 ≤ r.t) (o : OrientJets r.t) : Orientation r.u r.v :=
  orient r.ι (by omega : 0 < r.t) ht o _ _ r.cancel_mid

def den (ht : 2 ≤ r.t) (o : OrientJets r.t) :=
  r.Bp*(r.plus ht o).d + r.Bm*(r.minus ht o).d

def rem {j : Jets (AA r.t) (CC r.t) δ} (ht : 2 ≤ r.t)
    (f : FineData j) (up : Upper r.t) (o : OrientJets r.t)
    {lam : ℚ} (hlam : lam ≠ 0)
    (M : Middle (r.polys j lam) (up.jc.map r.ι))
    {gam : ℚ} (hgam : gam ≠ 0) : Values.Rem (r.vals j lam gam) := by
  have h0 : 0 < r.t := by omega
  have hu : (X*AA r.t).eval₂ r.ι r.w=r.u := by rw [eval₂_mul,eval₂_X,← r.grid0]
  have hh : r.c=r.u*(CC r.t).eval₂ r.ι r.u := by
    nth_rw 1 [r.grid12 h0]
    rw [eval₂_mul,eval₂_X]
  let m := r.minus ht o
  let a := r.plus ht o
  refine {
    q := (AA r.t).eval₂ r.ι r.w
    b := (AA r.t).eval₂ r.ι r.w * (CC r.t).eval₂ r.ι r.u
    D := f.D.eval₂ r.ι r.w
    F := f.F.eval₂ r.ι r.w
    G := f.G.eval₂ r.ι r.w
    t₀ := -2*r.ι lam⁻¹*f.E.eval₂ r.ι r.u
    j := up.j.eval₂ r.ι r.v
    vq := up.vq.eval₂ r.ι r.v
    s := M.s.eval r.u
    h := M.h.eval r.u
    theta := r.Bp*a.theta+r.Bm*m.theta
    dθ := r.Bp*a.dθ+r.Bm*m.dθ
    ob := r.Bp*a.ob+r.Bm*m.ob
    d := r.den ht o
    unitLam := ?_
    unitHalf := ?_
    unitGam := ?_
    firstU := r.grid0
    firstC := ?_
    ljet := ?_
    fjet := ?_
    gjet := ?_
    tjet := ?_
    vjet := ?_
    mjet := ?_
    orient := ?_
    compensate := ?_
  }
  · change r.ι lam*r.ι lam⁻¹=1
    rw [← map_mul,mul_inv_cancel₀ hlam,map_one]
  · change 2*r.ι (2:ℚ)⁻¹=1
    rw [← map_ofNat r.ι 2,← map_mul,mul_inv_cancel₀ (by decide),map_one]
  · change 2*r.ι gam * r.ι (2*gam)⁻¹=1
    rw [← map_ofNat r.ι 2,← map_mul,← map_mul,mul_inv_cancel₀ (by positivity),map_one]
  · change r.c=r.w*_
    rw [← mul_assoc,← r.grid0,← hh]
  · simpa only [vals,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul] using congrArg (eval₂ r.ι r.w) f.hD
  · simpa only [vals,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_comp,hu] using
      congrArg (eval₂ r.ι r.w) f.hF
  · simpa only [vals,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_comp,hu] using
      congrArg (eval₂ r.ι r.w) f.hG
  · have he := congrArg (eval₂ r.ι r.u) f.hE
    rw [eval₂_sub,eval₂_mul,eval₂_pow,← r.grid12 h0,eval₂_mul,eval₂_pow,eval₂_X] at he
    change 2*r.ι lam⁻¹*(j.f.eval₂ r.ι r.u-r.c^6*j.g.eval₂ r.ι r.u)=r.u^238*_
    rw [← neg_sub,he]
    ring
  · have he := congrArg (eval₂ r.ι r.v) up.vjet
    rw [eval₂_sub,← r.grid2 h0,eval₂_mul,eval₂_pow,eval₂_X] at he
    exact he
  · have he := M.at_u
    rw [eval_map _ _ (p:=up.jc)] at he
    change (r.vals j lam 1).t * (r.vals j lam 1).Q -
      (r.c-up.jc.eval₂ r.ι r.u)*M.s.eval r.u = r.u^238*M.h.eval r.u at he
    rw [show up.jc.eval₂ r.ι r.u=up.j.eval₂ r.ι r.v by rw [r.grid1 h0]; exact eval₂_comp r.ι] at he
    exact he
  · change r.Bp*a.theta+r.Bm*m.theta=r.B^2+r.u^238*_
    rw [a.orient,m.orient,← r.Bsq]; ring
  · change (r.Bp*a.theta+r.Bm*m.theta)*r.v^238-r.u^238*(r.Bp*a.ob+r.Bm*m.ob)=
      r.u^476*(r.Bp*a.d+r.Bm*m.d)
    calc
      _ = r.Bp*(a.theta*r.v^238-r.u^238*a.ob)+r.Bm*(m.theta*r.v^238-r.u^238*m.ob) := by ring
      _ = _ := by rw [a.compensate,m.compensate]; ring

end Frame
end Sparse.Four
