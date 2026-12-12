import Sparse.FourEnds
import Sparse.FourRanges
import Sparse.FourSharp

/-! Clear the input Laurent expression and identify its two layers. -/
open Polynomial Finset Sparse.Local
noncomputable section
namespace Sparse.Four.Frame
open Values
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {K : Type*} [Field K] (r : Frame K) {δ : ℚ}
    {j : Jets (AA r.t) (CC r.t) δ} {lam gam : ℚ}

theorem residual_poly (hr : r.Faithful) (ht : 1000 ≤ r.t)
    (f : FineData j) (up : Upper r.t) (o : OrientJets r.t) (hlam : lam ≠ 0)
    (M : Middle (r.polys j lam) (up.jc.map r.ι)) (hgam : gam ≠ 0) :
    let e := r.rem (by omega) f up o hlam M hgam
    let d := 80*r.P+(17*r.t-18)
    ∃ R : ℚ[X], R.natDegree ≤ 2*d ∧ r.x^d * residual e = R.eval₂ r.ι r.x := by
  intro e d
  have h0 : 2 ≤ r.t := by omega
  have hs : r.Span (120,237,0,79) e.s := r.s_span (up:=up) M
  have hv : r.Span (0,0,r.t-238,0) e.vq := r.vq_span up
  have l0 : r.Laurent e.t₀ := by
    have hu := r.low_diff r.t
    exact ((((Low.num r 2).neg.mul (Low.scalar r lam⁻¹)).mul
      (hu.eval (by omega) f.E le_rfl))).laurent
  have sd : -r.rad (120,237,0,79) = -79*r.P-237*r.t-120 := by
    unfold rad; dsimp; ring
  have vd : -r.rad (0,0,r.t-238,0) = -r.P+238*((r.t:ℤ)*r.t) := by
    unfold rad P p; dsimp
    push_cast [Nat.cast_sub (show 238 ≤ r.t by omega)]
    ring
  obtain ⟨sa,sb⟩ := hs.low
  obtain ⟨va,vb⟩ := hv.low
  rw [sd] at sa sb
  rw [vd] at va vb
  obtain ⟨da,db⟩ := r.den_low ht o
  have h1 := (r.caps j lam gam).bound (e:=e) ht hr rfl l0 da va sa
  have crev := r.revF.caps j lam gam
  rw [rev_vals] at crev
  have h2 := crev.bound (e:=e) ht hr.rev (r.rev_u.symm) l0.rev db vb sb
  have he : -(d:ℤ) = -80*r.P-17*r.t+18 := by unfold d; omega
  apply clear_bounds hr <;> rw [he]
  · exact h1
  · exact h2

theorem zB : 1+r.Z^10=r.Z^5*r.B := by
  have h : r.Z*r.Zi=1 := by unfold Z Zi; rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
  unfold B
  rw [mul_add,← mul_pow r.Z r.Zi,h,one_pow]; ring

theorem zc : r.Z*r.c = r.ι (-1/(r.P:ℚ)^2) * (1-r.Z)^2 := by
  have h : r.Z*r.Zi=1 := by unfold Z Zi; rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
  unfold c
  rw [diff_factor r.ι _ h,div_eq_mul_inv,map_mul,map_neg,map_one]
  calc
    _ = r.Z*r.Zi*(-r.ι (((r.P:ℚ)^2)⁻¹)*(1-r.Z)^2) := by ring
    _ = _ := by rw [h]; ring

def center := 81*r.P+(17*r.t-18)

structure Ready (j : Jets (AA r.t) (CC r.t) δ) (f : FineData j) where
  A : ℚ[X]
  T : ℚ[X]
  hA : Baseline r.P A
  dT : T.natDegree ≤ 2*(17*r.t-18)
  hT : ∀ i ≤ 2*(17*r.t-18), T.coeff i ≠ 0
  eA : A.eval₂ r.ι r.x =
    -2*r.x^(6*r.P)*(r.c/r.w)^6*j.k.eval₂ r.ι r.w
  eT : T.eval₂ r.ι r.x =
    r.x^(17*r.t-18)*r.w^6*f.D.eval₂ r.ι r.w

theorem ready (hr : r.Faithful) (ht : 1000 ≤ r.t) :
    ∃ (δ : ℚ) (j : Jets (AA r.t) (CC r.t) δ) (f : FineData j), Nonempty (r.Ready j f) := by
  have ht' : 0 < r.t := by omega
  obtain ⟨b⟩ := grid_jets ht' ht' ht' 0
  obtain ⟨δ,j,D,T,_,hD,dT,hT,eT⟩ :=
    choose_edge r.ι (mul_inv_cancel₀ r.nx) hr (m:=r.t) (by omega)
      (by omega : 17*r.t-18+1=17*(r.t-1)) b
  obtain ⟨f,hf⟩ := makeFine (j:=j) hD
  obtain ⟨A,hA,eA⟩ := j.baseline r.ι (mul_inv_cancel₀ r.nx) hr ht' ht' ht'
  rw [← hf] at eT
  exact ⟨δ,j,f,⟨⟨A,T,hA,dT,hT,eA,eT⟩⟩⟩

variable {r} {f : FineData j} (b : r.Ready j f)

def Ready.main (b : r.Ready j f) := baseLayer r.P (17*r.t-18) b.A
def Ready.edge (b : r.Ready j f) := edgeLayer r.P b.T

theorem xp (r : Frame K) (n : ℕ) : r.x^(n*r.P) = r.Z^n := by
  rw [Nat.mul_comm,pow_mul,Z]

theorem xcenter (r : Frame K) : r.x^r.center = r.Z^81*r.x^(17*r.t-18) := by
  rw [center,pow_add,xp]

theorem Ready.main_eval (b : r.Ready j f) :
    b.main.eval₂ r.ι r.x =
      r.x^r.center * (r.B^15*(1-2*(r.c/r.w)^6*j.k.eval₂ r.ι r.w)) := by
  unfold main baseLayer
  simp only [eval₂_mul,eval₂_add,eval₂_pow,eval₂_X,eval₂_one,b.eA,r.xp,r.xcenter,r.zB]
  ring

theorem Ready.edge_eval (b : r.Ready j f) :
    b.edge.eval₂ r.ι r.x =
      r.x^r.center * (r.B^16*r.c*r.w^6*f.D.eval₂ r.ι r.w) := by
  unfold edge edgeLayer
  simp only [eval₂_mul,eval₂_add,eval₂_pow,eval₂_X,eval₂_one,b.eT,r.xp,r.xcenter,
    r.zB,eval₂_sub,eval₂_C]
  rw [show r.x^r.P=r.Z by rfl]
  calc
    _ = r.B^16*r.Z^80*(r.ι (-1/(r.P:ℚ)^2)*(1-r.Z)^2)*
        (r.x^(17*r.t-18)*r.w^6*f.D.eval₂ r.ι r.w) := by ring
    _ = _ := by rw [← r.zc]; ring

theorem Ready.main_degree (b : r.Ready j f) :
    b.main.natDegree ≤ 162*r.P+2*(17*r.t-18) := by
  have hh := shift_degree 1 15 (10*r.P) (X^(6*r.P)+b.A)
  rw [map_one,one_mul] at hh
  have dh := natDegree_add_le (X^(6*r.P)) b.A
  rw [natDegree_X_pow] at dh
  have := b.hA.degree
  unfold main baseLayer
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]; omega

theorem Ready.edge_degree (b : r.Ready j f) :
    b.edge.natDegree ≤ 162*r.P+2*(17*r.t-18) := by
  have h1 := shift_degree (-1) 2 r.P b.T
  rw [map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at h1
  have h2 := shift_degree 1 16 (10*r.P) ((1-X^r.P)^2*b.T)
  rw [map_one,one_mul] at h2
  have := b.dT
  exact (natDegree_C_mul_le _ _).trans (by omega)

theorem Ready.realize (b : r.Ready j f) (hr : r.Faithful) (ht : 1000 ≤ r.t)
    (up : Upper r.t) (o : OrientJets r.t) (hlam : lam ≠ 0)
    (M : Middle (r.polys j lam) (up.jc.map r.ι)) (hgam : gam ≠ 0) :
    let e := r.rem (by omega) f up o hlam M hgam
    ∃ V : ℚ[X], V.natDegree ≤ 162*r.P+2*(17*r.t-18) ∧
      1-X^r.P ∣ V - C ((2:ℚ)^15)*X^(17*r.t-18)*Local.cyclic r.P ∧
      V.eval₂ r.ι r.x = r.x^r.center * block e := by
  intro e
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
  obtain ⟨R,dR,hR⟩ := r.residual_poly hr ht f up o hlam M hgam
  change r.x^(80*r.P+(17*r.t-18))*residual e = _ at hR
  let Y := C (-1/(r.P:ℚ)^2)*((1-X^r.P)^2*R)
  have he : Y.eval₂ r.ι r.x = r.x^r.center*(r.c*residual e) := by
    unfold Y
    rw [eval₂_mul,eval₂_C,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_one,eval₂_pow,eval₂_X,
       ← hR,← mul_assoc,show r.x^r.P=r.Z by rfl,← r.zc,pow_add,r.xp,r.xcenter]
    ring
  refine ⟨b.main+C lam*b.edge+Y,?_,?_,?_⟩
  · have hY := shift_degree (-1) 2 r.P R
    rw [map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at hY
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le b.main_degree
      ((natDegree_C_mul_le _ _).trans b.edge_degree))) ((natDegree_C_mul_le _ _).trans (by omega))
  · have hd : 1-X^r.P ∣ Y := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
    have hh : 1-X^r.P ∣ b.edge := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _) _
    obtain ⟨_,_,hsize⟩ := size ht
    have ha := baseLayer_cyclic b.hA (by omega) (17*r.t-18)
    rw [add_sub_right_comm, add_sub_right_comm]
    exact dvd_add (dvd_add ha (dvd_mul_of_dvd_right hh _)) hd
  · rw [eval₂_add,eval₂_add,eval₂_mul,eval₂_C,b.main_eval,b.edge_eval,he,block_layers,hb]
    change _ = r.x^r.center * (r.B^15*(1-2*(r.c/r.w)^6*j.k.eval₂ r.ι r.w) +
      r.ι lam*r.B^16*r.c*r.w^6*f.D.eval₂ r.ι r.w+r.c*residual e)
    ring

end Sparse.Four.Frame
