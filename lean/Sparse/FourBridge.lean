import Sparse.FourRanges

/-! Passing from the signed exponent support bounds to ordinary polynomials.
Clipping a box at zero is done only after combining the three parts and
checking that their negative tails cancel. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
open Values
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {K : Type*} [Field K]

namespace Frame

private theorem index_bound (r : Frame K) {a b d : ℕ} {i j k l : ℤ}
    (hi : -(a:ℤ) ≤ i) (hj : -(b:ℤ) ≤ j) (hk : -(d:ℤ) ≤ k) (hl : -162 ≤ l) :
    -(r.rad (a,b,d,162)) ≤ r.idx i j k l := by
  have h1 := mul_le_mul_of_nonneg_right hj (Int.natCast_nonneg r.t)
  have h2 := mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg (r.t*r.t))
  have h3 := mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg r.P)
  unfold rad idx
  dsimp only
  unfold P at *
  push_cast at *
  rw [neg_mul] at h1 h2 h3
  omega

theorem Span.shift {r : Frame K} {a b d n : ℕ} {g : K} (h : r.Span (a,b,d,162) g)
    (hn : r.rad (a,b,d,162) ≤ n) :
    ∃ G : ℚ[X], G.support ⊆ box r.t r.t r.t n a b d ∧ G.eval₂ r.ι r.x=r.x^n*g := by
  induction h with
  | plus _ _ ha hb =>
    obtain ⟨A,hA,eA⟩ := ha
    obtain ⟨B,hB,eB⟩ := hb
    refine ⟨A+B,?_,by rw [eval₂_add,eA,eB,mul_add]⟩
    intro i hi
    rw [mem_support_iff,coeff_add] at hi
    by_cases hz : A.coeff i=0
    · exact hB (mem_support_iff.mpr (by simpa [hz] using hi))
    · exact hA (mem_support_iff.mpr hz)
  | atom c i j k l hi hj hk hl =>
    let m := ((n:ℤ)+r.idx i j k l).toNat
    have hm : (m:ℤ)=n+r.idx i j k l := by
      have := index_bound r (a:=a) (b:=b) (d:=d) hi.1 hj.1 hk.1 hl.1
      unfold m
      omega
    refine ⟨C c*X^m,?_,?_⟩
    · intro u hu
      rw [mem_support_iff,coeff_C_mul,coeff_X_pow] at hu
      have e : u=m := by by_contra he; simp [he] at hu
      subst u
      apply in_box (z:=l) (u:=i) (v:=j) (w:=k) hl hi hj hk
      rw [hm,idx]
      ring
    · rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,← zpow_natCast,hm,zpow_add₀ r.nx,
          zpow_natCast]
      ring

end Frame

def dropLow (n : ℕ) (g : ℚ[X]) :=
  ∑ i ∈ range (g.natDegree+1), C (g.coeff (i+n)) * X^i

theorem dropLow_coeff (n : ℕ) (g : ℚ[X]) (k : ℕ) :
    (dropLow n g).coeff k = g.coeff (k+n) := by
  by_cases hk : k < g.natDegree+1
  · simp [dropLow,coeff_C_mul,coeff_X_pow,hk]
  · have he := coeff_eq_zero_of_natDegree_lt (p:=g) (n:=k+n) (by omega)
    simp [dropLow,coeff_C_mul,coeff_X_pow,hk,he]

theorem dropLow_box {m J K n center a b d : ℕ} {g : ℚ[X]}
    (h : g.support ⊆ box m J K (n+center) a b d) :
    (dropLow n g).support ⊆ box m J K center a b d := by
  intro i hi
  rw [mem_support_iff,dropLow_coeff] at hi
  obtain ⟨z,hz,he⟩ := mem_image.mp (h (mem_support_iff.mpr hi))
  apply mem_image.mpr
  refine ⟨z,hz,?_⟩
  rw [Nat.cast_add] at he
  omega

theorem clip {m J K n center : ℕ} {A F W U V : ℚ[X]}
    (hp : 0 < p m J K) (hr : Ranges m J K (n+center) W U V)
    (he : X^n*(F^2-A)=(1-X^(p m J K))^2*(W+U+V)) :
    ∃ W' U' V' : ℚ[X], Ranges m J K center W' U' V' ∧
        F^2 = A+(1-X^(p m J K))^2*(W'+U'+V') := by
  set P := p m J K
  have hc : IsCoprime (X:ℚ[X]) (1-X^P) := by
    refine ⟨X^(P-1),1,?_⟩
    rw [← pow_succ,Nat.sub_add_cancel hp,one_mul]; ring
  have hd : X^n ∣ W+U+V :=
    hc.pow_left.pow_right.dvd_of_dvd_mul_left (show X^n ∣ (1-X^P)^2*(W+U+V) from ⟨_,he.symm⟩)
  obtain ⟨Q,hQ⟩ := hd
  have eq : Q=dropLow n W+dropLow n U+dropLow n V := by
    ext i
    rw [coeff_add,coeff_add,dropLow_coeff,dropLow_coeff,dropLow_coeff,
        ← coeff_add,← coeff_add,hQ,coeff_X_pow_mul]
  refine ⟨_,_,_,⟨dropLow_box hr.fine,dropLow_box hr.mid,dropLow_box hr.coarse⟩,?_⟩
  apply sub_eq_iff_eq_add'.mp
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R:=ℚ)))
  rw [he,hQ,eq]
  ring

namespace Frame

variable (r : Frame K)

theorem power_diff (hr : r.Faithful) {n : ℕ} (hn : 0<n) :
    diff r.ι n (r.x^n) (r.x⁻¹^n) ≠ 0 := by
  have hx : 1 - r.x^n ≠ 0 := by
    intro h
    have he : (1-X^n:ℚ[X])=0 := hr (by simp [h])
    have hh := congrArg (fun q : ℚ[X] => q.coeff 0) he
    simp [coeff_X_pow,hn.ne] at hh
  have hi : r.x^n*(r.x⁻¹^n)=1 := by rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
  rw [diff_factor r.ι _ hi]
  have hq : r.ι (((n:ℚ)^2)⁻¹) ≠ 0 := (map_ne_zero r.ι).mpr (by positivity)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq) (pow_ne_zero _
      (inv_ne_zero r.nx))) (pow_ne_zero _ hx)

theorem sp_eq : r.x^(5*r.P)*r.B=1+r.x^(10*r.P) := by
  have h : r.Z*r.Zi=1 := by unfold Z Zi; rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
  rw [B,Nat.mul_comm 5,pow_mul,Nat.mul_comm 10,pow_mul]
  change r.Z^5*(r.Z^5+r.Zi^5)=1+r.Z^10
  rw [mul_add,← mul_pow r.Z r.Zi,h,one_pow,← pow_add,add_comm]

theorem nonzero_B (hr : r.Faithful) (hp : 0 < r.P) : r.B ≠ 0 := by
  intro h
  have hh := r.sp_eq
  rw [h,mul_zero] at hh
  have he : (1+X^(10*r.P):ℚ[X])=0 := hr (by simp [← hh])
  have := congrArg (fun q : ℚ[X] => q.coeff 0) he
  simp [coeff_X_pow,hp.ne'] at this

end Frame

def spine (P : ℕ) : ℚ[X] := (1+X^(10*P))^30

theorem spine_uses (P : ℕ) : Uses P {0} (spine P) :=
  ((show Uses P {0} (1:ℚ[X]) by simpa using uses_C P (1:ℚ)).add (uses_shift P 10)).pow _

theorem spine_degree (P : ℕ) : (spine P).natDegree ≤ 300*P := by
  have hh : (1+X^(10*P):ℚ[X]).natDegree ≤ 10*P :=
    (natDegree_add_le _ _).trans (by simp)
  rw [spine,natDegree_pow]; omega

namespace Frame
variable (r : Frame K)
def scale := -r.ι (((r.P:ℚ)^2)⁻¹)

theorem c_eq : r.x^r.P*r.c = r.scale*(1-r.x^r.P)^2 := by
  have h : r.Z*r.Zi=1 := by unfold Z Zi; rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
  rw [c,diff_factor r.ι _ h]
  change r.Z*(_*r.Zi*(1-r.Z)^2)=_
  rw [← mul_assoc,mul_left_comm r.Z,h,mul_one]
  rfl

theorem field_square {S A : K} (h : S^2=r.B^30+r.c*A) (a : ℕ) :
    (r.x^(81*r.P+a)*S)^2 =
      (X^(12*r.P+2*a)*spine r.P).eval₂ r.ι r.x+
      (1-r.x^r.P)^2*(r.x^(161*r.P+2*a)*(r.scale*A)) := by
  have h1 : (r.x^(81*r.P+a))^2 = r.x^(12*r.P+2*a)*(r.x^(5*r.P))^30 := by
    rw [← pow_mul,← pow_mul,← pow_add]; congr 1; omega
  have h2 : (r.x^(81*r.P+a))^2 = r.x^(161*r.P+2*a)*r.x^r.P := by
    rw [← pow_mul,← pow_add]; congr 1; omega
  rw [mul_pow,h,mul_add,h1,mul_assoc _ _ (r.B^30),
      ← mul_pow _ r.B,r.sp_eq,← h1,h2]
  rw [spine,eval₂_mul,eval₂_pow,eval₂_X,eval₂_pow,eval₂_add,eval₂_one,eval₂_pow,eval₂_X]
  rw [show r.x^(161*r.P+2*a)*r.x^r.P*(r.c*A)=
          r.x^(161*r.P+2*a)*(r.x^r.P*r.c)*A by ring,r.c_eq]
  ring

theorem project {W U V : K} {F : ℚ[X]} (hr : r.Faithful) (hp : 0<r.P)
    (hw : r.Span (237*r.t+12,0,0,162) W)
    (hu : r.Span (156,2000+952*r.t,0,162) U)
    (hv : r.Span (276,1200,2*r.t,162) V)
    (a : ℕ)
    (he : (F.eval₂ r.ι r.x)^2 =
      (X^(12*r.P+2*a)*spine r.P).eval₂ r.ι r.x+
      (1-r.x^r.P)^2*(r.x^(161*r.P+2*a)*(r.scale*(W+U+V)))) :
    ∃ W' U' V' : ℚ[X], Ranges r.t r.t r.t (161*r.P+2*a) W' U' V' ∧
        F^2 = X^(12*r.P+2*a)*spine r.P+(1-X^r.P)^2*(W'+U'+V') := by
  let center := 161*r.P+2*a
  let n := (r.rad (237*r.t+12,0,0,162)).toNat + (r.rad (156,2000+952*r.t,0,162)).toNat +
      (r.rad (276,1200,2*r.t,162)).toNat
  have h1 : r.rad (237*r.t+12,0,0,162) ≤ (↑(n+center):ℤ) := by unfold n; omega
  have h2 : r.rad (156,2000+952*r.t,0,162) ≤ (↑(n+center):ℤ) := by unfold n; omega
  have h3 : r.rad (276,1200,2*r.t,162) ≤ (↑(n+center):ℤ) := by unfold n; omega
  have hs : r.Span 0 r.scale := (Span.scalar _ _).neg
  obtain ⟨W',hw',ew⟩ := ((hs.mul hw).extend (zero_add _).le).shift h1
  obtain ⟨U',hu',eu⟩ := ((hs.mul hu).extend (zero_add _).le).shift h2
  obtain ⟨V',hv',ev⟩ := ((hs.mul hv).extend (zero_add _).le).shift h3
  apply clip hp (n:=n) (W:=W') (U:=U') (V:=V') ⟨hw',hu',hv'⟩
  apply hr
  simp only [coe_eval₂RingHom,eval₂_mul,eval₂_pow,eval₂_X,eval₂_sub,eval₂_add,eval₂_one,
    he,ew,eu,ev]
  rw [add_sub_cancel_left,pow_add r.x n center]
  unfold center P
  ring

theorem toBlock (hr : r.Faithful) (ht : 1000 ≤ r.t)
    {δ : ℚ} {j : Jets (AA r.t) (CC r.t) δ} {f : FineData j} {up : Upper r.t}
    {o : OrientJets r.t} {lam : ℚ} {hlam : lam ≠ 0}
    {M : Middle (r.polys j lam) (up.jc.map r.ι)} {gam : ℚ} {hgam : gam ≠ 0}
    {F : ℚ[X]} (he : Ends r.P 163 0 F)
    (hf : F.eval₂ r.ι r.x = r.x^(81*r.P+(17*r.t-18)) *
      block (r.rem (by omega) f up o hlam M hgam)) :
    Nonempty (Block r.t) := by
  have hh : 2 ≤ r.t := by omega
  let e := r.rem hh f up o hlam M hgam
  have h0 : 0<r.t := by omega
  have hw : r.w ≠ 0 := by simpa [w] using r.power_diff hr (by decide : 0<1)
  have hu : r.u ≠ 0 := r.power_diff hr h0
  have hv : r.v ≠ 0 := by
    unfold v
    rw [← pow_mul,← pow_mul]
    exact r.power_diff hr (Nat.mul_pos h0 h0)
  have hc : r.c ≠ 0 := r.power_diff hr he.positive
  have hs : block e ^2=r.B^30+r.c*(fine e+mid e+coarse e) :=
    square_formula e hw hu hv hc (r.nonzero_B hr he.positive)
  obtain ⟨a,b,c⟩ := r.err_boxes hh f up o hlam M hgam
  obtain ⟨W,U,V,hd,hq⟩ := r.project (F:=F) hr he.positive a b c (17*r.t-18)
    (by rw [hf]; exact r.field_square hs _)
  exact ⟨⟨F,spine r.P,W,U,V,_,_,he,spine_uses _,spine_degree _,hq,hd⟩⟩

end Frame
end Sparse.Four
