import Sparse.FourAlgebra

/-!
Regular expressions for the input block and all three parts of its square.
Every right-hand side here is polynomial. The big cancellation identities
are proved in a domain, with cross-multiplied inputs for the fractions.
-/
noncomputable section
namespace Sparse.Four
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
section
variable {R : Type*} [CommRing R] [IsDomain R]

def middleBase (w u B c lam l t y : R) :=
  B^6*(w^12*u^119*l+w^24*u^102*c^5*t+lam*B^2*c*u^136)+w^36*c^2*t*y

def middleOut (w u B c gam U d h dθ j s : R) :=
  B^14*c*w^36*(B^2*h-dθ*(c-j)*s)+2*gam*B^22*d*U+gam^2*B^28*c*w^36*u^238*d^2

def outerOut (w u B c gam z U ob vq s : R) :=
  -2*z*B^8*vq*s*(U-gam*c*B^6*w^36*ob)+z^2*c*w^36*u^238*vq^2*s^2

omit [IsDomain R] in
theorem middle_base (L H T A w u B c lam l t y : R)
    (hl : w^6*L=l) (hT : u^17*T=w^6*c^5*t) (hH : w^18*H=lam*B^2*c*u^17)
    (hA : B^6*u^119*A=w^18*c^2*t*y) :
    B^6*w^18*u^119*(L+T+H+A)=middleBase w u B c lam l t y := by
  calc
    _ = B^6*(w^12*u^119*(w^6*L)+w^18*u^102*(u^17*T)+(w^18*H)*u^119)+
            w^18*(B^6*u^119*A) := by ring
    _ = _ := by rw [hl,hT,hH,hA]; unfold middleBase; ring

theorem fine_part (L H T w u B c lam a q k l f g D F G : R)
    (hw : w ≠ 0) (hu : u ≠ 0) (hla : lam*a=1)
    (hL : w^6*L=tnum w c B lam k l) (hT : u^17*T=w^6*c^5*(2*a*(f-c^6*g)))
    (hH : w^18*H=lam*B^2*c*u^17) (huq : u=w*q)
    (hl : q^17-l = w^7*D) (hf : w^6*k-f = w^12*F) (hg : k^2-g = w^12*G) :
    (L+H)^2-B^2+2*H*T = c*fineOut w c B lam k D F G := by
  have hh : w^18*(L+H) =
      B*(w^18-2*c^6*k*w^12)+lam*B^2*c*((w*q)^17-w^17*l) := by
    rw [show w^18*(L+H)=w^12*(w^6*L)+w^18*H by ring,hL,hH,huq]
    unfold tnum
    ring
  have hm : w^36*(2*H*T) = 4*B^2*c^6*w^24*(f-c^6*g) := by
    apply mul_left_cancel₀ (pow_ne_zero 17 hu)
    calc
      _ = 2*w^18*(w^18*H)*(u^17*T) := by ring
      _ = u^17*(lam*a)*(4*B^2*c^6*w^24*(f-c^6*g)) := by rw [hH,hT]; ring
      _ = _ := by rw [hla,mul_one]
  apply mul_left_cancel₀ (pow_ne_zero 36 hw)
  rw [show w^36*((L+H)^2-B^2+2*H*T) = (w^18*(L+H))^2-B^2*w^36+w^36*(2*H*T)
      by ring,hh,hm,fine_numerator w c B lam q k l f g D F G hl hf hg,mul_assoc]

theorem remove_middle_pole (E O N w u v B c gam z theta j t Q s h dθ : R)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hγ : 2*gam*z=1)
    (he : B^12*u^238*E=w^36*c^2*t*Q)
    (ho : u^357*O=gam*c*w^18*theta*v^238)
    (hn : B^14*v^238*N= -z*c*w^18*u^119*(c-j)*s)
    (ht : theta=B^2+u^238*dθ) (hm : t*Q-(c-j)*s=u^238*h) :
    B^28*(E+2*O*N)=c*(B^14*c*w^36*(B^2*h-dθ*(c-j)*s)) := by
  have hon : B^14*u^238*(2*O*N)= -c^2*w^36*theta*(c-j)*s := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 119 hu) (pow_ne_zero 238 hv))
    calc
      _ = 2*(u^357*O)*(B^14*v^238*N) := by ring
      _ = u^119*v^238*(2*gam*z)*(-c^2*w^36*theta*(c-j)*s) := by rw [ho,hn]; ring
      _ = _ := by rw [hγ,mul_one]
  apply mul_left_cancel₀ (pow_ne_zero 238 hu)
  calc
    _ = B^16*(B^12*u^238*E)+B^14*(B^14*u^238*(2*O*N)) := by ring
    _ = _ := by rw [he,hon,ht,mul_assoc (w^36*c^2) t Q,show t*Q=u^238*h+(c-j)*s by rw [← hm]; ring]; ring

omit [IsDomain R] in
theorem middle_part (E R₁ O Ob N w u B c gam U d h dθ j s : R)
    (he : B^28*(E+2*O*N)=c*(B^14*c*w^36*(B^2*h-dθ*(c-j)*s)))
    (hb : B^6*w^18*u^119*R₁=U)
    (hd : O-Ob=gam*c*w^18*u^119*d) :
    B^28*((E+2*O*N)+2*R₁*(O-Ob)+(O-Ob)^2)=c*middleOut w u B c gam U d h dθ j s := by
  rw [mul_add,mul_add,he,hd,← hb]
  unfold middleOut
  ring

omit [IsDomain R] in
theorem outer_part (R₁ Ob N w u B c gam z U ob vq s : R)
    (hb : B^6*w^18*u^119*R₁=U)
    (ho : u^119*Ob=gam*c*w^18*ob)
    (hn : B^14*N= -z*c*w^18*u^119*vq*s) :
    B^28*(2*N*(R₁-Ob)+N^2)=c*outerOut w u B c gam z U ob vq s := by
  calc
    _ = 2*B^14*(B^14*N)*(R₁-Ob)+(B^14*N)^2 := by ring
    _ = -2*z*c*B^8*vq*s*(B^6*w^18*u^119*R₁ - B^6*w^18*(u^119*Ob))+
          z^2*c^2*w^36*u^238*vq^2*s^2 := by rw [hn]; ring
    _ = _ := by rw [hb,ho]; unfold outerOut; ring

def input (w u B c lam gam z k b D t₀ y d vq s : R) :=
  B^15*(1-2*b^6*k)+lam*B^16*c*w^6*D+
    B^14*w^6*c^5*u^221*t₀+B^8*w^18*c^2*u^119*t₀*y+
    gam*B^14*c*w^18*u^119*d-z*c*w^18*u^119*vq*s

theorem input_eq (L H T A O Ob N w u B c lam gam z k l b q D t t₀ y d vq s : R)
    (hw : w ≠ 0) (hu : u ≠ 0)
    (hL : w^6*L=tnum w c B lam k l) (hT : u^17*T=w^6*c^5*t)
    (hH : w^18*H=lam*B^2*c*u^17) (huq : u=w*q)
    (hl : q^17-l=w^7*D) (hc : c=w*b)
    (hA : B^6*u^119*A=w^18*c^2*t*y)
    (ht : t=u^238*t₀) (hd : O-Ob=gam*c*w^18*u^119*d)
    (hn : B^14*N= -z*c*w^18*u^119*vq*s) :
    B^14*(L+H+T+(A-Ob)+O+N)=input w u B c lam gam z k b D t₀ y d vq s := by
  have hLH : L+H=B*(1-2*b^6*k)+lam*B^2*c*w^6*D := by
    apply mul_left_cancel₀ (pow_ne_zero 18 hw)
    rw [show w^18*(L+H)=w^12*(w^6*L)+w^18*H by ring,hL,hH,huq]
    unfold tnum
    rw [mul_pow,show q^17=w^7*D+l by rw [← hl]; ring,hc]
    ring
  have hTT : T=w^6*c^5*u^221*t₀ := by
    apply mul_left_cancel₀ (pow_ne_zero 17 hu)
    rw [hT,ht]; ring
  have hAA : B^6*A=w^18*c^2*u^119*t₀*y := by
    apply mul_left_cancel₀ (pow_ne_zero 119 hu)
    rw [show u^119*(B^6*A)=B^6*u^119*A by ring,hA,ht]; ring
  calc
    _ = B^14*((L+H)+T)+B^8*(B^6*A)+B^14*(O-Ob)+B^14*N := by ring
    _ = _ := by rw [hLH,hTT,hAA,hd,hn]; unfold input; ring

end


/-- Local variables, the four low-degree polynomials, and inverse scalars. -/
structure Values (R : Type*) where
  w : R
  u : R
  v : R
  c : R
  B : R
  lam : R
  gam : R
  a : R
  η : R
  z : R
  k : R
  l : R
  f : R
  g : R

namespace Values
variable {R : Type*} [CommRing R] (x : Values R)

def t := 2*x.a*(x.f-x.c^6*x.g)
def l6 := tnum x.w x.c x.B x.lam x.k x.l
def r := rnum x.w x.u x.c x.t x.l6
def i := inum x.w x.u x.c x.t x.l6
def y := adj x.w x.a x.η x.r x.i (alpha x.u x.B x.c x.lam)
def Q := mq x.u x.B x.c x.a x.t x.r x.i x.y
def U := middleBase x.w x.u x.B x.c x.lam x.l6 x.t x.y

/-- All equations are identities at the substituted value of x. The
remainders here correspond to the Taylor divisions in the construction. -/
structure Rem where
  q : R
  b : R
  D : R
  F : R
  G : R
  t₀ : R
  j : R
  vq : R
  s : R
  h : R
  theta : R
  dθ : R
  ob : R
  d : R
  unitLam : x.lam*x.a=1
  unitHalf : 2*x.η=1
  unitGam : 2*x.gam*x.z=1
  firstU : x.u=x.w*q
  firstC : x.c=x.w*b
  ljet : q^17-x.l=x.w^7*D
  fjet : x.w^6*x.k-x.f=x.w^12*F
  gjet : x.k^2-x.g=x.w^12*G
  tjet : x.t=x.u^238*t₀
  vjet : x.c-j=x.v^238*vq
  mjet : x.t*x.Q-(x.c-j)*s=x.u^238*h
  orient : theta=x.B^2+x.u^238*dθ
  compensate : theta*x.v^238-x.u^238*ob=x.u^476*d

variable {x} (e : Rem x)

def block (e : Rem x) := input x.w x.u x.B x.c x.lam x.gam x.z x.k e.b e.D e.t₀ x.y e.d e.vq e.s
def fine (e : Rem x) := x.B^28*fineOut x.w x.c x.B x.lam x.k e.D e.F e.G
def mid (e : Rem x) := middleOut x.w x.u x.B x.c x.gam x.U e.d e.h e.dθ e.j e.s
def coarse (e : Rem x) := outerOut x.w x.u x.B x.c x.gam x.z x.U e.ob e.vq e.s

end Values

open Values

/-- Combined identity. The block and all three remainders in the conclusion
use only addition, subtraction, multiplication and powers of the input data.
The temporary fractions are private to the proof. -/
theorem square_formula {R : Type*} [Field R] {x : Values R} (e : Rem x)
    (hw : x.w ≠ 0) (hu : x.u ≠ 0) (hv : x.v ≠ 0) (hc : x.c ≠ 0) (hB : x.B ≠ 0) :
    block e ^ 2 = x.B^30 + x.c*(fine e + mid e + coarse e) := by
  let L := x.l6 / x.w^6
  let H := x.lam*x.B^2*x.c*x.u^17 / x.w^18
  let T := x.w^6*x.c^5*x.t / x.u^17
  let I := (L+T)/H
  let A := (-(2*L*T+T^2)*(1-I+I^2))/(2*H)
  let O := x.gam*x.c*x.w^18*e.theta*x.v^238/x.u^357
  let Ob := x.gam*x.c*x.w^18*e.ob/x.u^119
  let N := (-x.z*x.c*x.w^18*x.u^119*e.vq*e.s)/x.B^14
  have hlam := left_ne_zero_of_mul (show x.lam*x.a ≠ 0 by rw [e.unitLam]; exact one_ne_zero)
  have h2 := left_ne_zero_of_mul (show 2*x.η ≠ 0 by rw [e.unitHalf]; exact one_ne_zero)
  have hHn : H ≠ 0 := div_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hlam (pow_ne_zero _ hB)) hc) (pow_ne_zero _ hu)) (pow_ne_zero _ hw)
  have hL : x.w^6*L=x.l6 := mul_div_cancel₀ _ (pow_ne_zero _ hw)
  have hH : x.w^18*H=x.lam*x.B^2*x.c*x.u^17 := mul_div_cancel₀ _ (pow_ne_zero _ hw)
  have hT : x.u^17*T=x.w^6*x.c^5*x.t := mul_div_cancel₀ _ (pow_ne_zero _ hu)
  have hI : H*I=L+T := mul_div_cancel₀ _ hHn
  have hA : 2*H*A=-(2*L*T+T^2)*(1-I+I^2) := mul_div_cancel₀ _ (mul_ne_zero h2 hHn)
  have hO : x.u^357*O=x.gam*x.c*x.w^18*e.theta*x.v^238 := mul_div_cancel₀ _ (pow_ne_zero _ hu)
  have hOb : x.u^119*Ob=x.gam*x.c*x.w^18*e.ob := mul_div_cancel₀ _ (pow_ne_zero _ hu)
  have hN : x.B^14*N= -x.z*x.c*x.w^18*x.u^119*e.vq*e.s :=
    mul_div_cancel₀ _ (pow_ne_zero _ hB)
  have hAN : x.B^6*x.u^119*A=x.w^18*x.c^2*x.t*x.y :=
    clear_a H A I _ _ _ _ _ _ _ _ _ _ _ hc e.unitLam e.unitHalf hH
      (clear_r _ _ _ _ _ _ _ hL hT) (clear_i _ _ _ _ _ _ _ _ _ _ _ hL hT hH hI) hA
  have hΔ : O-Ob=x.gam*x.c*x.w^18*x.u^119*e.d := by
    apply mul_left_cancel₀ (pow_ne_zero 357 hu)
    calc
      _ = x.u^357*O-x.u^238*(x.u^119*Ob) := by ring
      _ = x.gam*x.c*x.w^18*(e.theta*x.v^238-x.u^238*e.ob) := by rw [hO,hOb]; ring
      _ = _ := by rw [e.compensate]; ring
  have hN' : x.B^14*x.v^238*N= -x.z*x.c*x.w^18*x.u^119*(x.c-e.j)*e.s := by
    rw [show x.B^14*x.v^238*N=x.v^238*(x.B^14*N) by ring,hN,e.vjet]
    ring
  have hBlock : x.B^14*(L+H+T+(A-Ob)+O+N)=block e :=
    input_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hu hL hT hH e.firstU
      e.ljet e.firstC hAN e.tjet hΔ hN
  have hFine := fine_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw hu e.unitLam hL hT hH
    e.firstU e.ljet e.fjet e.gjet
  have hM : x.B^12*x.u^238*(2*L*T+T^2+2*(L+T+H)*A+A^2)=x.w^36*x.c^2*x.t*x.Q :=
    clear_m _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc e.unitLam e.unitHalf hL hT hH hI hA
  have hU : x.B^6*x.w^18*x.u^119*(L+T+H+A)=x.U :=
    middle_base _ _ _ _ _ _ _ _ _ _ _ _ hL hT hH hAN
  have hMid := middle_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (remove_middle_pole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hv e.unitGam hM hO hN'
        e.orient e.mjet) hU hΔ
  have hOut := outer_part _ _ _ _ _ _ _ _ _ _ _ _ _ hU hOb hN
  rw [← hBlock,mul_pow,← pow_mul,square_split _ _ _ _ _ _ _ x.B,middle_difference,
    show L+T+H+(A-Ob)=L+T+H+A-Ob by ring]
  change x.B^28*_ = _
  rw [mul_add,mul_add,mul_add,hMid,hOut,hFine]
  unfold fine mid coarse
  ring

end Sparse.Four
