import Sparse.FourGrid

/-!
Identities behind the three cancellations. The ambient ring can be a
rational-function field. Quotients are specified by cross multiplication.
The polynomial remainders have no implicit inverse in the displayed formulae.
-/
open Polynomial
noncomputable section
namespace Sparse.Four
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
section
variable {R : Type*} [CommRing R]

/-- Collect the square before and after the two upper corrections. -/
theorem square_split (L H T A O Ob N B : R) :
    (L+H+T+(A-Ob)+O+N)^2 =
      B^2 + ((L+H)^2-B^2+2*H*T) +
      (2*L*T+T^2+2*(L+T+H)*(A-Ob+O)+(A-Ob+O)^2+2*O*N) +
      (2*N*(L+T+H+(A-Ob))+N^2) := by ring

/-- The order-36 polynomial numerator at the first scale.
Here D is the order-7 remainder for l, F and G the order-12
remainders for f and g. -/
def fineOut (w c B lam k D F G : R) :=
  2*lam*B^3*(w^6-2*c^6*k)*D+lam^2*B^4*c*w^12*D^2+
  4*B^2*c^5*(c^6*G-F)

theorem fine_numerator (w c B lam q k l f g D F G : R)
    (hl : q^17-l = w^7*D) (hf : w^6*k-f = w^12*F) (hg : k^2-g = w^12*G) :
    (B*(w^18-2*c^6*k*w^12)+lam*B^2*c*((w*q)^17-w^17*l))^2 -
      B^2*w^36 + 4*B^2*c^6*w^24*(f-c^6*g) =
      w^36*c*fineOut w c B lam k D F G := by
  rw [show (w*q)^17-w^17*l=w^17*(q^17-l) by ring,hl,
      show f=w^6*k-w^12*F by rw [← hf]; ring,
      show g=k^2-w^12*G by rw [← hg]; ring]
  unfold fineOut
  ring

theorem Jets.fine_numerator {u c : ℚ[X]} {δ : ℚ} (j : Jets u c δ) (B z lam : ℚ[X]) :
    X^36*z ∣
      (B*(X^18-2*z^6*j.k*X^12)+lam*B^2*z*((X*u)^17-X^17*j.l))^2 -
      B^2*X^36 + 4*B^2*z^6*X^24*(j.f.comp (X*u)-z^6*j.g.comp (X*u)) := by
  obtain ⟨D,hd⟩ := j.ljet
  obtain ⟨F,hf⟩ := j.fine
  obtain ⟨G,hg⟩ := j.gjet
  exact ⟨fineOut X z B lam j.k D F G,
    Four.fine_numerator X z B lam u j.k j.l _ _ D F G hd hf hg⟩

/-- The three terms of the inverse really leave a cubic remainder. -/
theorem error_identity (L H T A I R₀ : R) (hi : H*I=L+T)
    (ha : 2*H*A = -R₀*(1-I+I^2)) :
    R₀+2*(L+T+H)*A+A^2 = -R₀*I^3+A^2 := by
  rw [← hi,show 2*(H*I+H)*A=(2*H*A)*(1+I) by ring,ha]
  ring

/-- Treat the divided difference by factoring out t, the numerator
of T that is zero modulo (c-C(u),u^238). -/
def quot6 (c d : R) := c^5+c^4*d+c^3*d^2+c^2*d^3+c*d^4+d^5

theorem factor6 (c d : R) : c^6-d^6=(c-d)*quot6 c d := by
  unfold quot6; ring

theorem factor_t (u c d f g a e : R) (hf : d^6*g-f=u^238*e) :
    2*a*(f-c^6*g) = (c-d)*(-2*a*g*quot6 c d) + u^238*(-2*a*e) := by
  rw [show f=d^6*g-u^238*e by rw [← hf]; ring]
  unfold quot6
  ring

/-- Three explicit numerators, with t, r, i standing for the factors
in the cleared T, R₀ and I respectively. -/
def alpha (u B c lam : R) := lam*B^2*c*u^34
def adj (w a η r i b : R) :=
  -η*a^3*r*(b^2-b*w^12*i+w^24*i^2)
def mq (u B c a t r i y : R) :=
  -B^6*a^3*u^102*r*i^3+c^2*t*y^2

/-- The displayed M in the construction equals t times a polynomial. -/
theorem m_factor (w u B c a t r i y R₀ I A : R)
    (hr : u^34*R₀ = c^5*t*r)
    (hi : B^2*c*u^34*I = a*w^12*i)
    (ha : B^6*u^119*A = w^18*c^2*t*y) :
    B^12*u^238*(-R₀*I^3+A^2) = w^36*c^2*t*mq u B c a t r i y := by
  calc
    _ = -B^6*u^102*(u^34*R₀)*(B^2*u^34*I)^3 + (B^6*u^119*A)^2 := by ring
    _ = -B^6*u^102*c^2*t*r*(B^2*c*u^34*I)^3 + (B^6*u^119*A)^2 := by rw [hr]; ring
    _ = _ := by rw [hi,ha]; unfold mq; ring


def tnum (w c B lam k l : R) := B*(w^6-2*c^6*k)-lam*B^2*c*w^5*l
def rnum (w u c t l6 : R) := 2*l6*u^17 + c^5*w^12*t
def inum (w u c t l6 : R) := l6*u^17 + c^5*w^12*t

theorem clear_r (L T w u c t l6 : R)
    (hL : w^6*L=l6) (hT : u^17*T=w^6*c^5*t) :
    u^34*(2*L*T+T^2)=c^5*t*rnum w u c t l6 := by
  rw [show u^34*(2*L*T+T^2)=2*L*u^17*(u^17*T)+(u^17*T)^2 by ring,hT,← hL]
  unfold rnum
  ring

theorem clear_i (L H T I w u c B lam t l6 : R)
    (hL : w^6*L=l6) (hT : u^17*T=w^6*c^5*t)
    (hH : w^18*H=lam*B^2*c*u^17) (hI : H*I=L+T) :
    alpha u B c lam * I = w^12 * inum w u c t l6 := by
  calc
    _ = (lam*B^2*c*u^17)*I*u^17 := by unfold alpha; ring
    _ = w^18*(H*I)*u^17 := by rw [← hH]; ring
    _ = w^12*(w^6*L)*u^17+w^18*(u^17*T) := by rw [hI]; ring
    _ = _ := by rw [hL,hT]; unfold inum; ring

theorem clear_a [IsDomain R] (H A I R₀ w u c B lam a η t r i : R)
    (hc : c ≠ 0) (hla : lam*a=1) (hη : 2*η=1)
    (hH : w^18*H=lam*B^2*c*u^17)
    (hR : u^34*R₀=c^5*t*r) (hI : alpha u B c lam * I = w^12 * i)
    (hA : 2*H*A = -R₀*(1-I+I^2)) :
    B^6*u^119*A = w^18*c^2*t*adj w a η r i (alpha u B c lam) := by
  have hn : (2:R)*lam^3*c^3 ≠ 0 := by
    have h2 := left_ne_zero_of_mul (show 2*η ≠ 0 by rw [hη]; exact one_ne_zero)
    have hlam := left_ne_zero_of_mul (show lam*a ≠ 0 by rw [hla]; exact one_ne_zero)
    exact mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hlam)) (pow_ne_zero _ hc)
  let b := alpha u B c lam
  have hInv : (1-I+I^2)*b^2 = b^2-b*w^12*i+w^24*i^2 := by
    change b*I = w^12 * i at hI
    rw [show (1-I+I^2)*b^2=b^2-b*(b*I)+(b*I)^2 by ring,hI]
    ring
  apply mul_left_cancel₀ hn
  calc
    _ = 2*(lam*B^2*c*u^17)*A*u^34*b^2 := by unfold b alpha; ring
    _ = w^18*(2*H*A)*u^34*b^2 := by rw [← hH]; ring
    _ = -w^18*(u^34*R₀)*((1-I+I^2)*b^2) := by rw [hA]; ring
    _ = -(2*η)*(lam*a)^3*w^18*c^5*t*r*(b^2-b*w^12*i+w^24*i^2) := by
        rw [hR,hInv,hη,hla]; ring
    _ = _ := by unfold adj b; ring

theorem clear_m [IsDomain R] (L H T I A w u c B lam a η t l6 : R)
    (hc : c ≠ 0) (hla : lam*a=1) (hη : 2*η=1)
    (hL : w^6*L=l6) (hT : u^17*T=w^6*c^5*t)
    (hH : w^18*H=lam*B^2*c*u^17) (hI : H*I=L+T)
    (hA : 2*H*A = -(2*L*T+T^2)*(1-I+I^2)) :
    let r := rnum w u c t l6
    let i := inum w u c t l6
    let y := adj w a η r i (alpha u B c lam)
    B^12*u^238*(2*L*T+T^2+2*(L+T+H)*A+A^2) =
      w^36*c^2*t*mq u B c a t r i y := by
  intro r i y
  have hR := clear_r L T w u c t l6 hL hT
  have hIN := clear_i L H T I w u c B lam t l6 hL hT hH hI
  have hAN := clear_a H A I _ w u c B lam a η t r i hc hla hη hH hR hIN hA
  rw [error_identity L H T A I _ hI hA]
  apply m_factor _ _ _ _ _ _ _ _ _ _ _ _ hR _ hAN
  unfold i
  rw [mul_assoc a,← hIN,alpha]
  calc
    _ = (lam*a)*(B^2*c*u^34*I) := by rw [hla,one_mul]
    _ = _ := by ring

/-- The factorisation gives a polynomial witness for the divided difference
congruence, using only t and not the full expanded M. -/
theorem split_m (u c d f g a e b : R) (hf : d^6*g-f=u^238*e) :
    2*a*(f-c^6*g)*b=(c-d)*(-2*a*g*quot6 c d*b)+u^238*(-2*a*e*b) := by
  rw [factor_t u c d f g a e hf]
  ring

/-- Cancel the order-238 pole. d represents C(u), j represents the truncation
of D(v), theta the one-sided orientation and s the truncated divided difference.
The ambient element u may itself be a multiple of (1-X)^2. -/
theorem middle_numerator {u c d j b theta t q s : R}
    (ht : u^238 ∣ t*q-(c-d)*s)
    (hj : u^238 ∣ d-j)
    (ho : u^238 ∣ theta-b) :
    u^238 ∣ b*t*q-theta*(c-j)*s := by
  rw [show b*t*q-theta*(c-j)*s =
      b*(t*q-(c-d)*s)-b*(d-j)*s-(theta-b)*(c-j)*s by ring]
  exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right ht _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ho _) _)

/-- The regular term O - Obar cannot reintroduce a pole in the square. -/
theorem middle_difference (L H T A O Ob N : R) :
    2*L*T+T^2+2*(L+T+H)*(A-Ob+O)+(A-Ob+O)^2+2*O*N =
    (2*L*T+T^2+2*(L+T+H)*A+A^2+2*O*N)+
    2*(L+T+H+A)*(O-Ob)+(O-Ob)^2 := by ring

end
end Sparse.Four
