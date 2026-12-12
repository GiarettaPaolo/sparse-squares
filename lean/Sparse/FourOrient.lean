import Mathlib.Algebra.Polynomial.BigOperators
import Sparse.FourSplit

/-! Exact division in each of the two orientations for the compensation term. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem quotient_degree {R : Type*} [CommRing R] [IsDomain R]
    {a b : R[X]} {n d : ℕ} (h : a = X^n*b) (ha : a.natDegree ≤ n+d) :
    b.natDegree ≤ d := by
  by_cases hb : b=0
  · simp [hb]
  rw [h,natDegree_mul (pow_ne_zero _ X_ne_zero) hb,natDegree_X_pow] at ha
  omega

structure OrientJets (J : ℕ) where
  T : ℚ[X]
  H : ℚ[X]
  D : ℚ[X]
  G : ℚ[X]
  degT : T.natDegree < 476
  degH : H.natDegree < 476
  degD : D.natDegree ≤ 238*J-357
  degG : G.natDegree ≤ 476*(J-1)
  tjet : 1-(1-X)^(238*J-357)*T=X^476*D
  hjet : (Local.S J).comp (1-X)^476*T-H=X^476*G

theorem geom_degree (J : ℕ) : (Local.S J).natDegree ≤ J-1 := by
  unfold Local.S
  apply (natDegree_sum_le _ _).trans
  apply Finset.sup_le
  intro i hi
  simp only [Function.comp_apply,natDegree_X_pow]
  exact Nat.le_sub_one_of_lt (mem_range.mp hi)

theorem one_min_deg : (1-X:ℚ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

theorem orient_exists (J : ℕ) : Nonempty (OrientJets J) := by
  obtain ⟨T,H,hT,hH,⟨D,hD⟩,⟨G,hG⟩⟩ := orient_jets J
  refine ⟨⟨T,H,D,G,hT,hH,?_,?_,hD,hG⟩⟩
  · apply quotient_degree hD
    apply (natDegree_sub_le _ _).trans
    apply max_le (by simp)
    apply natDegree_mul_le.trans
    have := Nat.mul_le_mul_left (238*J-357) one_min_deg
    rw [natDegree_pow]; omega
  · apply quotient_degree hG
    apply (natDegree_sub_le _ _).trans
    apply max_le _ (by omega)
    apply natDegree_mul_le.trans
    have he : ((Local.S J).comp (1-X)).natDegree ≤ J-1 :=
      natDegree_comp_le.trans ((Nat.mul_le_mul (geom_degree J) one_min_deg).trans_eq (mul_one _))
    rw [natDegree_pow]; omega

variable {R : Type*} [CommRing R] (ι : ℚ →+* R)

theorem diff_factor (s : ℕ) {x y : R} (hxy : x*y=1) :
    diff ι s x y = -ι (((s:ℚ)^2)⁻¹)*y*(1-x)^2 := by
  have he : 2-x-y = -y*(1-x)^2 := by
    calc
      _ = -y*(1-x)^2+(1-x*y)*(2-x) := by ring
      _ = _ := by rw [hxy]; ring
  unfold diff
  rw [he]; ring

theorem trace_geom (J : ℕ) (x : R) :
    (Local.S J).eval₂ ι x * (1-x) = 1-x^J := by
  have h := congrArg (eval₂ ι x) (Local.geom J)
  simpa only [eval₂_mul,eval₂_sub,eval₂_one,eval₂_X,eval₂_pow] using h

/-- Single orientation, before combining the positive and negative parts of B². -/
structure Orientation (u v : R) where
  theta : R
  dθ : R
  ob : R
  d : R
  orient : theta=1+u^238*dθ
  compensate : theta*v^238-u^238*ob=u^476*d

theorem orientation_eq (J : ℕ) (hJ : 2≤J) (x y a b r E T H D G t : R)
    (hxy : x*y=1) (ha : a*r=1)
    (ht : 1-x^(238*J-357)*T=t^476*D)
    (hh : E^476*T-H=t^476*G) :
    let u := -a*y*t^2
    let v := -b*y^J*t^2*E^2
    let theta := x^(238*J-357)*T
    let dθ := -r^238*x^238*D
    let ob := (b*r)^238*y^119*H
    let d := (b*r^2)^238*x^119*G
    theta=1+u^238*dθ ∧ theta*v^238-u^238*ob=u^476*d := by
  intro u v theta dθ ob d
  have hxy' : x^(238*J-357)*(y^J)^238=y^357 := by
    rw [← pow_mul,Nat.mul_comm J 238]
    calc
      _ = (x*y)^(238*J-357)*y^357 := by
        rw [mul_pow,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [hxy,one_pow,one_mul]
  have hu : u^238=a^238*y^238*t^476 := by unfold u; rw [mul_pow,mul_pow,Even.neg_pow (by decide : Even 238),← pow_mul]
  have hv : v^238=b^238*(y^J)^238*t^476*E^476 := by
    unfold v
    rw [mul_pow,mul_pow,mul_pow,Even.neg_pow (by decide : Even 238),← pow_mul t,← pow_mul E]
  constructor
  · have hs : u^238*dθ= -t^476*D := by
      calc
        _ = -(a*r)^238*(x*y)^238*t^476*D := by rw [hu]; unfold dθ; ring
        _ = _ := by rw [hxy,ha,one_pow]; ring
    change x^(238*J-357)*T=_
    rw [hs,neg_mul,← ht]
    ring
  · have h1 : theta*v^238=b^238*y^357*t^476*(E^476*T) := by
      rw [hv,← hxy']
      unfold theta
      ring
    have h2 : u^238*ob=b^238*y^357*t^476*H := by
      calc
        _ = (a*r)^238*b^238*y^357*t^476*H := by rw [hu]; unfold ob; ring
        _ = _ := by rw [ha,one_pow,one_mul]
    have h3 : u^476*d=b^238*y^357*t^952*G := by
      calc
        _ = (a*r)^476*(x*y)^119*b^238*y^357*t^952*G := by
          rw [show u^476=(u^238)^2 by rw [← pow_mul],hu]; unfold d; ring
        _ = _ := by rw [ha,hxy,one_pow,one_pow]; ring
    rw [h1,h2,h3,← mul_sub,hh]
    ring

def orient {m J : ℕ} (hm : 0 < m) (hJ : 2≤J) (j : OrientJets J)
    (x y : R) (hxy : x*y=1) :
    Orientation (diff ι m x y) (diff ι (m*J) (x^J) (y^J)) := by
  let a := ι (((m:ℚ)^2)⁻¹)
  let r := ι ((m:ℚ)^2)
  let b := ι ((((m*J:ℕ):ℚ)^2)⁻¹)
  have ha : a*r=1 := by
    unfold a r
    rw [← map_mul,inv_mul_cancel₀ (by positivity),map_one]
  let T := j.T.eval₂ ι (1-x)
  let H := j.H.eval₂ ι (1-x)
  let D := j.D.eval₂ ι (1-x)
  let G := j.G.eval₂ ι (1-x)
  let E := (Local.S J).eval₂ ι x
  have ht : 1-x^(238*J-357)*T=(1-x)^476*D := by
    simpa only [eval₂_sub,eval₂_mul,eval₂_one,eval₂_pow,eval₂_X,sub_sub_cancel,T,D] using
      congrArg (eval₂ ι (1-x)) j.tjet
  have hh : E^476*T-H=(1-x)^476*G := by
    simpa only [eval₂_sub,eval₂_mul,eval₂_one,eval₂_pow,eval₂_X,eval₂_comp,
      sub_sub_cancel,E,T,H,G] using congrArg (eval₂ ι (1-x)) j.hjet
  have he := orientation_eq J hJ x y a b r E T H D G (1-x) hxy ha ht hh
  have hv : diff ι (m*J) (x^J) (y^J) = -b*y^J*(1-x)^2*E^2 := by
    rw [diff_factor ι _ (by rw [← mul_pow,hxy,one_pow] : x^J*y^J=1),← trace_geom ι]
    unfold b E
    ring
  exact {
    theta := x^(238*J-357)*T
    dθ := -r^238*x^238*D
    ob := (b*r)^238*y^119*H
    d := (b*r^2)^238*x^119*G
    orient := by rw [diff_factor ι _ hxy]; exact he.1
    compensate := by rw [diff_factor ι _ hxy,hv]; exact he.2
  }

end Sparse.Four
