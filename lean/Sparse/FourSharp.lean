import Sparse.FourOrder
import Sparse.FourInstance

/-!
Sharp outer bounds for the input correction. A rectangular support bound
alone would leave a large unfilled gap at each end. We keep the weighted
orders until after multiplication and division.
-/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
open Values
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {K : Type*} [Field K]

/-- The non-baseline part after removing the two distinguished layers and c. -/
def residual {x : Values K} (e : Rem x) :=
  x.B^14*x.w^6*x.c^4*x.u^221*e.t₀ + x.B^8*x.w^18*x.c*x.u^119*e.t₀*x.y +
    x.gam*x.B^14*x.w^18*x.u^119*e.d - x.z*x.w^18*x.u^119*e.vq*e.s

theorem block_layers {x : Values K} (e : Rem x) :
    block e = x.B^15*(1-2*e.b^6*x.k) + x.lam*x.B^16*x.c*x.w^6*e.D +
      x.c * residual e := by
  unfold block input residual
  ring

namespace Frame
variable {r : Frame K} {x : Values K} {e : Rem x}

theorem size (ht : 1000 ≤ r.t) :
    (1000:ℤ) ≤ r.t ∧ 1000*(r.t:ℤ) ≤ (r.t:ℤ)*r.t ∧
      1000*((r.t:ℤ)*r.t) ≤ r.P := by
  have hh : (1000:ℤ) ≤ r.t := by exact_mod_cast ht
  have h2 := mul_le_mul_of_nonneg_right hh (show 0 ≤ (r.t:ℤ) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hh (show 0 ≤ (r.t:ℤ)*r.t by positivity)
  unfold P p
  push_cast
  exact ⟨hh,h2,by simpa only [mul_assoc] using h3⟩

structure Caps (r : Frame K) (x : Values K) : Prop where
  hw : r.Low (-1) x.w
  hu : r.Low (-r.t) x.u
  hc : r.Low (-r.P) x.c
  hb : r.Low (-5*r.P) x.B
  hl : r.Low 0 x.lam
  hg : r.Low 0 x.gam
  ha : r.Low 0 x.a
  he : r.Low 0 x.η
  hz : r.Low 0 x.z
  hk : r.Low (-5) x.k
  hL : r.Low (-7) x.l
  hf : r.Low (-237*r.t) x.f
  hG : r.Low (-11*r.t) x.g

theorem Caps.small (a : r.Caps x) (ht : 1000 ≤ r.t) :
    r.Low (-6*r.P-11*r.t) x.t ∧ r.Low (-33*r.P-85*r.t-12) x.y := by
  obtain ⟨h1,h2,h3⟩ := size ht
  have tt : r.Low (-6*r.P-11*r.t) x.t := by
    apply (((Low.num r 2).mul a.ha).mul (a.hf.sub ((a.hc.pow 6).mul a.hG))).weaken
    omega
  have ll : r.Low (-11*r.P-12) x.l6 := by
    have d := (a.hw.pow 6).sub (((Low.num r 2).mul (a.hc.pow 6)).mul a.hk)
    apply ((a.hb.mul d).sub ((((a.hl.mul (a.hb.pow 2)).mul a.hc).mul
      (a.hw.pow 5)).mul a.hL)).weaken
    omega
  have rr : r.Low (-11*r.P-17*r.t-12) x.r := by
    apply ((((Low.num r 2).mul ll).mul (a.hu.pow 17)).add
      (((a.hc.pow 5).mul (a.hw.pow 12)).mul tt)).weaken
    omega
  have ii : r.Low (-11*r.P-17*r.t-12) x.i := by
    apply ((ll.mul (a.hu.pow 17)).add (((a.hc.pow 5).mul (a.hw.pow 12)).mul tt)).weaken
    omega
  have al : r.Low (-11*r.P-34*r.t) (alpha x.u x.B x.c x.lam) := by
    apply (((a.hl.mul (a.hb.pow 2)).mul a.hc).mul (a.hu.pow 34)).weaken
    omega
  refine ⟨tt,?_⟩
  have ad := ((al.pow 2).sub ((al.mul (a.hw.pow 12)).mul ii)).add
    ((a.hw.pow 24).mul (ii.pow 2))
  apply (((a.he.neg.mul (a.ha.pow 3)).mul rr).mul ad).weaken
  omega

theorem Caps.bound (a : r.Caps x) (ht : 1000 ≤ r.t) (hr : r.Faithful)
    (hu : x.u=r.u) (lt₀ : r.Laurent e.t₀)
    (hd : r.Low (-10*r.P+119*r.t) e.d)
    (hvq : r.Low (-r.P+238*((r.t:ℤ)*r.t)) e.vq)
    (hs : r.Low (-79*r.P-237*r.t-120) e.s) :
    r.Low (-80*r.P-17*r.t+18) (residual e) := by
  obtain ⟨h1,h2,h3⟩ := size ht
  obtain ⟨tt,yy⟩ := a.small ht
  rw [e.tjet,hu] at tt
  have et : r.Low (-6*r.P+227*r.t) e.t₀ :=
    (Low.drop_diff hr lt₀ (by omega : 0 < r.t) tt).weaken (by omega)
  have A := ((((a.hb.pow 14).mul (a.hw.pow 6)).mul (a.hc.pow 4)).mul (a.hu.pow 221)).mul et
  have B := (((((a.hb.pow 8).mul (a.hw.pow 18)).mul a.hc).mul (a.hu.pow 119)).mul et).mul yy
  have C' := (((a.hg.mul (a.hb.pow 14)).mul (a.hw.pow 18)).mul (a.hu.pow 119)).mul hd
  have D := (((a.hz.mul (a.hw.pow 18)).mul (a.hu.pow 119)).mul hvq).mul hs
  apply (((A.add B).add C').sub D).weaken
  omega

variable (r : Frame K) {δ : ℚ}

theorem low_diff (n : ℕ) :
    r.Low (-n) (diff r.ι n (r.x^n) (r.x⁻¹^n)) := by
  apply ((Low.scalar r _).mul (((Low.num r 2).sub (Low.npow r n)).sub (Low.ipow r n))).weaken
  omega

theorem rev_u : r.revF.u=r.u := by
  simp only [u,revF,diff,inv_inv]
  ring

theorem rev_vals (j : Jets (AA r.t) (CC r.t) δ) (lam gam : ℚ) :
    r.revF.vals j lam gam = r.vals j lam gam := by
  have hw : r.revF.w=r.w := by simp only [w,revF,diff,inv_inv]; ring
  have hv : r.revF.v=r.v := by simp only [v,revF,diff,inv_inv]; ring
  have hc : r.revF.c=r.c := by simp only [c,revF,Z,Zi,P,diff,inv_inv]; ring
  have hB : r.revF.B=r.B := by simp only [B,revF,Z,Zi,P,inv_inv]; ring
  unfold vals
  simp only [hw,hv,hc,hB,rev_u]
  rfl

theorem caps (j : Jets (AA r.t) (CC r.t) δ) (lam gam : ℚ) :
    r.Caps (r.vals j lam gam) := by
  have hw : r.Low (-1) r.w := by simpa [w] using r.low_diff 1
  have hu : r.Low (-r.t) r.u := r.low_diff _
  refine ⟨hw,hu,r.low_diff _,?_,Low.scalar _ _,Low.scalar _ _,Low.scalar _ _,
    Low.scalar _ _, Low.scalar _ _,?_,?_,?_,?_⟩
  · apply (((Low.npow r r.P).pow 5).add ((Low.ipow r r.P).pow 5)).weaken
    omega
  · exact (hw.eval (by decide) j.k (Nat.le_of_lt_succ j.dk)).weaken (by decide)
  · exact (hw.eval (by decide) j.l j.dl).weaken (by decide)
  · exact (hu.eval (by omega) j.f (Nat.le_of_lt_succ j.df)).weaken (by omega)
  · exact (hu.eval (by omega) j.g (Nat.le_of_lt_succ j.dg)).weaken (by omega)

private def side (o : OrientJets r.t) (a : K) :=
    (r.ι ((((r.t*r.t:ℕ):ℚ)^2)⁻¹)*r.ι ((r.t:ℚ)^2)^2)^238*a^119*
      o.G.eval₂ r.ι (1-a)

private theorem side_lo (o : OrientJets r.t) :
    r.Low (119*r.t) (r.side o (r.x^r.t)) := by
  have h := ((Low.one r).sub (Low.npow r r.t)).weaken (by omega : (0:ℤ) ≤ min 0 r.t)
  have he := h.eval le_rfl _ o.degG
  apply ((((Low.scalar r _).mul ((Low.scalar r _).pow 2)).pow 238).mul
    ((Low.npow r r.t).pow 119) |>.mul he).weaken
  omega

private theorem side_hi (o : OrientJets r.t) :
    r.Low (-119*r.t-476*((r.t:ℤ)*r.t)) (r.side o (r.x⁻¹^r.t)) := by
  have h := ((Low.one r).sub (Low.ipow r r.t)).weaken (by omega : -(r.t:ℤ) ≤ min (0:ℤ) (-(r.t:ℤ)))
  have he := h.eval (by omega) o.G (show o.G.natDegree ≤ 476*r.t by
    have := o.degG; omega)
  apply ((((Low.scalar r _).mul ((Low.scalar r _).pow 2)).pow 238).mul
    ((Low.ipow r r.t).pow 119) |>.mul he).weaken
  push_cast
  ring_nf
  omega

theorem den_low (ht : 1000 ≤ r.t) (o : OrientJets r.t) :
    r.Low (-10*r.P+119*r.t) (r.den (by omega) o) ∧
    r.revF.Low (-10*r.P+119*r.t) (r.den (by omega) o) := by
  obtain ⟨h1,h2,h3⟩ := size ht
  change r.Low _ ((r.Z^10+2)*r.side o (r.x⁻¹^r.t) + r.Zi^10*r.side o (r.x^r.t)) ∧
    r.revF.Low _ ((r.Z^10+2)*r.side o (r.x⁻¹^r.t) + r.Zi^10*r.side o (r.x^r.t))
  constructor
  · apply (((((Low.npow r r.P).pow 10).add (Low.num r 2)).mul (r.side_hi o)).add
      (((Low.ipow r r.P).pow 10).mul (r.side_lo o))).weaken
    omega
  · have hs : r.revF.Low (-119*r.t-476*((r.t:ℤ)*r.t)) (r.side o (r.x^r.t)) := by
      have hh := r.revF.side_hi o
      simp only [side,revF,inv_inv] at hh
      exact hh
    have hz : r.revF.Low (-r.P) r.Z := by
      simpa only [revF,inv_inv,Z] using Low.ipow r.revF r.P
    apply ((((hz.pow 10).add (Low.num r.revF 2)).mul (r.revF.side_lo o)).add
      (((Low.npow r.revF r.P).pow 10).mul hs)).weaken
    change min (min _ _ + 119*(r.t:ℤ)) _ ≥ _
    omega

end Frame
end Sparse.Four
