import Sparse.FourAvoid
import Sparse.FourParam

/-! Rational specialization retaining all coefficients covered by either layer. -/
open Polynomial Finset Sparse.Local
noncomputable section
namespace Sparse.Four.Frame
open Values
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {K : Type*} [Field K] (r : Frame K)

theorem selected (hr : r.Faithful) (ht : 1000 ≤ r.t) :
    ∃ (δ : ℚ) (j : Jets (AA r.t) (CC r.t) δ) (f : FineData j) (up : Upper r.t)
      (o : OrientJets r.t) (lam : ℚ) (hlam : lam ≠ 0)
      (M : Middle (r.polys j lam) (up.jc.map r.ι)) (gam : ℚ) (hgam : gam ≠ 0)
      (F : ℚ[X]), Ends r.P 163 0 F ∧ F.natDegree ≤ 162*r.P+2*(17*r.t-18) ∧
      F.eval₂ r.ι r.x = r.x^(81*r.P+(17*r.t-18)) * block (r.rem (by omega) f up o hlam M hgam) := by
  obtain ⟨δ,j,f,⟨b⟩⟩ := r.ready hr ht
  obtain ⟨up⟩ := Upper.construct (show 238 ≤ r.t by omega)
  obtain ⟨o⟩ := orient_exists r.t
  obtain ⟨π⟩ := r.projection hr
  let s := b.edge.support ∪ b.main.support
  have hs : ∀ i ∈ s, π.get (b.edge.eval₂ r.ι r.x) i ≠ 0 ∨
      π.get (b.main.eval₂ r.ι r.x) i ≠ 0 := by
    intro i hi
    rw [π.ev,π.ev]
    simpa only [s,mem_union,mem_support_iff] using hi
  obtain ⟨h,hh,hp⟩ := π.first s _ _ (r.rest f) hs
  have hlam := inv_ne_zero hh
  obtain ⟨M⟩ := Middle.construct (r.polys j h⁻¹) (up.jc.map r.ι) (up.map_jc_jet j r.ι)
  have ht' : 2 ≤ r.t := by omega
  obtain ⟨gam,hgam,hfull⟩ := π.second s _
    (r.x^r.center*r.ι h*r.B^14*r.c*r.w^18*r.u^119*r.den ht' o)
    (-r.x^r.center*r.ι h*r.ι (2:ℚ)⁻¹*r.c*r.w^18*r.u^119*up.vq.eval₂ r.ι r.v*M.s.eval r.u) hp
  obtain ⟨V,dV,hcyc,eV⟩ := b.realize hr ht up o hlam M hgam
  have hfill : ∀ i, b.main.coeff i ≠ 0 ∨ b.edge.coeff i ≠ 0 → V.coeff i ≠ 0 := by
    intro i hi hz
    have hi' : i ∈ s := by simpa only [s,mem_union,mem_support_iff] using hi.symm
    apply hfull i hi'
    rw [← b.parameter hr ht' up o hlam M hgam,← eV,π.scale,π.ev,hz,mul_zero]
  refine ⟨δ,j,f,up,o,h⁻¹,hlam,M,gam,hgam,V,?_,dV,eV⟩
  obtain ⟨_,h2,h3⟩ := size ht
  exact ends_of_layers (by omega) (by omega) b.hA b.dT b.hT dV hfill
    (by norm_num : (2:ℚ)^15 ≠ 0) hcyc

end Sparse.Four.Frame
