import Sparse.FourWide
import Sparse.FourSelect

/-!
The fourth-root construction. All the intermediate choices are discharged
over the rational function field in one indeterminate, then the repeated
polynomial is cleared to an integer polynomial of the same degree.
-/
open Polynomial Finset
noncomputable section
namespace Sparse.Four

theorem realizedBlock (t : ℕ) (ht : 1000 ≤ t) : Nonempty (Block t) := by
  let r := indeterminate t
  have hr : r.Faithful := faithful_indeterminate t
  have hs : 1000 ≤ r.t := ht
  obtain ⟨δ,j,f,up,o,lam,hlam,M,gam,hgam,F,he,_,hf⟩ := r.selected hr hs
  exact r.toBlock hr hs (j:=j) (f:=f) (up:=up) (o:=o)
    (lam:=lam) (hlam:=hlam) (M:=M) (gam:=gam) (hgam:=hgam) (F:=F) he hf

/-- Three equal grid scales and an independently chosen repeat length. -/
theorem fourth_root_family (t : ℕ) (ht : 1000 ≤ t) :
    ∃ f : ℤ[X], (210*t)^4 ≤ f.natDegree ∧ f.natDegree ≤ (210*t+1)^4 ∧
      f.support = range (f.natDegree+1) ∧ (f*f).support.card ≤ 74000000*(210*t) := by
  obtain ⟨b⟩ := realizedBlock t ht
  exact tuned ht b

end Sparse.Four

/-- Dense integer polynomials of unbounded degree with square weight bounded
by 74,000,000 times the fourth root of their degree. -/
theorem Sparse.fourth_root :
    ∀ N : ℕ, ∃ f : ℤ[X], N < f.natDegree ∧
      f.support = range (f.natDegree+1) ∧
      (f*f).support.card ^ 4 ≤ 74000000^4 * f.natDegree := by
  intro N
  let t := N+1000
  obtain ⟨f,df,_,hf,wf⟩ := Sparse.Four.fourth_root_family t (by unfold t; omega)
  refine ⟨f,?_,hf,?_⟩
  · have : 210*t ≤ (210*t)^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
    unfold t at *
    omega
  · apply (Nat.pow_le_pow_left wf 4).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ df
