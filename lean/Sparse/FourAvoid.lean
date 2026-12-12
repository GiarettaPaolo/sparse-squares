import Sparse.FourRealize
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Specialize two parameters in succession, avoiding finitely many rational roots.
Only the final expression is known to be a polynomial in the indeterminate.
A linear retraction lets us read coefficients even on the intermediate expressions. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four.Frame
variable {K : Type*} [Field K] (r : Frame K)

structure Projection where
  get : K → ℕ → ℚ
  ev : ∀ F : ℚ[X], ∀ i, get (F.eval₂ r.ι r.x) i = F.coeff i
  add : ∀ u v i, get (u+v) i = get u i + get v i
  scale : ∀ t u i, get (r.ι t * u) i = t * get u i

theorem projection (hr : r.Faithful) : Nonempty r.Projection := by
  let : Algebra ℚ K := r.ι.toAlgebra
  let φ : ℚ[X] →ₗ[ℚ] K := (aeval r.x).toLinearMap
  have he (F : ℚ[X]) : φ F = F.eval₂ r.ι r.x := rfl
  have inj : Function.Injective φ := fun _ _ h => hr h
  obtain ⟨π,hπ⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨⟨fun u i => (π u).coeff i,?_,?_,?_⟩⟩
  · intro F i
    rw [← he]
    exact congrArg (fun p : ℚ[X] => p.coeff i) (LinearMap.congr_fun hπ F)
  · intro u v i
    rw [map_add,coeff_add]
  · intro t u i
    change (π (t • u)).coeff i = _
    rw [map_smul,coeff_smul,smul_eq_mul]

theorem avoid (s : Finset ℕ) (Q : ℕ → ℚ[X]) (hne : ∀ i ∈ s, Q i ≠ 0) :
    ∃ h : ℚ, h ≠ 0 ∧ ∀ i ∈ s, (Q i).eval h ≠ 0 := by
  obtain ⟨h,hh⟩ := Infinite.exists_notMem_finset (insert 0 (s.biUnion fun i => (Q i).roots.toFinset))
  refine ⟨h,fun he => hh (mem_insert.mpr (.inl he)),?_⟩
  intro i hi he
  exact hh (mem_insert.mpr (.inr (mem_biUnion.mpr
    ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (hne i hi)).mpr he)⟩)))

namespace Projection
variable {r} (π : r.Projection)

theorem sum (s : Finset ℕ) (u : ℕ → K) (i : ℕ) :
    π.get (∑ k ∈ s, u k) i = ∑ k ∈ s, π.get (u k) i := by
  induction s using Finset.induction_on with
  | empty => simpa using π.ev 0 i
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,π.add,ih]

def project (R : K[X]) (i : ℕ) : ℚ[X] :=
  ∑ k ∈ range (R.natDegree+1), C (π.get (R.coeff k) i)*X^k

theorem project_eval (R : K[X]) (i : ℕ) (h : ℚ) :
    (π.project R i).eval h = π.get (R.eval (r.ι h)) i := by
  rw [project,eval_finsetSum,eval_eq_sum_range (r.ι h),π.sum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul,eval_C,eval_pow,eval_X,← map_pow,mul_comm (R.coeff k),π.scale,mul_comm]

def quadratic (a b : ℚ) (R : ℚ[X]) := C a + X*C b + X^2*R

theorem quadratic_ne {a b : ℚ} (R : ℚ[X]) (h : a ≠ 0 ∨ b ≠ 0) : quadratic a b R ≠ 0 := by
  intro he
  have h0 := congrArg (fun F : ℚ[X] => F.coeff 0) he
  have h1 := congrArg (fun F : ℚ[X] => F.coeff (0+1)) he
  simp [quadratic,coeff_X_pow_mul',coeff_C] at h0 h1
  exact h.elim (fun h => h h0) (fun h => h h1)

theorem first (s : Finset ℕ) (E L : K) (R : K[X])
    (hs : ∀ i ∈ s, π.get E i ≠ 0 ∨ π.get L i ≠ 0) :
    ∃ h : ℚ, h ≠ 0 ∧ ∀ i ∈ s, π.get (E + r.ι h*L + (r.ι h)^2*R.eval (r.ι h)) i ≠ 0 := by
  let Q := fun i => quadratic (π.get E i) (π.get L i) (π.project R i)
  obtain ⟨h,hh,hq⟩ := avoid s Q (fun i hi => quadratic_ne _ (hs i hi))
  refine ⟨h,hh,fun i hi => ?_⟩
  rw [π.add,π.add,← map_pow,π.scale,π.scale,← π.project_eval]
  simpa only [Q,quadratic,eval_add,eval_mul,eval_C,eval_X,eval_pow] using hq i hi

theorem second (s : Finset ℕ) (P D N : K) (hp : ∀ i ∈ s, π.get P i ≠ 0) :
    ∃ g : ℚ, g ≠ 0 ∧ ∀ i ∈ s, π.get (P + r.ι g*D + r.ι g⁻¹*N) i ≠ 0 := by
  let Q := fun i => quadratic (π.get N i) (π.get P i) (C (π.get D i))
  obtain ⟨g,hg,hq⟩ := avoid s Q (fun i hi => quadratic_ne _ (.inr (hp i hi)))
  refine ⟨g,hg,fun i hi he => hq i hi ?_⟩
  rw [π.add,π.add,π.scale,π.scale] at he
  simp only [Q,quadratic,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  calc
    _ = g * (π.get P i + g * π.get D i + g⁻¹ * π.get N i) := by
      rw [mul_add g _ (g⁻¹ * _),← mul_assoc g g⁻¹,mul_inv_cancel₀ hg]; ring
    _ = 0 := by rw [he,mul_zero]

end Projection
end Sparse.Four.Frame
