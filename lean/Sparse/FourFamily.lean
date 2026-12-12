import Sparse.FourBridge

/-! A faithful transcendental coordinate. -/
open Polynomial Finset
noncomputable section
namespace Sparse.Four

abbrev Coordinate := FractionRing ℚ[X]
def indeterminate (t : ℕ) : Frame Coordinate where
  ι := (algebraMap ℚ[X] Coordinate).comp C
  x := algebraMap ℚ[X] Coordinate X
  nx := (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] Coordinate)).mpr X_ne_zero
  t := t

theorem faithful_indeterminate (t : ℕ) : (indeterminate t).Faithful := by
  have he : eval₂RingHom (indeterminate t).ι (indeterminate t).x =
      algebraMap ℚ[X] Coordinate := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [coe_eval₂RingHom,eval₂_C]
      rfl
    · rw [coe_eval₂RingHom,eval₂_X]
      rfl
  unfold Frame.Faithful
  rw [he]
  exact IsFractionRing.injective _ _

end Sparse.Four
