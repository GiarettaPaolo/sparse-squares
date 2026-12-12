import Sparse.Dense
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing

/-!
The four-scale support count. The inputs are *polynomial* identities and
support inclusions for one block. The boxes are centred in the exponent
lattice before the Laurent-to-polynomial shift. The shift need not be
minimal. The three boxes can overlap arbitrarily.
-/
open Polynomial Finset
noncomputable section
namespace Sparse.Four

def p (m J K : ℕ) := m*J*K

/-- An image of a four-dimensional integer box. Projecting via toNat is harmless
because a polynomial has no negative exponent to check. -/
def box (m J K center a b d : ℕ) : Finset ℕ :=
  ((range 325) ×ˢ ((range (2*a+1)) ×ˢ ((range (2*b+1)) ×ˢ range (2*d+1)))).image
    (fun z => ((center : ℤ) + (z.1 - (162:ℤ))*p m J K +
        (z.2.1 - (a:ℤ)) + (z.2.2.1 - (b:ℤ))*m + (z.2.2.2 - (d:ℤ))*(m*J:ℕ)).toNat)

theorem in_box {m J K center a b d i : ℕ} {z u v w : ℤ}
    (hz : -162 ≤ z ∧ z ≤ 162) (hu : -(a:ℤ) ≤ u ∧ u ≤ a)
    (hv : -(b:ℤ) ≤ v ∧ v ≤ b) (hw : -(d:ℤ) ≤ w ∧ w ≤ d)
    (he : (i:ℤ) = (center:ℤ) + z*p m J K + u + v*m + w*(m*J:ℕ)) :
    i ∈ box m J K center a b d := by
  apply mem_image.mpr
  refine ⟨((z+162).toNat,(u+a).toNat,(v+b).toNat,(w+d).toNat),?_,?_⟩
  · simp only [mem_product, mem_range]; omega
  · rw [Nat.cast_mul] at he
    dsimp
    rw [show (((z+162).toNat:ℤ)-162) = z by omega,
        show (((u+a).toNat:ℤ)-a) = u by omega,
        show (((v+b).toNat:ℤ)-b) = v by omega,
        show (((w+d).toNat:ℤ)-d) = w by omega, ← he, Int.toNat_natCast]

structure Ranges (m J K center : ℕ) (W U V : ℚ[X]) : Prop where
  fine : W.support ⊆ box m J K center (237*m+12) 0 0
  mid : U.support ⊆ box m J K center 156 (2000+952*J) 0
  coarse : V.support ⊆ box m J K center 276 1200 (2*K)

/-- Clear all rational denominators without changing the square support. -/
theorem clear_preserving (g : ℚ[X]) (h : ∀ i ≤ g.natDegree, g.coeff i ≠ 0) :
    ∃ f : ℤ[X], f.natDegree = g.natDegree ∧
      (∀ i ≤ f.natDegree, f.coeff i ≠ 0) ∧ (f^2).support = (g^2).support := by
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨b,hb,hb'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  have hn : (b:ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  change f.map (algebraMap ℤ ℚ) = b • g at hb'
  have inj := IsFractionRing.injective ℤ ℚ
  have hm : f.map (algebraMap ℤ ℚ) = C (b:ℚ)*g := by
    rw [hb']; ext; rw [coeff_C_mul,coeff_smul,zsmul_eq_mul]
  have deg : f.natDegree = g.natDegree := by
    rw [← natDegree_map_eq_of_injective inj,hm,natDegree_mul (by simpa using hn) (by
      intro he; have := h 0 (Nat.zero_le _); simp [he] at this),natDegree_C,zero_add]
  refine ⟨f,deg,?_,?_⟩
  · intro i hi he
    have := congrArg (fun g : ℚ[X] => g.coeff i) hm
    simp [coeff_map,he,hn,h i (deg ▸ hi)] at this
  · rw [← support_map_of_injective _ inj, Polynomial.map_pow,hm,mul_pow,← C_pow]
    ext i
    rw [mem_support_iff,mem_support_iff,coeff_C_mul]
    simp [hn]



/-- Concrete, pre-repetition obligations for equal scales. These do not involve
q, the degree of the final witness, or the number of terms in its square. -/
structure Block (t : ℕ) where
  F : ℚ[X]
  A : ℚ[X]
  W : ℚ[X]
  U : ℚ[X]
  V : ℚ[X]
  center : ℕ
  shift : ℕ
  ends : Ends (p t t t) 163 0 F
  spine : Uses (p t t t) {0} A
  spineDegree : A.natDegree ≤ 300 * p t t t
  square : F^2 = X^shift*A + (1-X^(p t t t))^2*(W+U+V)
  bounds : Ranges t t t center W U V

end Sparse.Four
