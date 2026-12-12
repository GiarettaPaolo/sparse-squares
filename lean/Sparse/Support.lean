import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds by residue classes for ordinary polynomial support. -/
open Polynomial Finset
namespace Sparse

variable {R : Type*} [CommRing R] {a b : R[X]} {P n m : ℕ} {S : Finset ℕ}

def Uses (P : ℕ) (S : Finset ℕ) (a : R[X]) : Prop :=
  ∀ i, a.coeff i ≠ 0 → i % P ∈ S

theorem mul_witness (h : (a*b).coeff n ≠ 0) :
    ∃ i j, i+j=n ∧ a.coeff i ≠ 0 ∧ b.coeff j ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨i,j⟩, hij, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,j,mem_antidiagonal.mp hij, left_ne_zero_of_mul hn, right_ne_zero_of_mul hn⟩

theorem Uses.add (ha : Uses P S a) (hb : Uses P S b) : Uses P S (a+b) := by
  intro i hi
  by_cases h : a.coeff i = 0
  · exact hb i (by simpa [h] using hi)
  · exact ha i h

theorem Uses.mul (ha : Uses P S a) (hb : Uses P {0} b) : Uses P S (a*b) := by
  intro i hi
  obtain ⟨u,v,rfl,hu,hv⟩ := mul_witness hi
  have h := Finset.mem_singleton.mp (hb v hv)
  simpa [Nat.add_mod,h] using ha u hu

theorem Uses.pow (ha : Uses P {0} a) (n : ℕ) : Uses P {0} (a^n) := by
  induction n with
  | zero =>
    intro i hi
    by_cases h : i = 0
    · simp [h]
    · simp [coeff_one,h] at hi
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Uses.mono {T : Finset ℕ} (h : S ⊆ T) (ha : Uses P S a) : Uses P T a :=
  fun i hi => h (ha i hi)

theorem uses_C (P : ℕ) (x : R) : Uses P {0} (C x) := by
  intro i hi
  by_cases h : i=0
  · simp [h]
  · simp [coeff_C,h] at hi

theorem uses_shift (P n : ℕ) : Uses P {0} ((X:R[X])^(n*P)) := by
  intro i hi
  by_cases h : i=n*P
  · simp [h]
  · simp [coeff_X_pow,h] at hi

theorem Uses.count (hP : 0 < P) (h : Uses P S a) (hd : a.natDegree ≤ m*P) :
    a.support.card ≤ (m+1)*S.card := by
  rw [← card_range (m+1), ← card_product]
  apply Finset.card_le_card_of_injOn (fun i => (i/P,i%P))
  · intro i hi
    have hc := mem_support_iff.mp hi
    have hl := (le_natDegree_of_ne_zero hc).trans hd
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hP).mpr
      (by rw [Nat.add_mul, one_mul]; omega)), h i hc⟩
  · intro i _ j _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact (Nat.div_add_mod i P).symm.trans (by rw [h₁,h₂,Nat.div_add_mod])

theorem wt_add (a b : R[X]) :
    (a+b).support.card ≤ a.support.card + b.support.card := by
  apply le_trans _ (card_union_le a.support b.support)
  apply card_le_card
  intro i hi
  simp only [mem_support_iff, coeff_add, mem_union] at *
  by_cases h : a.coeff i=0
  · exact Or.inr (by simpa [h] using hi)
  · exact Or.inl h

theorem wt_mul (a b : R[X]) :
    (a*b).support.card ≤ a.support.card * b.support.card := by
  rw [← card_product]
  refine le_trans ?_ (Finset.card_image_le (f := fun z : ℕ × ℕ => z.1+z.2))
  apply card_le_card
  intro i hi
  obtain ⟨u,v,huv,hu,hv⟩ := mul_witness (mem_support_iff.mp hi)
  exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_support_iff.mpr hu,
    mem_support_iff.mpr hv⟩,huv⟩

theorem wt_one_sub_sq (n : ℕ) : ((1-(X:R[X])^n)^2).support.card ≤ 3 := by
  have eq : (1-(X:R[X])^n)^2 = 1 - (X^n + X^n) + X^(n+n) := by rw [pow_add]; ring
  rw [eq]
  have sub : (1 - ((X:R[X])^n + X^n) + X^(n+n)).support ⊆ {0,n,n+n} := by
    intro i hi
    by_contra hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    simp [mem_support_iff,coeff_one,coeff_X_pow,hn.1,hn.2.1,hn.2.2] at hi
  apply le_trans (card_le_card sub)
  have := card_insert_le 0 ({n,n+n} : Finset ℕ)
  have := card_insert_le n ({n+n} : Finset ℕ)
  simp only [card_singleton] at *
  omega

end Sparse
