import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.CharZero.Infinite
import Sparse.Support
import Mathlib.Algebra.Polynomial.Roots
open Polynomial Finset
namespace Sparse

noncomputable def rep (P q : ℕ) : ℚ[X] := ∑ i ∈ range q, (X^P)^i

variable {P q D : ℕ}

theorem rep_succ (P q : ℕ) : rep P (q+1) = X^(q*P) + rep P q := by
  unfold rep
  rw [geom_sum_succ', ← pow_mul, Nat.mul_comm q P]

theorem rep_uses (P q : ℕ) : Uses P {0} (rep P q) := by
  induction q with
  | zero => intro i h; simp [rep] at h
  | succ q ih => rw [rep_succ]; exact (uses_shift P q).add ih

theorem rep_degree (P q : ℕ) : (rep P (q+1)).natDegree ≤ q*P := by
  induction q with
  | zero => simp [rep]
  | succ q ih =>
    rw [rep_succ]
    apply natDegree_add_le _ _ |>.trans
    rw [natDegree_X_pow]
    exact max_le le_rfl (ih.trans (Nat.mul_le_mul_right _ (by omega)))

theorem rep_diff (P q : ℕ) : rep P q * (1-X^P) = 1-X^(q*P) := by
  unfold rep
  rw [geom_sum_mul_neg, ← pow_mul, Nat.mul_comm q P]

theorem rep_first (J : ℚ[X]) {i : ℕ} (hi : i<P) :
    (rep P (q+1) * J).coeff i = J.coeff i := by
  unfold rep
  rw [geom_sum_succ,add_mul,one_mul,mul_assoc,coeff_add,coeff_X_pow_mul',ite_eq_right (by omega),zero_add]

theorem rep_last (J : ℚ[X]) {i : ℕ} (hi : J.natDegree< i+P) :
    (rep P (q+1)*J).coeff (i+q*P) = J.coeff i := by
  rw [rep_succ,add_mul,coeff_add,coeff_X_pow_mul]
  cases q with
  | zero => simp [rep]
  | succ q =>
    have h := natDegree_mul_le (p := rep P (q+1)) (q := J)
    have h' := rep_degree P q
    rw [coeff_eq_zero_of_natDegree_lt (p := rep P (q+1)*J) (by rw [Nat.succ_mul]; omega),add_zero]

theorem rep_flat (R : ℚ[X]) (hr : R.natDegree < P) {i : ℕ} (hi : i < q*P) :
    (rep P q * R).coeff i = R.coeff (i%P) := by
  induction q with
  | zero => simp at hi
  | succ q ih =>
    by_cases hz : q = 0
    · subst q; rw [Nat.zero_add,one_mul] at hi; rw [Nat.mod_eq_of_lt hi]; simp [rep]
    rw [rep_succ,add_mul,coeff_add,coeff_X_pow_mul']
    split
    · rename_i h
      rw [coeff_eq_zero_of_natDegree_lt (p := rep P q * R) (by
        cases q with
        | zero => exact (hz rfl).elim
        | succ q =>
          have := natDegree_mul_le (p := rep P (q+1)) (q := R)
          have := rep_degree P q
          rw [Nat.succ_mul] at h
          omega),add_zero]
      have he : i%P = i-q*P := by
        have h1 := Nat.add_mul_mod_self_right (i-q*P) q P
        rw [Nat.sub_add_cancel h] at h1
        rw [Nat.succ_mul] at hi
        exact h1.trans (Nat.mod_eq_of_lt (by omega))
      rw [he]
    · rename_i h
      exact (zero_add _).trans (ih (by omega))

theorem rep_middle {J R U : ℚ[X]}
    (hJ : J = R+(1-X^P)*U) (hr : R.natDegree<P)
    (hd : ∀ i<P, R.coeff i ≠ 0) {i : ℕ} (hu : U.natDegree< i) (hi : i < q*P) :
    (rep P q*J).coeff i ≠ 0 := by
  rw [hJ,mul_add,← mul_assoc,rep_diff,sub_mul,one_mul,coeff_add,coeff_sub,
      coeff_X_pow_mul',ite_eq_right (by omega),coeff_eq_zero_of_natDegree_lt hu,sub_zero,
      add_zero, rep_flat R hr hi]
  exact hd _ (Nat.mod_lt i (by omega))

theorem union_coeff (f g : ℚ[X]) :
    ∃ t : ℚ, ∀ i, f.coeff i ≠ 0 ∨ g.coeff i ≠ 0 → (f+C t*g).coeff i ≠ 0 := by
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
    (g.support.image (fun i => -f.coeff i / g.coeff i))
  refine ⟨t,?_⟩
  intro i hi he
  rw [coeff_add,coeff_C_mul] at he
  by_cases hg : g.coeff i = 0
  · rw [hg,mul_zero,add_zero] at he
    exact hi.elim (fun h => h he) (fun h => h hg)
  exact ht (mem_image.mpr ⟨i,mem_support_iff.mpr hg,(div_eq_iff hg).mpr
    (by linarith)⟩)

theorem choose_shifts (f : ℚ[X]) (P D : ℕ) :
    ∃ Q : ℚ[X], Uses P {0} Q ∧ Q.natDegree ≤ D*P ∧
      ∀ i j, j ≤ D → f.coeff i ≠ 0 → (Q*f).coeff (i+j*P) ≠ 0 := by
  induction D with
  | zero =>
    refine ⟨1,by simpa using uses_C P (1:ℚ),by simp,?_⟩
    intro i j hj hi
    have : j = 0 := by omega
    simpa [this]
  | succ D ih =>
    obtain ⟨Q,hQ,hdeg,hfill⟩ := ih
    obtain ⟨t,ht⟩ := union_coeff (Q*f) (X^((D+1)*P)*f)
    refine ⟨Q+C t*X^((D+1)*P),hQ.add ((uses_C P t).mul (uses_shift P _)),?_,?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact hdeg.trans (Nat.mul_le_mul_right _ (by omega))
      · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
    · intro i j hj hi
      rw [add_mul,mul_assoc]
      apply ht
      rcases Nat.eq_or_lt_of_le hj with rfl|hlt
      · right; rwa [coeff_X_pow_mul]
      · left; exact hfill i j (by omega) hi

end Sparse
