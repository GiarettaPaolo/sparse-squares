import Sparse.Repeat
open Polynomial Finset
namespace Sparse

/-- All three density inputs concern J before the long repetition. -/
structure Ends (P D a : ℕ) (J : ℚ[X]) : Prop where
  positive : 0 < P
  degree : J.natDegree ≤ D * P
  low : ∀ i < a, J.coeff i = 0
  first : ∀ i, a ≤ i → i < a+P → J.coeff i ≠ 0
  last : ∀ i ≤ J.natDegree, J.natDegree < i + P → J.coeff i ≠ 0
  cyclic : ∃ R U : ℚ[X], J = R+(1-X^P)*U ∧ R.natDegree < P ∧
    (∀ i < P, R.coeff i ≠ 0) ∧ U.natDegree ≤ D*P

theorem interval_shifts {a b P D n : ℕ} (width : a+P ≤ b+1)
    (lo : a ≤ n) (hi : n ≤ b+D*P) :
    ∃ i j, a ≤ i ∧ i ≤ b ∧ j ≤ D ∧ n=i+j*P := by
  induction D generalizing n with
  | zero => exact ⟨n,0,lo,by simpa using hi,le_rfl,by simp⟩
  | succ D ih =>
    by_cases h : n ≤ b
    · exact ⟨n,0,lo,h,by omega,by simp⟩
    rw [Nat.succ_mul] at hi
    obtain ⟨i,j,hi,hb,hj,he⟩ := ih (n := n-P) (by omega) (by omega)
    exact ⟨i,j+1,hi,hb,by omega,by rw [Nat.succ_mul]; omega⟩

theorem fill_dense {P D a q : ℕ} {J : ℚ[X]} (he : Ends P D a J)
    (hq : D + 2 ≤ q) :
    ∃ Q : ℚ[X], Uses P {0} Q ∧ Q.natDegree ≤ D*P ∧
      (∀ n < a, (Q*(rep P (q+1)*J)).coeff n = 0) ∧
      (∀ n, a ≤ n → n ≤ (Q*(rep P (q+1)*J)).natDegree → (Q*(rep P (q+1)*J)).coeff n ≠ 0) ∧
      a+q*P ≤ (Q*(rep P (q+1)*J)).natDegree := by
  obtain ⟨Q,hQ,hd,hfill⟩ := choose_shifts (rep P (q+1)*J) P D
  have hp := he.positive
  have hl := he.degree
  have heq : a+P ≤ J.natDegree+1 := by
    have := le_natDegree_of_ne_zero (he.first (a+P-1) (by omega) (by omega))
    omega
  have hqp : D*P+2*P ≤ q*P := by rw [← Nat.add_mul]; gcongr
  obtain ⟨R,U,hJ,hr,hrc,hu⟩ := he.cyclic
  have middle (n : ℕ) (hn : D*P+1 ≤ n) (hb : n ≤ q*P) :
      (rep P (q+1)*J).coeff n ≠ 0 :=
    rep_middle hJ hr hrc (by omega) (by rw [Nat.succ_mul]; omega)
  refine ⟨Q,hQ,hd,?_,?_,?_⟩
  · intro n hn
    by_contra hc
    obtain ⟨i,j,rfl,_,hh⟩ := mul_witness hc
    obtain ⟨u,v,rfl,_,hv⟩ := mul_witness hh
    exact hv (he.low _ (by omega))
  · intro n hlo hn
    have bound : n ≤ q*P+J.natDegree+D*P := by
      have := natDegree_mul_le (p := Q) (q := rep P (q+1)*J)
      have := natDegree_mul_le (p := rep P (q+1)) (q := J)
      have := rep_degree P q
      omega
    by_cases h : n ≤ D*P
    · obtain ⟨i,j,hlow,hi,hj,rfl⟩ := interval_shifts (a:=a) (b:=a+P-1) (D:=D) (P:=P)
        (n:=n) (by omega) (by omega) (by omega)
      apply hfill i j hj
      unfold rep
      rw [geom_sum_succ,add_mul,one_mul,mul_assoc,coeff_add,coeff_X_pow_mul']
      have hzero : (if P ≤ i then (rep P q*J).coeff (i-P) else 0) = 0 := by
        split
        · by_contra hn
          obtain ⟨u,v,hh,_,hv⟩ := mul_witness hn
          exact hv (he.low _ (by omega))
        · rfl
      rw [← rep,hzero,zero_add]
      exact he.first i hlow (by omega)
    by_cases h' : n ≤ q*P+D*P
    · obtain ⟨i,j,ha,hb,hj,rfl⟩ := interval_shifts (a:=D*P+1) (b:=q*P)
        (P:=P) (by omega) (by omega) h'
      exact hfill i j hj (middle i ha hb)
    · obtain ⟨i,j,ha,hb,hj,rfl⟩ := interval_shifts (a:=q*P+J.natDegree+1-P)
        (b:=q*P+J.natDegree) (P:=P) (by omega) (by omega) bound
      apply hfill i j hj
      have h₁ : i-q*P ≤ J.natDegree := by omega
      have h₂ : J.natDegree < i-q*P+P := by omega
      have eq := rep_last (q:=q) J h₂
      rw [Nat.sub_add_cancel (by omega : q*P ≤ i)] at eq
      rw [eq]
      exact he.last _ h₁ h₂
  · have hh := he.last J.natDegree le_rfl (by omega)
    have hrep := rep_last (q:=q) J (show J.natDegree < J.natDegree + P by omega)
    have h := le_natDegree_of_ne_zero (hfill (J.natDegree+q*P) 0 (by omega) (by rwa [hrep]))
    rw [zero_mul,add_zero] at h
    omega
end Sparse
