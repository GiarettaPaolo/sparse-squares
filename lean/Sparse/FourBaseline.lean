import Sparse.FourPrefix
import Sparse.Base
import Mathlib.Algebra.Polynomial.Derivative

/-!
The fourth-root construction uses the shifted polynomial F = X^(6P)(L₀−1).
Its two order-twelve congruences determine the coefficient vector on each
residue class. We recover these vectors algebraically, with no roots of unity.
-/
open Polynomial Finset Sparse.Local
noncomputable section
namespace Sparse.Four

private def step (P : ℕ) (f : ℚ[X]) : ℚ[X] :=
  C (1/(P:ℚ)) * (X * derivative f) - C 6 * f

private theorem step_coeff (P n : ℕ) (f : ℚ[X]) :
    (step P f).coeff n = f.coeff n * ((n:ℚ) / P - 6) := by
  rw [step,coeff_sub,coeff_C_mul,coeff_C_mul]
  cases n with
  | zero => simp; ring
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

private theorem moment_coeff (P n k : ℕ) (f : ℚ[X]) :
    ((step P)^[k] f).coeff n = f.coeff n * ((n:ℚ) / P - 6)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',step_coeff,ih,pow_succ,mul_assoc]

private theorem moment_degree (P k : ℕ) (f : ℚ[X]) :
    ((step P)^[k] f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [moment_coeff,coeff_eq_zero_of_natDegree_lt hi,zero_mul]

private theorem moment_dvd (P k : ℕ) {f g : ℚ[X]} {n : ℕ} (h : g^n ∣ f) :
    g^(n-k) ∣ (step P)^[k] f := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply',step,Nat.sub_succ]
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      apply dvd_mul_of_dvd_right
      exact pow_sub_one_dvd_derivative_of_pow_dvd ih
    · apply dvd_mul_of_dvd_right
      exact (pow_dvd_pow g (Nat.sub_le (n-k) 1)).trans ih

private theorem at_one {P k : ℕ} (hp : 0 < P) (hk : k < 12)
    {f : ℚ[X]} (h : (1-X)^12 ∣ f + C 2 * X^(6*P)) :
    eval 1 ((step P)^[k] f) = -2 * 0^k := by
  have hn : (P:ℚ) ≠ 0 := by positivity
  have he : (step P)^[k] (f + C 2 * X^(6*P)) =
      (step P)^[k] f + C (2 * 0^k) * X^(6*P) := by
    ext i
    rw [moment_coeff,coeff_add,coeff_C_mul,coeff_add,moment_coeff,
      coeff_C_mul,coeff_X_pow]
    split
    · rename_i hi
      subst i
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_right₀ _ hn,sub_self]
      ring
    · ring
  have hd : 1-X ∣ (step P)^[k] (f + C 2 * X^(6*P)) :=
    (dvd_pow_self _ (by omega : 12-k ≠ 0)).trans (moment_dvd P k h)
  obtain ⟨G,hG⟩ := hd
  rw [he] at hG
  have := congrArg (eval 1) hG
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,eval_sub,
    eval_one,sub_self,zero_mul] at this
  linarith

private theorem residue_sum {P i : ℕ} (hp : 0 < P) (hi : i < P)
    {f : ℚ[X]} (hf : f.natDegree < 12*P) (hd : S P ∣ f) :
    ∑ j ∈ range 12, f.coeff (i+j*P) = eval 1 f / P := by
  obtain ⟨G,rfl⟩ := hd
  have hn : (P:ℚ) ≠ 0 := by positivity
  rw [eval_mul,eval_S,mul_comm (P:ℚ),mul_div_cancel_right₀ _ hn]
  obtain ⟨U,hU⟩ := sub_one (f := G-C (eval 1 G)) (by simp)
  have he : S P * G = C (eval 1 G) * S P + (1-X^P)*U := by
    rw [← geom,mul_assoc,← hU]
    ring
  have hu : U.natDegree < 11*P := by
    by_cases hz : U = 0
    · simp [hz,hp]
    have hs : (S P).natDegree < P := by
      unfold S
      apply lt_of_le_of_lt (natDegree_sum_le _ _) _
      exact Finset.sup_lt_iff hp |>.mpr fun j hj => by simp only [Function.comp_apply,natDegree_X_pow]; exact mem_range.mp hj
    have hu' : ((1-X^P)*U).natDegree < 12*P := by
      rw [show (1-X^P)*U=S P*G-C (eval 1 G)*S P by rw [he]; ring]
      have := natDegree_C_mul_le (eval 1 G) (S P)
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
    have hdeg : (1-X^P : ℚ[X]).natDegree = P := by
      rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_X_pow,natDegree_one]; exact hp),
        natDegree_X_pow]
    rw [natDegree_mul (by intro h; rw [h, natDegree_zero] at hdeg; omega) hz, hdeg] at hu'
    omega
  have hsum (n : ℕ) : ∑ j ∈ range (n+1), (S P*G).coeff (i+j*P) =
      eval 1 G + U.coeff (i+n*P) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add,sum_range_one, zero_mul, add_zero, he, coeff_add, coeff_C_mul,
        coeff_S hi, mul_one, sub_mul, one_mul,coeff_sub,coeff_X_pow_mul',ite_eq_right
          (not_le_of_gt hi),sub_zero]
    | succ n ih =>
      rw [sum_range_succ, ih, he, coeff_add, coeff_C_mul,sub_mul,one_mul,coeff_sub,
          Nat.succ_mul, ← Nat.add_assoc, coeff_X_pow_mul]
      have hs : (S P).coeff (i+n*P+P) = 0 := by
        simp [S, coeff_X_pow, Nat.not_lt_of_ge (show P ≤ i+n*P+P by omega)]
      rw [hs]
      ring
  rw [hsum 11, coeff_eq_zero_of_natDegree_lt (show U.natDegree < i+11*P by omega), add_zero]

/-- The order-twelve congruences in ordinary polynomial coordinates. -/
structure Baseline (P : ℕ) (f : ℚ[X]) : Prop where
  degree : f.natDegree < 12*P
  aroundOne : (1-X)^12 ∣ f + C 2 * X^(6*P)
  otherRoots : (S P)^12 ∣ f

variable {P : ℕ} {f : ℚ[X]}

theorem Baseline.moments (hf : Baseline P f) {i : ℕ} (hi : i < P)
    (k : ℕ) (hk : k < 12) :
    ∑ j ∈ range 12, f.coeff (i+j*P) * node ((i:ℚ)/P) j ^ k =
      (-2/(P:ℚ)) * 0^k := by
  have hp : 0 < P := by omega
  have hn : (P:ℚ) ≠ 0 := by positivity
  have hd : S P ∣ (step P)^[k] f :=
    (dvd_pow_self _ (by omega : 12-k ≠ 0)).trans (moment_dvd P k hf.otherRoots)
  have he := residue_sum hp hi ((moment_degree P k f).trans_lt hf.degree) hd
  rw [at_one hp hk hf.aroundOne] at he
  rw [show (-2/(P:ℚ)) * 0^k = -2 * 0^k / (P:ℚ) by ring, ← he]
  refine sum_congr rfl fun j _ => ?_
  rw [moment_coeff,node,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ hn]

theorem Baseline.coefficients (hf : Baseline P f) {i j : ℕ} (hi : i < P)
    (hj : j < 12) :
    f.coeff (i+j*P) = (-2/(P:ℚ)) * weight ((i:ℚ)/P) j :=
  recover_weights (a := fun j => f.coeff (i+j*P)) (hf.moments hi) hj

theorem Baseline.prefix (hf : Baseline P f) {i k : ℕ} (h : 0 < i)
    (hi : i < P) (hk : 0 < k) (hle : k ≤ 12) :
    ∑ j ∈ range k, f.coeff (i+j*P) ≠ 0 := by
  have hp : 0 < (P:ℚ) := by exact_mod_cast h.trans hi
  have lo : 0 < (i:ℚ)/P := by positivity
  have up : (i:ℚ)/P < 1 := (div_lt_one hp).mpr (by exact_mod_cast hi)
  have he : ∑ j ∈ range k, f.coeff (i+j*P) =
      (-2/(P:ℚ)) * ∑ j ∈ range k, weight ((i:ℚ)/P) j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => hf.coefficients hi ((mem_range.mp hj).trans_le hle)
  rw [he]
  exact mul_ne_zero (div_ne_zero (by decide) hp.ne') (prefix_ne lo up hk hle)

theorem Baseline.suffix (hf : Baseline P f) {i k : ℕ} (h : 0 < i)
    (hi : i < P) (hk : k < 12) :
    ∑ j ∈ range 12 with k ≤ j, f.coeff (i+j*P) ≠ 0 := by
  have hp : 0 < (P:ℚ) := by exact_mod_cast h.trans hi
  have lo : 0 < (i:ℚ)/P := by positivity
  have up : (i:ℚ)/P < 1 := (div_lt_one hp).mpr (by exact_mod_cast hi)
  have he : (∑ j ∈ range 12 with k ≤ j, f.coeff (i+j*P)) =
      (-2/(P:ℚ)) * ∑ j ∈ range 12 with k ≤ j, weight ((i:ℚ)/P) j := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => hf.coefficients hi (mem_range.mp (mem_filter.mp hj).1)
  rw [he]
  exact mul_ne_zero (div_ne_zero (by decide) hp.ne') (suffix_ne lo up hk)

theorem Baseline.first (hf : Baseline P f) {i : ℕ} (h : 0 < i) (hi : i < P) :
    f.coeff i ≠ 0 := by
  simpa using hf.prefix h hi (k:=1) (by decide) (by decide)

theorem Baseline.last (hf : Baseline P f) {i : ℕ} (h : 0 < i) (hi : i < P) :
    f.coeff (i+11*P) ≠ 0 := by
  have he : {j ∈ range 12 | 11 ≤ j} = {11} := by decide
  simpa [he] using hf.suffix h hi (k:=11) (by decide)

theorem Baseline.multiples (hf : Baseline P f) (hp : 0 < P)
    {j : ℕ} (hj : j < 12) :
    f.coeff (j*P) = if j = 6 then -2/(P:ℚ) else 0 := by
  have hw := hf.coefficients hp hj
  have hinj : Set.InjOn (node 0) (↑(range 12) : Set ℕ) := by
    intro i _ k _ he
    unfold node at he
    exact_mod_cast (show (i:ℚ) = k by linarith)
  have hs : 6 ∈ range 12 := by decide
  have hz : node 0 6 = 0 := by norm_num [node]
  simp only [zero_add,Nat.cast_zero,zero_div,weight] at hw
  rw [hw]
  split
  · rename_i h
    subst j
    have e := Lagrange.eval_basis_self hinj hs
    rw [hz] at e
    rw [e,mul_one]
  · rename_i h
    have e := Lagrange.eval_basis_of_ne (v:=node 0) h hs
    rw [hz] at e
    rw [e,mul_zero]

end Sparse.Four
