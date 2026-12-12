import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Nonvanishing of the partial sums in the twelve-node interpolation used
in the density argument of the fourth-root construction. -/

open Polynomial Finset
noncomputable section
namespace Sparse.Four

/-- Nodes divided by the period, in increasing order. -/
def node (x : ℚ) (j : ℕ) : ℚ := x + j - 6

/-- The coefficient of the value at node j when interpolating at 0. -/
def weight (x : ℚ) (j : ℕ) : ℚ :=
  eval 0 (Lagrange.basis (range 12) (node x) j)

private def coef (j : ℕ) : ℚ :=
  Lagrange.nodalWeight (range 12) (fun k : ℕ => (k : ℚ)) j

private def term (x : ℚ) (j : ℕ) : ℚ :=
  coef j / (6 - j - x)

private theorem node_ne {x : ℚ} (h : 0 < x) (h' : x < 1) (j : ℕ) : 0 ≠ node x j := by
  unfold node
  rcases le_or_gt j 5 with hj | hj
  · have : (j : ℚ) ≤ 5 := by exact_mod_cast hj
    linarith
  · have : (6 : ℚ) ≤ j := by exact_mod_cast show 6 ≤ j by omega
    linarith

private theorem factor {x : ℚ} (h : 0 < x) (h' : x < 1) {j : ℕ} (hj : j < 12) :
    weight x j = eval 0 (Lagrange.nodal (range 12) (node x)) * term x j := by
  have hw : Lagrange.nodalWeight (range 12) (node x) j = coef j := by
    unfold coef Lagrange.nodalWeight
    refine prod_congr rfl fun i _ => ?_
    unfold node
    ring
  unfold weight term
  rw [Lagrange.eval_basis_not_at_node (mem_range.mpr hj) (node_ne h h' j), hw,
    show 0 - node x j = 6 - j - x by unfold node; ring, div_eq_mul_inv]

private theorem term_eq {x : ℚ} (h : 0 < x) (h' : x < 1) (j : ℕ) :
    term x j * (6 - j - x) = coef j := by
  have hn := node_ne h h' j
  unfold node at hn
  exact div_mul_cancel₀ _ (fun he => hn (by linarith))

private theorem coef_spec (i : ℕ) (hi : i < 12) :
    coef i = (-1:ℚ)^(i+1) / (i.factorial * (11-i).factorial : ℚ) := by
  interval_cases i <;> decide +kernel

-- Every adjacent pair wholly on one side of zero has the sign of its
-- inner member. This works directly with the common nodal factor removed.
private theorem pair {x : ℚ} (h : 0 < x) (h' : x < 1) {j : ℕ}
    (hj : j ≤ 10) (hne : j ≠ 5) :
    0 < (-1:ℚ)^j * (term x j + term x (j+1)) := by
  have pos : 0 < (6 - (j:ℚ) - x) * (6 - (↑(j+1:ℕ) : ℚ) - x) := by
    push_cast
    rcases lt_or_gt_of_ne hne with hh | hh
    · have : (j:ℚ) ≤ 4 := by exact_mod_cast show j ≤ 4 by omega
      exact mul_pos (by linarith) (by linarith)
    · have : 6 ≤ (j:ℚ) := by exact_mod_cast show 6 ≤ j by omega
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  apply pos_of_mul_pos_left _ pos.le
  rw [mul_assoc, add_mul, ← mul_assoc, term_eq h h', mul_left_comm (term x (j+1)),
    term_eq h h']
  rw [coef_spec j (by omega), coef_spec (j+1) (by omega)]
  interval_cases j <;> first | contradiction | skip
  all_goals norm_num [Nat.factorial]; linarith

private theorem ends {x : ℚ} (h : 0 < x) (h' : x < 1) :
    term x 0 < 0 ∧ term x 11 < 0 := by
  unfold term
  rw [coef_spec 0 (by decide), coef_spec 11 (by decide)]
  constructor
  · apply div_neg_of_neg_of_pos
    · norm_num [Nat.factorial]
    · push_cast; linarith
  · apply div_neg_of_pos_of_neg
    · norm_num [Nat.factorial]
    · push_cast; linarith

set_option maxHeartbeats 1200000 in
private theorem partial_ne {x : ℚ} (h : 0 < x) (h' : x < 1) {k : ℕ}
    (hk : k ≤ 12) :
    (0 < k → ∑ i ∈ range k, term x i ≠ 0) ∧
    (k < 12 → (∑ i ∈ range 12, term x i) - (∑ i ∈ range k, term x i) ≠ 0) := by
  obtain ⟨hl,hr⟩ := ends h h'
  have a := pair h h' (j:=0) (by decide) (by decide)
  have b := pair h h' (j:=1) (by decide) (by decide)
  have c := pair h h' (j:=2) (by decide) (by decide)
  have d := pair h h' (j:=3) (by decide) (by decide)
  have e := pair h h' (j:=4) (by decide) (by decide)
  have f := pair h h' (j:=6) (by decide) (by decide)
  have g := pair h h' (j:=7) (by decide) (by decide)
  have i := pair h h' (j:=8) (by decide) (by decide)
  have j := pair h h' (j:=9) (by decide) (by decide)
  have l := pair h h' (j:=10) (by decide) (by decide)
  norm_num at a b c d e f g i j l
  interval_cases k <;> constructor <;> intro cond
  all_goals first | omega | skip
  all_goals

    simp only [sum_range_succ, sum_range_zero, zero_add]
    intro he
    linarith only [he, hl, hr, a, b, c, d, e, f, g, i, j, l]

theorem prefix_ne {x : ℚ} (h : 0 < x) (h' : x < 1) {k : ℕ}
    (hk : 0 < k) (hle : k ≤ 12) : ∑ j ∈ range k, weight x j ≠ 0 := by
  have he : ∑ j ∈ range k, weight x j =
      eval 0 (Lagrange.nodal (range 12) (node x)) * ∑ j ∈ range k, term x j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ hj => factor h h' (lt_of_lt_of_le (mem_range.mp hj) hle)
  rw [he]
  exact mul_ne_zero (Lagrange.eval_nodal_not_at_node (fun j _ => node_ne h h' j))
    ((partial_ne h h' hle).1 hk)

theorem suffix_ne {x : ℚ} (h : 0 < x) (h' : x < 1) {k : ℕ}
    (hk : k < 12) : ∑ j ∈ range 12 with k ≤ j, weight x j ≠ 0 := by
  have he : (∑ j ∈ range 12 with k ≤ j, weight x j) =
      eval 0 (Lagrange.nodal (range 12) (node x)) * ∑ j ∈ range 12 with k ≤ j, term x j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ hj => factor h h' (mem_range.mp (mem_filter.mp hj).1)
  rw [he, ← sum_range_sub_sum_range hk.le]
  exact mul_ne_zero (Lagrange.eval_nodal_not_at_node (fun j _ => node_ne h h' j))
    ((partial_ne h h' hk.le).2 hk)

/-- The moment equations imply the actual coefficient formula, independently
of how the coefficients were produced. -/
theorem recover_weights {x v : ℚ} {a : ℕ → ℚ}
    (mom : ∀ k < 12, ∑ i ∈ range 12, a i * (node x i)^k = v * 0^k)
    {j : ℕ} (hj : j < 12) : a j = v * weight x j := by
  have inj : Set.InjOn (node x) (↑(range 12) : Set ℕ) := by
    intro i _ k _ he
    unfold node at he
    exact_mod_cast (show (i:ℚ) = k by linarith)
  have he (f : ℚ[X]) (hf : f.natDegree < 12) :
      ∑ i ∈ range 12, a i * eval (node x i) f = v * eval 0 f := by
    simp_rw [eval_eq_sum_range' hf, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    calc
      _ = f.coeff k * ∑ i ∈ range 12, a i * (node x i)^k := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by rw [mom k (mem_range.mp hk)]; ring
  have hmem : j ∈ range 12 := mem_range.mpr hj
  unfold weight
  rw [← he _ (by rw [Lagrange.natDegree_basis inj hmem, card_range]; decide)]
  rw [sum_eq_single_of_mem j hmem, Lagrange.eval_basis_self inj hmem, mul_one]
  intro i hi hne
  rw [Lagrange.eval_basis_of_ne hne.symm hi, mul_zero]

end Sparse.Four
