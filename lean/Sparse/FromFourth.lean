import Sparse.Problem
import Sparse.FourProof

namespace EpochAudit

/-- The fourth-root estimate implies the strict test as soon as the degree
exceeds the fourth power of the constant. -/
theorem fourth (N : ℕ) :
    ∃ p : Polynomial ℤ, N < p.natDegree ∧ meetsPrompt p := by
  obtain ⟨p, hd, hs, hw⟩ := Sparse.fourth_root (max N (74000000 ^ 4))
  obtain ⟨hN, hC⟩ := max_lt_iff.mp hd
  refine ⟨p, hN, (faithful p).mpr ⟨Nat.zero_le _ |>.trans_lt hN, hs, ?_⟩⟩
  have h := hw.trans_lt (Nat.mul_lt_mul_of_pos_right hC ((Nat.zero_le N).trans_lt hN))
  by_contra! hle
  apply (not_le_of_gt h)
  simpa only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two] using
    (Nat.mul_le_mul hle hle)

theorem fourthList : listAnswer := by
  obtain ⟨p, _, h⟩ := fourth 0
  exact toListAnswer p h

end EpochAudit
