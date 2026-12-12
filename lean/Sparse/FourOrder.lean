import Sparse.FourLow

open Polynomial Finset
noncomputable section
namespace Sparse.Four.Frame
variable {K : Type*} [Field K] {r : Frame K} {a : K}

theorem Faithful.rev (hr : r.Faithful) : r.revF.Faithful := by
  let _ : Invertible (r.x⁻¹) := ⟨r.x,mul_inv_cancel₀ r.nx,inv_mul_cancel₀ r.nx⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro P hP
  change P.eval₂ r.ι r.x⁻¹ = 0 at hP
  have he := eval₂_reflect_mul_pow r.ι (r.x⁻¹) _ P le_rfl
  change (reflect P.natDegree P).eval₂ r.ι r.x * (r.x⁻¹)^P.natDegree = _ at he
  rw [hP] at he
  have hz := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ (inv_ne_zero r.nx))
  exact reflect_eq_zero_iff.mp (hr (show (eval₂RingHom r.ι r.x) (reflect P.natDegree P) =
    (eval₂RingHom r.ι r.x) 0 by simpa using hz))

theorem Laurent.rev (ha : r.Laurent a) : r.revF.Laurent a := by
  obtain ⟨n,P,hP⟩ := ha
  let _ : Invertible r.x := invertibleOfNonzero r.nx
  have hh := eval₂_reflect_mul_pow r.ι r.x _ P le_rfl
  change (reflect P.natDegree P).eval₂ r.ι r.x⁻¹ * r.x^P.natDegree = _ at hh
  rw [← hP] at hh
  refine ⟨P.natDegree,X^n*reflect P.natDegree P,?_⟩
  change (r.x⁻¹)^P.natDegree*a=(X^n*reflect P.natDegree P).eval₂ r.ι r.x⁻¹
  rw [eval₂_mul,eval₂_pow,eval₂_X]
  apply mul_right_cancel₀ (pow_ne_zero n r.nx)
  apply mul_right_cancel₀ (pow_ne_zero P.natDegree r.nx)
  calc
    _ = r.x^n * a := by
      rw [inv_pow]; field_simp [r.nx]
    _ = _ := by
      rw [← hh,inv_pow]
      field_simp [r.nx]

theorem Low.shift {n : ℤ} (ha : r.Low n a) : r.Low 0 (r.x^(-n)*a) := by
  simpa using (Low.atom r (-n)).mul ha

/-- Two one-sided Laurent bounds give an ordinary polynomial in the
required degree range. -/
theorem clear_bounds {d : ℕ} (hr : r.Faithful) (lo : r.Low (-d) a)
    (hi : r.revF.Low (-d) a) :
    ∃ F : ℚ[X], F.natDegree ≤ 2*d ∧ r.x^d * a = F.eval₂ r.ι r.x := by
  obtain ⟨F,hF⟩ := lo.shift
  obtain ⟨G,hG⟩ := hi.shift
  simp only [neg_neg,zpow_natCast,zpow_zero,one_mul] at hF hG
  change (r.x⁻¹)^d * a = G.eval₂ r.ι r.x⁻¹ at hG
  refine ⟨F,?_,hF⟩
  let _ : Invertible (r.x⁻¹) := ⟨r.x,mul_inv_cancel₀ r.nx,inv_mul_cancel₀ r.nx⟩
  let N := G.natDegree
  have he := eval₂_reflect_mul_pow r.ι (r.x⁻¹) N G le_rfl
  change (reflect N G).eval₂ r.ι r.x * (r.x⁻¹)^N = _ at he
  have eq : X^N * F = X^(2*d) * reflect N G := by
    apply hr
    simp only [coe_eval₂RingHom,eval₂_mul,eval₂_pow,eval₂_X,← hF]
    rw [← hG] at he
    have hg : (reflect N G).eval₂ r.ι r.x = (r.x⁻¹)^d*a*r.x^N := by
      rw [← he,mul_assoc,← mul_pow,inv_mul_cancel₀ r.nx,one_pow,mul_one]
    rw [hg,pow_mul',sq,inv_pow]
    field_simp [r.nx]
  by_cases hz : F=0
  · simp [hz]
  have h := natDegree_mul_le (p:=X^(2*d)) (q:=reflect N G)
  rw [← eq,natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow,natDegree_X_pow] at h
  have hs : (reflect N G).natDegree ≤ N :=
    natDegree_reflect_le.trans (max_le le_rfl le_rfl)
  omega

theorem Low.cancel_poly (hr : r.Faithful) (ha : r.Laurent a) {P : ℚ[X]}
    (hP : P.eval 0 ≠ 0) {i : ℤ} (h : r.Low i (a*P.eval₂ r.ι r.x)) :
    r.Low i a := by
  obtain ⟨n,hn⟩ := ha.low
  by_cases hle : i ≤ -↑n
  · exact hn.weaken hle
  obtain ⟨A,hA⟩ := hn
  obtain ⟨B,hB⟩ := h
  let l := (i+n).toNat
  have hl : (l:ℤ)=i+n := by unfold l; omega
  have he : A*P=X^l*B := by
    apply hr
    simp only [coe_eval₂RingHom,eval₂_mul,eval₂_pow,eval₂_X]
    rw [← zpow_natCast,hl,zpow_add₀ r.nx,zpow_natCast]
    rw [hA, mul_assoc,zpow_neg,zpow_natCast] at hB
    have hh := congrArg (fun z => r.x^n*z) hB
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ r.nx)] at hh
    rw [hh]; ring
  have hc : IsCoprime X P := by
    obtain ⟨G,hG⟩ := (X_dvd_iff.mpr (show (P-C (P.eval 0)).coeff 0=0 by
      rw [coeff_zero_eq_eval_zero]; simp))
    refine ⟨-C (P.eval 0)⁻¹*G,C (P.eval 0)⁻¹,?_⟩
    calc
      _ = C (P.eval 0)⁻¹ * (P-X*G) := by ring
      _ = 1 := by rw [←hG,sub_sub_cancel,← map_mul,inv_mul_cancel₀ hP,map_one]
  obtain ⟨U,hU⟩ := hc.pow_left.dvd_of_dvd_mul_right (show X^l ∣ A*P from ⟨B,he⟩)
  refine ⟨U,?_⟩
  rw [hA,hU,eval₂_mul,eval₂_pow,eval₂_X,← mul_assoc,← zpow_natCast,hl,← zpow_add₀ r.nx]
  ring_nf


theorem Low.drop_diff (hr : r.Faithful) (ha : r.Laurent a)
    {t k : ℕ} (ht : 0 < t) {i : ℤ}
    (h : r.Low i ((diff r.ι t (r.x^t) (r.x⁻¹^t))^k * a)) :
    r.Low (k*(t:ℤ)+i) a := by
  let W : ℚ[X] := C (-((t:ℚ)^2)⁻¹)*(1-X^t)^2
  have hw : (W^k).eval 0 ≠ 0 := by
    simp [W,zero_pow ht.ne',ht.ne']
  apply Low.cancel_poly hr ha hw
  have hh : r.x^t*diff r.ι t (r.x^t) (r.x⁻¹^t) = W.eval₂ r.ι r.x := by
    have hi : r.x^t*r.x⁻¹^t=1 := by rw [← mul_pow,mul_inv_cancel₀ r.nx,one_pow]
    unfold W
    rw [diff_factor r.ι _ hi,eval₂_mul,eval₂_C,map_neg,eval₂_pow,eval₂_sub,eval₂_one,eval₂_pow,eval₂_X]
    rw [← mul_assoc,mul_left_comm,hi,mul_one]
  rw [eval₂_pow,← hh,mul_pow,←pow_mul,mul_comm a,mul_assoc, mul_comm (k:ℤ),← Nat.cast_mul]
  exact (Low.npow r (t*k)).mul h

end Sparse.Four.Frame
