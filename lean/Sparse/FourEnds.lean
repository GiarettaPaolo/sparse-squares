import Sparse.FourEdge
import Sparse.Dense

/-! The two coefficient layers at the ends. Take B = Z^5+Z^(-5).
A bounded number of extra shifts in Sparse.fill_dense handles the interior. -/
open Polynomial Finset Sparse.Local
noncomputable section
namespace Sparse.Four

private theorem left_shift (a : ℚ) (n : ℕ) {d i : ℕ} (hi : i < d) (f : ℚ[X]) :
    ((1+C a*X^d)^n*f).coeff i = f.coeff i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,add_mul,one_mul,coeff_add,ih,mul_assoc,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_right (not_le_of_gt hi),mul_zero,add_zero]

theorem shift_degree (a : ℚ) (n d : ℕ) (f : ℚ[X]) :
    ((1+C a*X^d)^n*f).natDegree ≤ n*d+f.natDegree := by
  have hc : (1+C a*X^d).natDegree ≤ d := (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)))
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n hc) _

private theorem right_shift (a : ℚ) (n : ℕ) {f : ℚ[X]} {d i : ℕ}
    (hi : f.natDegree < i+d) :
    ((1+C a*X^d)^n*f).coeff (i+n*d) = a^n * f.coeff i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd := shift_degree a n d f
    rw [pow_succ',mul_assoc,add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,
      Nat.succ_mul,← Nat.add_assoc,coeff_X_pow_mul,ih,
      coeff_eq_zero_of_natDegree_lt (show ((1+C a*X^d)^n*f).natDegree < i+n*d+d by omega),
      zero_add,pow_succ',mul_assoc]

def edgeLayer (P : ℕ) (T : ℚ[X]) :=
  C (-1/(P:ℚ)^2) * ((1+X^(10*P))^16 * ((1-X^P)^2 * T))

def baseLayer (P r : ℕ) (f : ℚ[X]) :=
  X^r * ((1+X^(10*P))^15 * (X^(6*P) + f))

variable {r P : ℕ} {T f : ℚ[X]}

private theorem edge_left (hp : 0 < P) {i : ℕ} (hi : i < P)
    (ht : T.coeff i ≠ 0) : (edgeLayer P T).coeff i ≠ 0 := by
  have h1 := left_shift 1 16 (by omega : i < 10*P) ((1-X^P)^2*T)
  have h2 := left_shift (-1) 2 hi T
  simp only [map_one,one_mul] at h1
  simp only [map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at h2
  rw [edgeLayer,coeff_C_mul,h1,h2]
  exact mul_ne_zero (div_ne_zero (by decide) (by positivity)) ht

private theorem edge_right (hp : 0 < P) (hr : 2*r < P)
    (dt : T.natDegree ≤ 2*r) {i : ℕ} (ht : T.coeff i ≠ 0) :
    (edgeLayer P T).coeff (i+162*P) ≠ 0 := by
  have h1 := right_shift (-1) 2 (show T.natDegree < i+P by omega)
  have hd := shift_degree (-1) 2 P T
  simp only [map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at h1 hd
  have h2 := right_shift 1 16 (show ((1-X^P)^2*T).natDegree < i+2*P+10*P by omega)
  simp only [map_one,one_mul,one_pow] at h2
  rw [edgeLayer,coeff_C_mul,show i+162*P=i+2*P+16*(10*P) by omega,h2,h1]
  exact mul_ne_zero (div_ne_zero (by decide) (by positivity))
    (mul_ne_zero (pow_ne_zero _ (by decide)) ht)

private theorem base_left (hf : Baseline P f) {i : ℕ} (lo : r < i) (hi : i < P) :
    (baseLayer P r f).coeff i ≠ 0 := by
  have h1 := left_shift 1 15 (by omega : i-r < 10*P) (X^(6*P)+f)
  simp only [map_one,one_mul] at h1
  rw [baseLayer,coeff_X_pow_mul',ite_eq_left lo.le,h1,coeff_add,coeff_X_pow,
    ite_eq_right (by omega),zero_add]
  exact hf.first (by omega) (by omega)

private theorem base_right (hf : Baseline P f) {i : ℕ} (lo : 161*P+r < i)
    (hi : i < 162*P+r) : (baseLayer P r f).coeff i ≠ 0 := by
  let j := i-(161*P+r)
  have hd : (X^(6*P)+f).natDegree < j+11*P+10*P := by
    have := hf.degree
    exact (natDegree_add_le _ _).trans_lt (by rw [natDegree_X_pow]; omega)
  have h1 := right_shift 1 15 hd
  simp only [map_one,one_mul,one_pow] at h1
  rw [baseLayer,coeff_X_pow_mul',ite_eq_left (by omega),
    show i-r=j+11*P+15*(10*P) by unfold j; omega,h1,coeff_add,coeff_X_pow,
    ite_eq_right (by omega),zero_add]
  exact hf.last (by unfold j; omega) (by unfold j; omega)


/-- Reduction of the interpolated baseline, without choosing any roots of unity. -/
theorem Baseline.cyclic_dvd (hf : Baseline P f) (hp : 0 < P) :
    1-X^P ∣ X^(6*P)+f - (1 - C (2/(P:ℚ))*S P) := by
  have hn : (P:ℚ) ≠ 0 := by positivity
  have hd : 1-X ∣ f + C 2*X^(6*P) :=
    (dvd_pow_self _ (by decide : 12 ≠ 0)).trans hf.aroundOne
  obtain ⟨G,hG⟩ := (show S P ∣ f from
    (dvd_pow_self _ (by decide : 12 ≠ 0)).trans hf.otherRoots)
  have he : (P:ℚ)*eval 1 G+2=0 := by
    obtain ⟨H,hH⟩ := hd
    rw [hG] at hH
    simpa [eval_S] using congrArg (eval 1) hH
  have ha : 1-X ∣ G+C (2/(P:ℚ)) := by
    apply sub_one
    rw [eval_add,eval_C,add_div' _ _ _ hn]; field_simp; linarith
  have hb : 1-X^P ∣ f+C (2/(P:ℚ))*S P := by
    rw [hG,mul_comm (C _),← mul_add,← geom]
    exact mul_dvd_mul (dvd_refl _) ha
  have hc : (1-X^P:ℚ[X]) ∣ X^(6*P)-1 := by
    rw [Nat.mul_comm, pow_mul]
    exact (show (1-X^P:ℚ[X]) ∣ (X^P-1) by
      exact ⟨-1, by ring⟩).trans (sub_one_dvd_pow_sub_one _ 6)
  convert hc.add hb using 1
  ring

/-- B^15 is 2^15 modulo 1−Z. -/
theorem baseLayer_cyclic (hf : Baseline P f) (hp : 0 < P) (r : ℕ) :
    1-X^P ∣ baseLayer P r f - C ((2:ℚ)^15)*X^r*Local.cyclic P := by
  have hd : (1-X^P:ℚ[X]) ∣ (1+X^(10*P))-C 2 := by
    rw [Nat.mul_comm,pow_mul,show (1+(X^P)^10-C 2:ℚ[X])=(X^P)^10-1 by
      rw [map_ofNat]; ring]
    exact (show (1-X^P:ℚ[X]) ∣ (X^P-1) by exact ⟨-1,by ring⟩).trans
      (sub_one_dvd_pow_sub_one _ 10)
  have hb := hd.trans (sub_dvd_pow_sub_pow (1+X^(10*P)) (C 2) 15)
  have ha : 1-X^P ∣ X^(6*P)+f - Local.cyclic P := hf.cyclic_dvd hp
  have h1 := dvd_mul_of_dvd_left hb (X^(6*P)+f)
  have h2 := dvd_mul_of_dvd_right ha (C 2 ^ 15)
  rw [map_pow, baseLayer]
  convert dvd_mul_of_dvd_right (dvd_add h1 h2) (X^r) using 1
  ring

/-- Two layers suffice to produce all three hypotheses of the filling lemma. -/
theorem ends_of_layers {F : ℚ[X]} {a : ℚ} (hp : 2 < P) (hr : 2*r < P)
    (hf : Baseline P f) (dt : T.natDegree ≤ 2*r) (ht : ∀ i ≤ 2*r, T.coeff i ≠ 0)
    (hdeg : F.natDegree ≤ 162*P+2*r)
    (hfill : ∀ i, (baseLayer P r f).coeff i ≠ 0 ∨ (edgeLayer P T).coeff i ≠ 0 →
      F.coeff i ≠ 0)
    (ha : a ≠ 0) (hcyc : 1-X^P ∣ F-C a*X^r*Local.cyclic P) :
    Ends P 163 0 F := by
  have hP : 0 < P := by omega
  have end_right (i : ℕ) (hu : i ≤ 162*P+2*r) (hl : 161*P+2*r < i) : F.coeff i ≠ 0 := by
    apply hfill
    by_cases h : i < 162*P+r
    · exact Or.inl (base_right hf (by omega) h)
    · right
      rw [show i = (i-162*P)+162*P by omega]
      exact edge_right hP hr dt (ht _ (by omega))
  have hd : F.natDegree = 162*P+2*r := hdeg.antisymm
    (le_natDegree_of_ne_zero (end_right _ le_rfl (by omega)))
  refine ⟨hP,by omega,by omega,?_,fun i hi hl => end_right i (by omega) (by omega),?_⟩
  · intro i _ hi
    apply hfill
    by_cases h : i ≤ 2*r
    · exact Or.inr (edge_left hP (by omega) (ht i h))
    · exact Or.inl (base_left hf (by omega) (by omega))
  · let R := C a * (X^r-C (2/(P:ℚ))*S P)
    have hR : R.natDegree < P := by
      have hs : (S P).natDegree < P := by
        unfold S
        apply lt_of_le_of_lt (natDegree_sum_le _ _) _
        exact Finset.sup_lt_iff hP |>.mpr fun j hj => by
          simp only [Function.comp_apply,natDegree_X_pow]; exact mem_range.mp hj
      exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_sub_le _ _).trans_lt
        (max_lt (by rw [natDegree_X_pow]; omega) ((natDegree_C_mul_le _ _).trans_lt hs)))
    have hdv : 1-X^P ∣ F-R := by
      have he : C a*X^r*Local.cyclic P-R=(1-X^P)*(C a*C (2/(P:ℚ))*S r) := by
        unfold R Local.cyclic
        rw [← geom,show S P*(1-X)*(C a*C (2/(P:ℚ))*S r)=
          C a*C (2/(P:ℚ))*S P*(S r*(1-X)) by ring,geom]
        ring
      rw [show F-R=F-C a*X^r*Local.cyclic P+(C a*X^r*Local.cyclic P-R) by ring,he]
      exact dvd_add hcyc (dvd_mul_right _ _)
    obtain ⟨U,hU⟩ := hdv
    refine ⟨R,U,by rw [← hU]; ring,hR,?_,?_⟩
    · intro i hi
      have hn : (2:ℚ) < P := by exact_mod_cast hp
      have hn' : (P:ℚ) ≠ 0 := by linarith
      unfold R
      rw [coeff_C_mul,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_S hi,mul_one]
      apply mul_ne_zero ha
      apply sub_ne_zero.mpr
      split
      · intro he
        have := (div_eq_iff hn').mp he.symm
        linarith
      · exact Ne.symm (div_ne_zero (by decide) hn')
    · by_cases hz : U=0
      · simp [hz]
      have hN : (1-X^P:ℚ[X]).natDegree = P := by
        rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one,natDegree_X_pow]; omega),
          natDegree_X_pow]
      have dd := natDegree_sub_le F R
      rw [hU,natDegree_mul (by intro h; rw [h,natDegree_zero] at hN; omega) hz,hN] at dd
      omega

end Sparse.Four
