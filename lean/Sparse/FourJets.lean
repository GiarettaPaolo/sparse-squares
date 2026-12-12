import Sparse.Base

/-!
Taylor data for four-scale cancellation, with no power series axioms.
Truncation is realized by ordinary monic polynomial remainder.
-/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
set_option maxRecDepth 8192

section Truncation
variable {R : Type*} [CommRing R] [Nontrivial R]

theorem truncate_at_zero (a : R[X]) {n : ℕ} (hn : 0 < n) :
    ∃ b : R[X], b.natDegree < n ∧ X^n ∣ a-b := by
  have hn' : (X^n:R[X]) ≠ 1 := by
    intro he
    have := congrArg natDegree he
    rw [natDegree_X_pow,natDegree_one] at this
    omega
  refine ⟨a %ₘ (X^n), (natDegree_modByMonic_lt a (monic_X_pow _) hn').trans_eq
      (natDegree_X_pow _), ?_⟩
  rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
  exact dvd_mul_right _ _

theorem unit_inverse (a : R[X]) (ha : a.eval 0 = 1) {n : ℕ} (hn : 0 < n) :
    ∃ b : R[X], b.natDegree < n ∧ X^n ∣ 1-a*b := by
  let d := 1-a
  have hd : X ∣ d := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; simp [d,ha])
  let s := ∑ i ∈ range n, d^i
  have hs : a*s = 1-d^n := by
    rw [← geom_sum_mul_neg,show 1-d=a by unfold d; ring,mul_comm]
  obtain ⟨b,hb,hb'⟩ := truncate_at_zero s hn
  refine ⟨b,hb,?_⟩
  rw [show 1-a*b=d^n+a*(s-b) by rw [mul_sub,hs]; ring]
  exact dvd_add (pow_dvd_pow_of_dvd hd _) (dvd_mul_of_dvd_right hb' _)

omit [Nontrivial R] in
theorem substitute_mod {a b d : R[X]} (h : d ∣ a-b) (u : R[X]) :
    d.comp u ∣ a.comp u - b.comp u := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v.comp u,?_⟩
  rw [← sub_comp,hv,mul_comp]

/-- Pull a jet back through U = X*u, u(0)=1, without postulating an inverse. -/
theorem inverse_substitution (u a : R[X]) (hu : u.eval 0 = 1) (n : ℕ) :
    ∃ b : R[X], b.natDegree ≤ n ∧ X^n ∣ a-b.comp (X*u) := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨b,db,t,ht⟩ := ih
    let r := C (t.eval 0)
    have hd : X ∣ t-r*u^n := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero]; simp [r,hu]
    refine ⟨b+r*X^n,?_,?_⟩
    · have dr : (r*X^n).natDegree ≤ n :=
        (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)
      exact (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    · have hr : r.comp (X*u) = r := C_comp
      rw [add_comp,mul_comp,hr,pow_comp,X_comp,← sub_sub,ht,mul_pow,
          show X^n*t-r*(X^n*u^n)=X^n*(t-r*u^n) by ring,pow_succ]
      exact mul_dvd_mul (dvd_refl _) hd

theorem pullback (u a : R[X]) (hu : u.eval 0 = 1) {n : ℕ} (hn : 0 < n) :
    ∃ b : R[X], b.natDegree < n ∧ X^n ∣ a-b.comp (X*u) := by
  obtain ⟨b,_,h⟩ := inverse_substitution u a hu n
  obtain ⟨d,hd,hd'⟩ := truncate_at_zero b hn
  have hsub := substitute_mod hd' (X*u)
  rw [pow_comp,X_comp,mul_pow] at hsub
  refine ⟨d,hd,?_⟩
  rw [show a-d.comp (X*u)=(a-b.comp (X*u))+(b.comp (X*u)-d.comp (X*u)) by ring]
  exact dvd_add h (dvd_trans (dvd_mul_right _ _) hsub)

end Truncation

/-- U(w)=w*u(w) and C(U(w))=w*u(w)*c(U(w)).
The signs of the remainders are fixed for the subsequent identities. -/
structure Jets (u c : ℚ[X]) (δ : ℚ) where
  k : ℚ[X]
  l : ℚ[X]
  g : ℚ[X]
  f : ℚ[X]
  dk : k.natDegree < 6
  dl : l.natDegree ≤ 7
  dg : g.natDegree < 12
  df : f.natDegree < 238
  kjet : X^6 ∣ 1-(u*c.comp (X*u))^6*k
  ljet : X^7 ∣ u^17-l
  ltop : l.coeff 7 = δ
  gjet : X^12 ∣ k^2-g.comp (X*u)
  fjet : X^238 ∣ (X*c)^6*g-f

theorem make_jets {u c : ℚ[X]} (hu : u.eval 0 = 1) (hc : c.eval 0 = 1) (δ : ℚ) :
    Nonempty (Jets u c δ) := by
  obtain ⟨k,dk,hk⟩ := unit_inverse ((u*c.comp (X*u))^6)
    (by simp [eval_comp,hu,hc]) (by decide : 0 < 6)
  obtain ⟨l,dl,hl⟩ := truncate_at_zero (u^17) (by decide : 0 < 7)
  obtain ⟨g,dg,hg⟩ := pullback u (k^2) hu (by decide : 0 < 12)
  obtain ⟨f,df,hf⟩ := truncate_at_zero ((X*c)^6*g) (by decide : 0 < 238)
  refine ⟨⟨k,l+C δ*X^7,g,f,dk,?_,dg,df,hk,?_,?_,hg,hf⟩⟩
  · exact (natDegree_add_le _ _).trans (max_le dl.le
      ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)))
  · rw [← sub_sub]
    exact dvd_sub hl (dvd_mul_left _ _)
  · rw [coeff_add,coeff_eq_zero_of_natDegree_lt dl,coeff_C_mul,coeff_X_pow]
    simp

theorem Jets.fine {u c : ℚ[X]} {δ : ℚ} (j : Jets u c δ) :
    X^12 ∣ X^6*j.k-j.f.comp (X*u) := by
  have f := substitute_mod j.fjet (X*u)
  rw [pow_comp,X_comp,mul_pow,mul_comp,pow_comp,mul_comp,X_comp] at f
  have hd : X^12 ∣ (X*u*c.comp (X*u))^6*j.g.comp (X*u)-j.f.comp (X*u) :=
    dvd_trans (dvd_trans (pow_dvd_pow _ (by decide : 12 ≤ 238)) (dvd_mul_right _ _)) f
  let a := u*c.comp (X*u)
  have he : X^12 ∣ X^6*(1-a^6*j.k)*j.k := by
    have h := mul_dvd_mul (dvd_refl (X^6:ℚ[X])) j.kjet
    rw [← pow_add] at h
    exact dvd_mul_of_dvd_left h _
  have hh := dvd_mul_of_dvd_right j.gjet ((X*a)^6)
  rw [show X^6*j.k-j.f.comp (X*u) =
        X^6*(1-a^6*j.k)*j.k+(X*a)^6*(j.k^2-j.g.comp (X*u))+
          ((X*u*c.comp (X*u))^6*j.g.comp (X*u)-j.f.comp (X*u)) by unfold a; ring]
  exact dvd_add (dvd_add he hh) hd

/-- Simultaneous one-sided orientation and correction jets. -/
theorem orient_jets (J : ℕ) :
    ∃ T H : ℚ[X], T.natDegree < 476 ∧ H.natDegree < 476 ∧
      X^476 ∣ 1-(1-X)^(238*J-357)*T ∧
      X^476 ∣ (Local.S J).comp (1-X)^476 * T - H := by
  obtain ⟨T,dt,ht⟩ := unit_inverse ((1-X:ℚ[X])^(238*J-357))
    (by simp) (by decide : 0 < 476)
  obtain ⟨H,dh,hh⟩ := truncate_at_zero ((Local.S J).comp (1-X)^476*T) (by decide : 0<476)
  exact ⟨T,H,dt,dh,ht,hh⟩

end Sparse.Four
