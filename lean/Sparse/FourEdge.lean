import Sparse.FourLift
import Sparse.Repeat

/-! The second coefficient layer in the density argument. -/
open Polynomial Finset Sparse.Local
noncomputable section
namespace Sparse.Four

private theorem geom_pow {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (∀ i, 0 ≤ ((S m)^k).coeff i) ∧ 0 < ((S m)^k).coeff 0 ∧
    0 < ((S m)^k).coeff (k*(m-1)) := by
  induction k with
  | zero => simp [coeff_one]; intro i; split <;> norm_num
  | succ k ih =>
    have hs (i : ℕ) : 0 ≤ (S m).coeff i := by
      simp [S,coeff_X_pow]; split <;> norm_num
    have hn (z : ℕ × ℕ)  :
        0 ≤ ((S m)^k).coeff z.1 * (S m).coeff z.2 :=
      mul_nonneg (ih.1 _) (hs _)
    rw [pow_succ]
    refine ⟨fun i => ?_,?_,?_⟩
    · rw [coeff_mul]
      exact sum_nonneg fun z _ => hn z
    · rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,coeff_S hm,mul_one]
      exact ih.2.1
    · rw [coeff_mul,Nat.succ_mul]
      apply sum_pos' (fun z _ => hn z)
      refine ⟨(k*(m-1),m-1),mem_antidiagonal.mpr rfl,?_⟩
      simp only [coeff_S (by omega : m-1<m),mul_one]
      exact ih.2.2

-- Integrate a nonnegative difference starting at the left endpoint.
private theorem positive_left {f : ℚ[X]} {n : ℕ}
    (h0 : 0 < ((1-X)*f).coeff 0) (hn : ∀ i < n, 0 ≤ ((1-X)*f).coeff i) :
    ∀ i < n, 0 < f.coeff i := by
  intro i hi
  induction i with
  | zero => simpa [sub_mul] using h0
  | succ i ih =>
    have hh := hn _ hi
    rw [sub_mul,one_mul,coeff_sub,coeff_X_mul] at hh
    exact (ih (by omega)).trans_le (sub_nonneg.mp hh)

-- The reversed difference is X-1.
private theorem positive_right {f : ℚ[X]} {d n : ℕ} (hd : f.natDegree ≤ d)
    (h0 : 0 < ((X-1)*f).coeff (d+1))
    (hn : ∀ i < n, 0 ≤ ((X-1)*f).coeff (d+1-i)) (h : n ≤ d+1) :
    ∀ i < n, 0 < f.coeff (d-i) := by
  intro i hi
  induction i with
  | zero =>
    rw [sub_mul,one_mul,coeff_sub,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show f.natDegree < d+1 by omega),sub_zero] at h0
    exact h0
  | succ i ih =>
    have hh := hn _ hi
    rw [show d+1-(i+1)=d-(i+1)+1 by omega,sub_mul,one_mul,coeff_sub,coeff_X_mul,
      show d-(i+1)+1=d-i by omega] at hh
    exact (ih (by omega)).trans_le (sub_nonneg.mp hh)

theorem tail_positive {T U : ℚ[X]} {r m : ℕ} (hr : 7 ≤ r)
    (hm : 0 < m) (he : r+1 = 17*(m-1)) (dt : T.natDegree ≤ 2*r)
    (du : U.natDegree ≤ 14)
    (ht : (1-X)^2*T = C (((m:ℚ)^2)⁻¹^17)*(S m)^34-X^(r-6)*U) :
    ∀ i ≤ 2*r, i < r-6 ∨ r+6 < i → 0 < T.coeff i := by
  have hc : 0 < (((m:ℚ)^2)⁻¹^17) := by positivity
  obtain ⟨nn,lo,up⟩ := geom_pow hm 34
  have hL : ∀ i < r-6, ((1-X)*((1-X)*T)).coeff i =
      (((m:ℚ)^2)⁻¹^17)*((S m)^34).coeff i := by
    intro i hi
    rw [← mul_assoc,← sq,ht,coeff_sub,coeff_C_mul,coeff_X_pow_mul',ite_eq_right
      (by omega),sub_zero]
  have hR : ∀ i < r-6, ((X-1)*((X-1)*T)).coeff (2*r+1+1-i) =
      (((m:ℚ)^2)⁻¹^17)*((S m)^34).coeff (2*r+1+1-i) := by
    intro i hi
    rw [← mul_assoc, show (X-1)*(X-1)=(1-X:ℚ[X])^2 by ring, ht,coeff_sub,
      coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),
      coeff_eq_zero_of_natDegree_lt (show U.natDegree < 2*r+1+1-i-(r-6) by omega),sub_zero]
  have d1 : ((X-1)*T).natDegree ≤ 2*r+1 := by
    have hx : (X-1:ℚ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_mul_le.trans (by omega)
  have pl : ∀ i < r-6, 0 < ((1-X)*T).coeff i :=
    positive_left (by rw [hL 0 (by omega)]; exact mul_pos hc lo)
      (fun i hi => by rw [hL i hi]; exact mul_nonneg hc.le (nn _))
  have pr : ∀ i < r-6, 0 < ((X-1)*T).coeff (2*r+1-i) :=
    positive_right d1 (by
        rw [← Nat.sub_zero (2*r+1+1), hR 0 (by omega),show 2*r+1+1-0=34*(m-1) by omega]
        exact mul_pos hc up)
      (fun i hi => by rw [hR i hi]; exact mul_nonneg hc.le (nn _)) (by omega)
  intro i hi h
  rcases h with l|u
  · exact positive_left (pl 0 (by omega)) (n:=r-6) (fun j hj => (pl j hj).le) i l
  · have hh := positive_right dt (pr 0 (by omega)) (n:=r-6) (fun j hj => (pr j hj).le)
      (by omega) (2*r-i) (by omega)
    rwa [show 2*r-(2*r-i)=i by omega] at hh


variable {K : Type*} [Field K] (ι : ℚ →+* K) {x y : K}

/-- The Laurent tail, negated for the positivity calculation. -/
theorem edge_data (h : x*y=1) (hinj : Function.Injective (eval₂RingHom ι x))
    {m r : ℕ} (hm : 2 ≤ m) (hr : r+1 = 17*(m-1))
    {l D : ℚ[X]} (dl : l.natDegree ≤ 7)
    (hj : (gridPoly 1 m)^17-l = X^7*D) :
    ∃ T : ℚ[X], T.natDegree ≤ 2*r ∧
      T.eval₂ ι x = -(x^r * (diff ι 1 x y)^6 * D.eval₂ ι (diff ι 1 x y)) ∧
      ∀ i ≤ 2*r, i < r-6 ∨ r+6 < i → 0 < T.coeff i := by
  have hd : (X^6*D).natDegree ≤ r := by
    by_cases hz : D = 0
    · simp [hz]
    have dd := natDegree_sub_le ((gridPoly 1 m)^17) l
    rw [hj,natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow,natDegree_pow] at dd
    have := Nat.mul_le_mul_left 17 (grid_degree 1 m)
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow]
    omega
  obtain ⟨T,dt,ht⟩ := clear_eval ι h (X^6*D) hd
  rw [eval₂_mul,eval₂_pow,eval₂_X,← mul_assoc] at ht
  have dt' : (-T).natDegree ≤ 2*r := by rw [natDegree_neg]; omega
  refine ⟨-T,dt',by rw [eval₂_neg, ht],?_⟩
  obtain ⟨U,du,hu⟩ := clear_eval ι h l dl
  apply tail_positive (by omega : 7 ≤ r) (by omega : 0 < m) hr dt' (by omega : U.natDegree ≤ 14)
  have he := congrArg (eval₂RingHom ι (diff ι 1 x y)) hj
  simp only [coe_eval₂RingHom,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X] at he
  have hb := grid_eval ι (by decide : 0 < 1) h m
  rw [Nat.one_mul] at hb
  have hq := ratio_eq ι h hinj (by omega : 0 < m) hb
  apply hinj
  simp only [coe_eval₂RingHom,eval₂_neg,eval₂_sub,eval₂_one,eval₂_mul,eval₂_pow,eval₂_X,
    eval₂_C,map_pow,ht,hu]
  let w := diff ι 1 x y
  calc
    _ = x^(r+1) * (w^7 * D.eval₂ ι w) := by
      rw [show (1-x)^2 = -(x * w) by rw [diff_one ι h,neg_neg],pow_succ]
      unfold w
      ring
    _ = (x^(m-1) * (gridPoly 1 m).eval₂ ι w)^17 - x^(r-6) * (x^7 * l.eval₂ ι w) := by
      unfold w
      rw [← he,mul_pow,← pow_mul,Nat.mul_comm (m-1) 17, ←hr,← mul_assoc (x^(r-6)),← pow_add,
        show r-6+7=r+1 by omega]
      ring
    _ = _ := by unfold w; rw [hq]; ring

private theorem middle_coeff {r i : ℕ} (hr : 6 ≤ r) (hl : r-6 ≤ i) (hu : i ≤ r+6) :
    (X^(r-6)*(1-X:ℚ[X])^12).coeff i ≠ 0 := by
  rw [coeff_X_pow_mul',ite_eq_left hl,
    show (1-X:ℚ[X])^12 = (X+C (-1))^12 by rw [map_neg,map_one]; ring,
    coeff_X_add_C_pow]
  exact mul_ne_zero (pow_ne_zero _ (by decide))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

/-- Adjust only the last Taylor coefficient. The identities for all other
jets are unchanged, and the shifted second layer has no missing coefficient. -/
theorem choose_edge (h : x*y=1) (hinj : Function.Injective (eval₂RingHom ι x))
    {m r : ℕ} (hm : 2 ≤ m) (hr : r+1 = 17*(m-1)) {c : ℚ[X]}
    (j : Jets (gridPoly 1 m) c 0) :
    ∃ (δ : ℚ) (j' : Jets (gridPoly 1 m) c δ) (D T : ℚ[X]),
      j'.k = j.k ∧ (gridPoly 1 m)^17-j'.l=X^7*D ∧
      T.natDegree ≤ 2*r ∧ (∀ i ≤ 2*r, T.coeff i ≠ 0) ∧
      T.eval₂ ι x = x^r * (diff ι 1 x y)^6 * D.eval₂ ι (diff ι 1 x y) := by
  obtain ⟨D,hd⟩ := j.ljet
  obtain ⟨T,dt,ht,tail⟩ := edge_data ι h hinj hm hr j.dl hd
  let G := X^(r-6)*(1-X:ℚ[X])^12
  obtain ⟨δ,hδ⟩ := union_coeff T G
  let l := j.l+C δ*X^7
  have hl : (gridPoly 1 m)^17-l = X^7*(D-C δ) := by unfold l; rw [← sub_sub,hd]; ring
  have dl : l.natDegree ≤ 7 := (natDegree_add_le _ _).trans
    (max_le j.dl ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow _)))
  have top : l.coeff 7 = δ := by
    unfold l
    rw [coeff_add,j.ltop,coeff_C_mul,coeff_X_pow]; simp
  let j' : Jets (gridPoly 1 m) c δ :=
    ⟨j.k,l,j.g,j.f,j.dk,dl,j.dg,j.df,j.kjet,⟨D-C δ,hl⟩,top,j.gjet,j.fjet⟩
  refine ⟨δ,j',D-C δ,-(T+C δ*G),rfl,hl,?_,?_,?_⟩
  · rw [natDegree_neg]
    apply (natDegree_add_le _ _).trans
    refine max_le dt ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_))
    have dg : (1-X:ℚ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    rw [natDegree_X_pow,natDegree_pow]
    omega
  · intro i hi
    rw [coeff_neg,neg_ne_zero]
    apply hδ
    by_cases ho : i < r-6 ∨ r+6 < i
    · exact Or.inl (tail i hi ho).ne'
    · exact Or.inr (middle_coeff (by omega) (by omega) (by omega))
  · unfold G
    rw [eval₂_neg,eval₂_add,ht,eval₂_mul,eval₂_C,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_pow,eval₂_sub,eval₂_one,eval₂_X,eval₂_sub,eval₂_C]
    have hw : x^(r-6)*(1-x)^12=x^r*(diff ι 1 x y)^6 := by
      calc
        _ = x^(r-6)*(x*diff ι 1 x y)^6 := by rw [diff_one ι h]; ring
        _ = _ := by rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 6 ≤ r)]
    rw [hw]
    ring

end Sparse.Four
