import Sparse.FourFamily

/-!
Multiplying by the optional fill polynomial at the end need only enlarge
the period coordinate of each box. The length in that coordinate goes from
325 to 651, instead of paying a factor of 327 for a product-set estimate.
The number of repeats may be tuned independently of the three grid scales.
-/
open Polynomial Finset
noncomputable section
namespace Sparse.Four
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def wide (m J K center a b d : ℕ) : Finset ℕ :=
  ((range 651) ×ˢ ((range (2*a+1)) ×ˢ ((range (2*b+1)) ×ˢ range (2*d+1)))).image
    (fun z => ((center : ℤ) + (z.1 - (162:ℤ))*p m J K +
        (z.2.1 - (a:ℤ)) + (z.2.2.1 - (b:ℤ))*m + (z.2.2.2 - (d:ℤ))*(m*J:ℕ)).toNat)

theorem weighted_card {m J K center a b d : ℕ} {F Q : ℚ[X]}
    (hp : 0 < p m J K) (hF : F.support ⊆ box m J K center a b d)
    (hQ : Uses (p m J K) {0} Q) (dQ : Q.natDegree ≤ 326 * p m J K) :
    (F*Q).support.card ≤ 327 + 651 * ((2*a+1) * ((2*b+1) * (2*d+1))) := by
  let P := p m J K
  let axis := (range 327).image (fun i => i*P)
  have hc : axis.card ≤ 327 := card_image_le.trans_eq (card_range _)
  have hw : (wide m J K center a b d).card ≤ 651 * ((2*a+1) * ((2*b+1) * (2*d+1))) := by
    unfold wide
    apply card_image_le.trans
    rw [card_product,card_product,card_product,card_range,card_range,card_range,card_range]
  apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add hc hw))
  apply card_le_card
  intro i hi
  obtain ⟨u,v,rfl,hu,hv⟩ := mul_witness (mem_support_iff.mp hi)
  have vd := Nat.dvd_of_mod_eq_zero (mem_singleton.mp (hQ _ hv))
  have dl : v ≤ 326*P := (le_natDegree_of_ne_zero hv).trans dQ
  obtain ⟨j,rfl⟩ := vd
  have dj : j ≤ 326 := by
    rw [Nat.mul_comm] at dl
    exact Nat.le_of_mul_le_mul_right dl hp
  by_cases hu0 : u=0
  · apply mem_union_left
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),by rw [hu0,zero_add]; exact Nat.mul_comm _ _⟩
  apply mem_union_right
  obtain ⟨z,hz,he⟩ := mem_image.mp (hF (mem_support_iff.mpr hu))
  apply mem_image.mpr
  refine ⟨(z.1+j,z.2),?_,?_⟩
  · simp only [mem_product,mem_range] at hz ⊢
    exact ⟨by omega,hz.2⟩
  · have eq : ((center : ℤ) + (↑(z.1+j) - (162:ℤ))*p m J K +
        (z.2.1 - (a:ℤ)) + (z.2.2.1 - (b:ℤ))*m + (z.2.2.2 - (d:ℤ))*(m*J:ℕ)) =
        (center : ℤ) + (z.1 - (162:ℤ))*p m J K +
        (z.2.1 - (a:ℤ)) + (z.2.2.1 - (b:ℤ))*m + (z.2.2.2 - (d:ℤ))*(m*J:ℕ) +
          ↑(p m J K * j) := by rw [Nat.cast_add,Nat.cast_mul (p m J K)]; ring
    rw [eq]
    omega

def wideBound (t : ℕ) :=
  3*327+651 * ((474*t+25) + 313*(4001+1904*t) + 553*2401*(4*t+1))

theorem weighted_sum {t : ℕ} (b : Block t) {Q : ℚ[X]}
    (hQ : Uses (p t t t) {0} Q) (dQ : Q.natDegree ≤ 326 * p t t t) :
    ((b.W+b.U+b.V)*Q).support.card ≤ wideBound t := by
  rw [add_mul,add_mul]
  have hw := weighted_card b.ends.positive b.bounds.fine hQ dQ
  have hu := weighted_card b.ends.positive b.bounds.mid hQ dQ
  have hv := weighted_card b.ends.positive b.bounds.coarse hQ dQ
  have := wt_add (b.W*Q) (b.U*Q)
  have := wt_add (b.W*Q+b.U*Q) (b.V*Q)
  unfold wideBound
  omega

theorem weighted_square {t q : ℕ} (b : Block t) {Q : ℚ[X]}
    (hQ : Uses (p t t t) {0} Q) (dQ : Q.natDegree ≤ 163 * p t t t) :
    ((Q*(rep (p t t t) (q+1)*b.F))^2).support.card ≤ 2*q+627+3*wideBound t := by
  set P := p t t t
  have d2 : (Q^2).natDegree ≤ 326*P := by rw [natDegree_pow]; omega
  have hc := weighted_sum b (hQ.pow 2) d2
  have hm := rep_degree P q
  have hA := b.spineDegree
  have hB := ((b.spine.mul (hQ.pow 2)).mul ((rep_uses P (q+1)).pow 2))
  have h1 := natDegree_mul_le (p:=b.A) (q:=Q^2)
  have h2 := natDegree_mul_le (p:=b.A*Q^2) (q:=(rep P (q+1))^2)
  rw [natDegree_pow] at h2
  have h3 : (b.A*Q^2*(rep P (q+1))^2).natDegree ≤ (2*q+626)*P := by
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have weight := Uses.count b.ends.positive hB h3
  rw [card_singleton,mul_one] at weight
  have eq : (Q*(rep P (q+1)*b.F))^2 =
      X^b.shift*(b.A*Q^2*(rep P (q+1))^2)+(1-X^((q+1)*P))^2*((b.W+b.U+b.V)*Q^2) := by
    rw [← rep_diff,mul_pow Q,mul_pow (rep P (q+1)),b.square]
    ring
  have sh := wt_mul (X^b.shift) (b.A*Q^2*(rep P (q+1))^2)
  rw [support_X_pow,card_singleton,one_mul] at sh
  rw [eq]
  apply (wt_add _ _).trans
  exact Nat.add_le_add (by omega)
    ((wt_mul _ _).trans (Nat.mul_le_mul (wt_one_sub_sq _) hc))

theorem family_at {t q : ℕ} (b : Block t) (hq : 165 ≤ q) :
    ∃ f : ℤ[X], q*p t t t ≤ f.natDegree ∧ f.natDegree ≤ (q+326)*p t t t ∧
      f.support = range (f.natDegree+1) ∧ (f*f).support.card ≤ 2*q+627+3*wideBound t := by
  obtain ⟨Q,hQ,dQ,_,fill,deg⟩ := fill_dense (q:=q) b.ends hq
  obtain ⟨f,df,hf,wf⟩ := clear_preserving _ (fun n => fill n (Nat.zero_le n))
  refine ⟨f,?_,?_,?_,?_⟩
  · rw [df]; simpa using deg
  · rw [df]
    have h1 := rep_degree (p t t t) q
    have h2 := b.ends.degree
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add dQ (natDegree_mul_le.trans (Nat.add_le_add h1 h2))).trans
    rw [Nat.add_mul]; omega
  · ext i
    rw [mem_support_iff,Finset.mem_range,Nat.lt_succ_iff]
    exact ⟨le_natDegree_of_ne_zero,hf i⟩
  · rw [← sq,wf]
    exact weighted_square b hQ dQ

theorem tuned {t : ℕ} (ht : 1000 ≤ t) (b : Block t) :
    ∃ f : ℤ[X], (210*t)^4 ≤ f.natDegree ∧ f.natDegree ≤ (210*t+1)^4 ∧
      f.support = range (f.natDegree+1) ∧ (f*f).support.card ≤ 74000000*(210*t) := by
  obtain ⟨f,df,uf,hf,w⟩ := family_at (q:=210^4*t) b (by omega)
  refine ⟨f,?_,?_,hf,?_⟩
  · rw [show (210*t)^4=210^4*t*p t t t by unfold p; ring]; exact df
  · apply uf.trans
    calc
      _ ≤ (210^4*t+326)*p t t t + (37043674*t^3+264600*t^2+840*t+1) :=
        Nat.le_add_right _ _
      _ = (210*t+1)^4 := by unfold p; ring
  · unfold wideBound at w
    omega

end Sparse.Four
