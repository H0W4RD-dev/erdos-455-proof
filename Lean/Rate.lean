import Tune

namespace Bounty.Rate

noncomputable section
open Classical Finset Info Bounty.Cycle Bands ConvexPrimes Tune
variable {ι α : Type} [Fintype ι]

theorem length_cost (P : Setoid ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, x j ∈ t) (A : ℝ) (ha : 0 < A) (ht : (#t : ℝ) ≤ A)
    (E : ι → Finset α) (M : ι → ℝ) (hm : ∀ i, 1 ≤ M i) (he : ∀ i, (#(E i) : ℝ) ≤ M i)
    (fee : ι → ι → ℝ) (hf : ∀ i j, 0 ≤ fee i j)
    (houtside : ∀ i j, x j ∉ E i → Real.log A - Real.log (M i) ≤ fee i j) :
    cost P (Setoid.ker x) ≤ (∑ i, Real.log (2*M i)) + ∑ i, avg P i (fee i) := by
  let c := fun i j => Real.log (2*M i) + fee i j
  have hc : ∑ i, avg P i (c i) = (∑ i, Real.log (2*M i)) + ∑ i, avg P i (fee i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show c i = fun j => Real.log (2*M i) + fee i j from rfl,
      avg_add P i (fun _ => Real.log (2*M i)) (fee i), avg_const]
  rw [← hc]
  apply priced P x c
  intro i
  have hmi : 0 < M i := zero_lt_one.trans_le (hm i)
  let w := fun a => (2*A)⁻¹ + if a ∈ E i then (2*M i)⁻¹ else 0
  refine ⟨t,w,fun j _ => hx j,?_,?_,?_⟩
  · intro a _
    unfold w
    split <;> positivity
  · unfold w
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hl : (#({a ∈ t | a ∈ E i}) : ℝ) ≤ M i := by
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (he i)
      exact fun _ ha' => (mem_filter.mp ha').2
    have hs := add_le_add (mul_le_mul_of_nonneg_right ht (show 0 ≤ (2*A)⁻¹ by positivity))
      (mul_le_mul_of_nonneg_right hl (show 0 ≤ (2*M i)⁻¹ by positivity))
    refine hs.trans (le_of_eq ?_)
    field_simp
    ring
  · intro j _
    change -Real.log (w (x j)) ≤ Real.log (2*M i) + fee i j
    by_cases hb : x j ∈ E i
    · have hg : (2*M i)⁻¹ ≤ w (x j) := by
        unfold w
        rw [ite_eq_left hb]
        exact le_add_of_nonneg_left (by positivity)
      have hl := Real.log_le_log (by positivity) hg
      rw [Real.log_inv] at hl
      linarith [hf i j]
    · have hg : (2*A)⁻¹ ≤ w (x j) := by simp only [w, ite_eq_right hb, add_zero, le_refl]
      have hl := Real.log_le_log (by positivity) hg
      rw [Real.log_inv,Real.log_mul (by norm_num) ha.ne'] at hl
      rw [Real.log_mul (by norm_num) hmi.ne']
      linarith [houtside i j hb]

structure Trial {τ : Type} (T : Finset τ) (D : τ → Setoid ι)
    (x : ι → α) (rate totalFee : ℝ) : Prop where
  data : ∃ (alphabet : Finset α) (A : ℝ) (E : ι → Finset α) (M : ι → ℝ)
      (f : τ → ι → ι → ℝ),
    (∀ i, x i ∈ alphabet) ∧ 0 < A ∧ (#alphabet : ℝ) ≤ A ∧
    (∀ i, 1 ≤ M i) ∧ (∀ i, (#(E i) : ℝ) ≤ M i) ∧
    (∑ i, Real.log (2*M i)) ≤ totalFee ∧
    (∀ t ∈ T, Excludes (D t) (Setoid.ker x) (f t)) ∧
    (∀ t ∈ T, ∀ i j, 0 ≤ f t i j) ∧
    ∀ i j, x j ∉ E i → Real.log A - Real.log (M i) ≤ (∑ t ∈ T, f t i j) * rate

variable {τ : Type} {T : Finset τ} {D : τ → Setoid ι} {x : ι → α} {rate totalFee : ℝ}

theorem Trial.bound (ht : Trial T D x rate totalFee) (hr : 0 ≤ rate) (P : Setoid ι) :
    cost P (Setoid.ker x) ≤ totalFee + (∑ t ∈ T,
      (cost P (D t) - cost (P ⊓ Setoid.ker x) (D t))) * rate := by
  obtain ⟨a,A,E,M,f,hx,ha,hs,hm,he,hc,hf,hpos,hout⟩ := ht.data
  have lower (t : τ) (hst : t ∈ T) :
      ∑ i, avg P i (f t i) ≤ cost P (D t) - cost (P ⊓ Setoid.ker x) (D t) := by
    have hu : Excludes (P ⊓ D t) (Setoid.ker x) (f t) :=
      fun i j => ⟨(hf t hst i j).1,fun k hk => (hf t hst i j).2 k hk.2⟩
    rw [← Info.symmetry]
    exact exclusion inf_le_left hu
  have nonneg (i j : ι) : 0 ≤ (∑ t ∈ T, f t i j) * rate :=
    mul_nonneg (sum_nonneg (fun t hst => hpos t hst i j)) hr
  have h := length_cost P x a hx A ha hs E M hm he (fun i j => (∑ t ∈ T, f t i j) * rate)
    nonneg hout
  refine h.trans (add_le_add hc ?_)
  have heq (i : ι) : avg P i (fun j => (∑ t ∈ T, f t i j) * rate) =
      (∑ t ∈ T, avg P i (f t i)) * rate := by
    rw [avg_mul P i (fun j => ∑ t ∈ T, f t i j),sum_avg_right P i T (fun t => f t i)]
  simp only [heq, ← sum_mul]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_sum lower) hr

variable {n p B J : ℕ} {q : ℕ → ℕ}

def charge (q : ℕ → ℕ) (p B J : ℕ) (i : Fin n) : ℝ :=
  if FewHits q B J p i then (p : ℝ) ^ (911/1000 : ℝ) else (p : ℝ)^2

def priceSum (q : ℕ → ℕ) (n B J p : ℕ) :=
  ∑ i : Fin n, Real.log (2 * charge q p B J i)

def fails (q : ℕ → ℕ) (n B J p : ℕ) :=
  #{i : Fin n | ¬ FewHits q B J p i}

def toll (p B J : ℕ) : ℝ := 1252/1000 * p * Real.log p / (B * (J:ℝ))

theorem toll_nonneg : 0 ≤ toll p B J :=
  div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (by positivity)

theorem charge_bounds (hp : p.Prime) (i : Fin n) :
    1 ≤ charge q p B J i ∧ (#(weak q p B J i) : ℝ) ≤ charge q p B J i ∧
    911/1000*Real.log p ≤ Real.log (charge q p B J i) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold charge
  split
  · rename_i he
    unfold FewHits at he
    rw [Real.log_rpow hp']
    exact ⟨le_trans (le_add_of_nonneg_right (by positivity)) he,
      le_trans (le_add_of_nonneg_left (by norm_num)) he,le_rfl⟩
  · have hle : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have ht : #(weak q p B J i) ≤ p^2 := by
      have hw : #(weak q p B J i) ≤ #(pool p) := card_filter_le _ _
      simpa only [pool,card_product,card_range,sq] using hw
    refine ⟨one_le_pow₀ hle,by exact_mod_cast ht,?_⟩
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_natCast_nonneg p]

theorem saved (hp : p.Prime) (hb : 0 < B) (hj : 0 < J)
    (i : Fin n) {r : ℕ} (hr : 87*B*J ≤ 100*p*r) :
    Real.log ((p:ℝ)^2) - Real.log (charge q p B J i) ≤ r * toll p B J := by
  have hx : 87*(B:ℝ)*J ≤ 100*p*(r:ℝ) := by exact_mod_cast hr
  have hc := (charge_bounds (q := q) (B := B) (J := J) hp i).2.2
  rw [Real.log_pow,Nat.cast_ofNat]
  refine le_trans (b := 1089/1000 * Real.log p) (by linarith only [hc]) ?_
  rw [toll,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hp' := Real.log_natCast_nonneg p
  linarith only [mul_le_mul_of_nonneg_right hx hp',
    show (0:ℝ) ≤ (p:ℝ)*r*Real.log p by positivity]

theorem price_sum (hp : p.Prime) :
    priceSum q n B J p = n * (Real.log 2 + 911/1000 * Real.log p) +
      (fails q n B J p : ℝ) * (1089/1000 * Real.log p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he (i : Fin n) : Real.log (2 * charge q p B J i) =
      Real.log 2 + 911/1000 * Real.log p +
        (if ¬ FewHits q B J p i then 1089/1000 * Real.log p else 0) := by
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le (charge_bounds hp i).1).ne']
    unfold charge
    by_cases hm : FewHits q B J p i
    · simp only [hm, not_true_eq_false, ite_true, ite_false, Real.log_rpow hp', add_zero]
    · simp only [hm, not_false_eq_true, ite_true, ite_false, Real.log_pow,Nat.cast_ofNat]
      ring
  simp only [priceSum,he,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,fails,mul_add]

variable [NeZero n]

theorem trial (h : Valid q) (hp : p.Prime) (hpn : p < n)
    (hb : 0 < B) (hj : 0 < J) :
    Trial (range B) (observation q n J) (state q p) (toll p B J) (priceSum q n B J p) := by
  refine ⟨pool p, (p:ℝ)^2, weak q p B J, charge q p B J,
    hit q p J, ?_,?_,?_,?_,?_,le_rfl,?_,?_,?_⟩
  · intro i
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
  · have := hp.pos
    positivity
  · rw [pool,card_product,card_range,Nat.cast_mul,sq]
  · intro i
    exact (charge_bounds hp i).1
  · intro i
    exact (charge_bounds hp i).2.1
  · exact fun t _ => excluded h hp hpn J t
  · intro t ht i j
    unfold hit
    split <;> norm_num
  · intro i j hout
    have hw : state q p j ∈ pool p :=
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
    have he := not_not.mp (fun hn => hout (mem_filter.mpr ⟨hw,hn⟩))
    rw [hit_eq (p := p) (J := J) i j he.1]
    exact saved hp hb hj i he.2



end

end Bounty.Rate
