import Budget

namespace Bounty.FullBand

noncomputable section
open Classical Finset Info ConvexPrimes Bounty.Cycle Bands Scales PlaneLists Intervals Sizes
  Collisions Rate Tune Wide Budget
variable {q : ℕ → ℕ} {j p K n C : ℕ} {F : Finset ℕ}

theorem lo_le (j : ℕ) : lo j ≤ Y j := Nat.div_le_self _ _

theorem lo_big (hj : 12000 ≤ j) : 2^10000 ≤ lo j := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
  rw [show 64 = 2^6 from rfl,← pow_add]
  unfold Y
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  omega

theorem lo_large (hj : 12000 ≤ j) : 1 < lo j := by
  have hh := lo_big hj
  exact lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by decide)) hh

theorem lo_mono : Monotone lo :=
  fun _ _ h => Nat.div_le_div_right (Y_mono h)

theorem mass_lb (hj : 0 < j) : 1 ≤ 400*(j:ℝ)*Budget.mass (Wide.band j) := by
  have hy : (0:ℝ) < Y j := by exact_mod_cast Nat.zero_lt_of_lt (Y_pos j hj)
  have hh : (#(S j) : ℝ) ≤ Y j * Budget.mass (Wide.band j) := by
    rw [Budget.mass,mul_sum]
    calc
      _ = ∑ _ ∈ S j, (1:ℝ) := by simp
      _ ≤ ∑ p ∈ S j, (Y j : ℝ)*(p:ℝ)⁻¹ := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h,hu,_⟩ := (S_iff _ _).mp hp
        rw [← div_eq_mul_inv]
        exact (one_le_div (by exact_mod_cast h.pos)).mpr (by exact_mod_cast hu)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Wide.sub j) (by intros; positivity)
  have h₁ : (Y j:ℝ) ≤ 400*(j:ℝ)*#(S j) := by exact_mod_cast mass_card hj
  apply le_of_mul_le_mul_left _ hy
  linarith only [h₁,mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 400*j by positivity)]

theorem mass_nn (F : Finset ℕ) : 0 ≤ Budget.mass F := sum_nonneg fun _ _ => by positivity

theorem mass_ub (hj : 0 < j) (hf : F ⊆ Wide.band j)
    (hc : 10^10*j*#F < Y j) :
    10000*Budget.mass F ≤ Budget.mass (Wide.band j) := by
  have hy : (0:ℝ) < Y j := by exact_mod_cast Nat.zero_lt_of_lt (Y_pos j hj)
  have hh : (Y j:ℝ) * Budget.mass F ≤ 64*#F := by
    rw [Budget.mass,mul_sum]
    refine (sum_le_card_nsmul F _ 64 ?_).trans_eq ?_
    · intro p hp
      obtain ⟨h,_,hl⟩ := Wide.mem.mp (hf hp)
      rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast h.pos)]
      have hq : Y j ≤ 64*p := by unfold lo at hl; omega
      exact_mod_cast hq
    · rw [nsmul_eq_mul,mul_comm]
  have he : (10:ℝ)^10*j*#F ≤ Y j := by exact_mod_cast hc.le
  have h₁ := mul_le_mul_of_nonneg_left (mass_lb hj) hy.le
  have h₂ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) j)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Y j * j by positivity)
  linarith only [he,h₁,h₂,hy]

theorem error_sum :
    errors q n (B j) (J j) F =
      ∑ a : Fin n, Budget.mass {p ∈ F | ¬ FewHits q (B j) (J j) p a} := by
  unfold errors Budget.mass fails
  simp only [← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_comm]

theorem error_bound (h : Valid q) (hc : 0 < C) (hcj : C ≤ j) (hC : limit C ≤ j)
    (ht : 12000 ≤ j) (hk : 0 < K) (hk' : K+1 ≤ 2^j)
    (hr : Restriction (j/10) (limit C) (exponent K))
    (hr' : Restriction (10*j) (limit C) (exponent K))
    (hn : start j ≤ n) (hu : n ≤ 2^((Y j)^K))
    (hf : q 0 ≤ n^3) (hd : gap q (n+n) ≤ C*n) :
    10000*errors q n (B j) (J j) (Wide.band j) ≤ 21*n*Budget.mass (Wide.band j) := by
  let M := Budget.mass (Wide.band j)
  have hm : 0 ≤ M := mass_nn _
  have he (a : Fin n) (_ : a ∈ univ) :
      10000 * Budget.mass {p ∈ Wide.band j | ¬ FewHits q (B j) (J j) p a} ≤
      M + if BadOrigin q (B j) C a then 10000*M else 0 := by
    by_cases ha : BadOrigin q (B j) C a
    · rw [ite_eq_left ha]
      refine le_add_of_nonneg_of_le hm (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    · rw [ite_eq_right ha,add_zero]
      exact mass_ub (by omega) (filter_subset _ _)
        (fail_count h hc hcj hC ht hk hk' hr hr' hn hu hf hd a ha)
  rw [error_sum,mul_sum]
  refine (sum_le_sum he).trans ?_
  have hl := bad_origins h hc (B_pos j) hd ((sizes (j := j) (by omega)).2.trans hn)
  have hl' : 1000 * (#{a : Fin n | BadOrigin q (B j) C a}:ℝ) ≤ 2*n := by exact_mod_cast hl
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
    Fintype.card_fin]
  change _ ≤ 21*n*M
  linarith only [mul_le_mul_of_nonneg_right hl' hm]

theorem overhead_bound (hj : 12000 ≤ j) (hc : C ≤ j) :
    10000 * (11*overhead (B j) C / J j) ≤ Budget.mass (Wide.band j) := by
  have h₁ : C ≤ D j := hc.trans (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ 10*j)))
  have hd : (1:ℝ) ≤ D j := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by unfold D; positivity) : 1 ≤ D j)
  have hv : (1:ℝ) ≤ B j := by exact_mod_cast B_pos j
  have hu : (B j:ℝ)^2*C+1 ≤ (B j:ℝ)^2*((C:ℝ)+1) := by nlinarith
  have ha := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at ha
  have hb : Real.log (B j) = D j * Real.log 2 := by
    rw [B,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have ht := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < C+1)
  have hz : overhead (B j) C ≤ 5*D j := by
    unfold overhead
    have hh : (C:ℝ) ≤ D j := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (D j))]
  have herr : (220000000:ℝ)*j ≤ 2^j := by
    have hn : 220000000*j ≤ 2^j := by
      have h := j_dom (j := j-6) (by omega)
      rw [show j = j-6+6 by omega, pow_add]
      omega
    exact_mod_cast hn
  have hJ : (J j:ℝ) = (D j:ℝ) * 2^j := by
    rw [J,D, show 11*j = 10*j+j by omega,pow_add]
    push_cast
    rfl
  have hJ' : 0 < (J j:ℝ) := by exact_mod_cast J_pos j
  have hj' : (0:ℝ) < j := by exact_mod_cast show 0 < j by omega
  rw [← mul_div_assoc,div_le_iff₀ hJ']
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 400*j by positivity)
  have hu' := mul_le_mul_of_nonneg_right (mass_lb (j:=j) (by omega)) hJ'.le
  rw [hJ] at hu' ⊢
  linarith only [hu',mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α:=ℝ) (D j)),
    mul_le_mul_of_nonneg_left hz hj'.le]

variable {k m : ℕ}

def prior (k j : ℕ) := (Ioc (lo k) (lo j)).filter Nat.Prime

theorem prior_mem : p ∈ prior k j ↔ p.Prime ∧ p ≤ lo j ∧ lo k < p := by
  simp only [prior, mem_filter,mem_Ioc]
  tauto

theorem prior_primes (k j : ℕ) : primes (prior k j) := fun _ hp => (prior_mem.mp hp).1

theorem prior_start (k : ℕ) : prior k k = ∅ := by simp [prior]

theorem prior_next (h : k ≤ j) : prior k (j+1) = prior k j ∪ Wide.band j := by
  ext p
  rw [mem_union,prior_mem,prior_mem,Wide.mem]
  have h1 := lo_mono h
  have h2 : lo j ≤ lo (j+1) := lo_mono (Nat.le_succ j)
  by_cases hp : Nat.Prime p
  · simp only [hp,true_and]
    omega
  · simp [hp]

theorem product (k j : ℕ) (hj : 0 < j) : modulus (prior k j) ≤ start j := by
  have hs : prior k j ⊆ Nat.primesLE (Y j) := by
    intro p hp
    obtain ⟨h,hu,_⟩ := prior_mem.mp hp
    exact Nat.mem_primesLE.mpr ⟨hu.trans (lo_le j),h⟩
  have hu := Scales.log_upper hs
  have hl : (4:ℝ) ≤ Y j := by exact_mod_cast (by have := Y_large j hj; omega : 4 ≤ Y j)
  have hp : 0 < (modulus (prior k j):ℝ) := by exact_mod_cast mod_pos (prior_primes k j)
  have hn : 0 < (start j:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (lt_start j)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff hp hn).mp
  unfold start
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  have ha : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (Y j : ℝ))]

theorem rel_log (hj : 12000 ≤ j) (hp : p ∈ Wide.band j) :
    10000 * Real.log 2 ≤ Real.log p := by
  have h : 2^10000 ≤ p := (lo_big hj).trans (Wide.mem.mp hp).2.2.le
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^10000)
    (show (2:ℝ)^10000 ≤ p by exact_mod_cast h)
  rw [Real.log_pow] at hl
  exact_mod_cast hl

variable [NeZero n]

def bank (q : ℕ → ℕ) (n C k j : ℕ) [NeZero n] : ℝ :=
  reserve q n C (prior k j) (lo j) +
  1252/1000 * per (tape q n) (states q n (prior k j)) (J j)

theorem band_bound (h : Valid q) (hc : 0 < C) (hcj : C ≤ j) (hC : limit C ≤ j)
    (ht : 12000 ≤ j) (hk : 0 < K) (hk' : K+1 ≤ 2^j)
    (hr : Restriction (j/10) (limit C) (exponent K))
    (hr' : Restriction (10*j) (limit C) (exponent K))
    (hn : start (j+1) ≤ n) (hu : n ≤ 2^((Y j)^K))
    (hf : q 0 ≤ n^3) (hd : gap q (n+n) ≤ C*n) (hkj : k ≤ j) :
    n * (858/10000) * Budget.mass (Wide.band j) ≤
      bank q n C k j - bank q n C k (j+1) := by
  have hU : lo (j+1) < n :=
    (lo_le _).trans_lt ((lt_start _).trans_le hn)
  have hu' := error_bound h hc hcj hC ht hk hk' hr hr'
    ((start_mono (Nat.le_succ j)).trans hn) hu hf hd
  have hh := interval (s:=prior k j) (F:=Wide.band j) h hc hd (B_pos j) (J_pos j) hU
    (lo_large ht) (lo_mono (Nat.le_succ j)) (prior_primes k j)
    (fun _ hp => (prior_mem.mp hp).2.1)
    (fun p hp => ⟨(Wide.mem.mp hp).1,(Wide.mem.mp hp).2.2,(Wide.mem.mp hp).2.1,
      rel_log ht hp⟩)
    (by rw [← prior_next hkj]; exact (product k _ (by omega)).trans hn)
  rw [← prior_next hkj] at hh
  have htr := transfer h hc hd (B_pos j) (J_pos j) (prior k j) (prior k (j+1))
  have hdv := (predicts (n:=n) h (prior k (j+1))).decrease (J_pos j) (J_pos (j+1)) (J_div j)
  have ho := mul_le_mul_of_nonneg_left (overhead_bound ht hcj) (Nat.cast_nonneg (α:=ℝ) n)
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (mass_nn (Wide.band j))
  rw [div_eq_mul_inv _ (J j:ℝ)] at htr ho
  unfold bank
  linarith only [hu',hh,htr,hdv,ho,h0]

omit [NeZero n] in
theorem enough (hk : 12000 ≤ k) (hc : 0 < C) (hck : C ≤ k) :
    expense C ≤ (lo k:ℝ) * Real.log (lo k) := by
  have hh : 1024*k ≤ lo k := by
    have := Y_large k (by omega)
    unfold lo
    omega
  have h₁ : 16*160000 ≤ (lo k:ℝ) := by exact_mod_cast show 16*160000 ≤ lo k by omega
  have h₂ : (C:ℝ) + 1 ≤ lo k := by exact_mod_cast show C+1 ≤ lo k by omega
  have h₃ : (4:ℝ) ≤ lo k := by linarith
  have h₄ := Real.log_le_log (by norm_num : (0:ℝ) < 4) h₃
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_ofNat] at h₄
  have h₅ : 1 ≤ Real.log (lo k) := by linarith [Real.log_two_gt_d9]
  have ht : ((C:ℝ)+1)*(16*(160000*C)) ≤ (lo k:ℝ)^3 := by
    rw [← mul_assoc 16, pow_succ, sq]
    calc
      _ ≤ (lo k:ℝ) * (lo k * (lo k:ℝ)) :=
        mul_le_mul h₂ (mul_le_mul h₁ (by linarith) (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  have ht' := Real.log_le_log (by positivity) ht
  rw [Real.log_pow,Nat.cast_ofNat] at ht'
  unfold expense
  nlinarith only [h₃,h₅,ht']

theorem begin_bank (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (hk : 12000 ≤ k) (hck : C ≤ k) :
    bank q n C k k ≤ n * (1 + 1252/1000 * (Real.log (C+1:ℝ) + Real.log 2 + 2)) := by
  have h₁ : reserve q n C (prior k k) (lo k) ≤ n := by
    have hx := lo_large hk
    have hl : 0 < Real.log (lo k) := Real.log_pos (by exact_mod_cast hx)
    have hy := Nat.zero_lt_of_lt hx
    rw [reserve,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (enough hk hc hck) (Nat.cast_nonneg (α:=ℝ) n)
    simp only [slack,prior_start,modulus,prod_empty,Nat.cast_one,Real.log_one,
      states,joint,inf_empty,cost,inf_top_eq]
    linarith only [hh]
  have h₂ := (predicts (n:=n) h (prior k k)).decrease
    (by decide : 0 < 1) (J_pos k) (one_dvd _)
  have h₃ := condition (show states q n (prior k k) ≤ ⊤ from le_top) ((tape q n).word 1)
  have h₄ : per (tape q n) (states q n (prior k k)) 1 =
      cost (states q n (prior k k)) ((tape q n).word 1) := by simp [per]
  unfold bank
  linarith only [h₁,h₂,h₃,h₄,letters h hc hd]

theorem end_bank (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (k : ℕ) (hm : 0 < m) (hn : start m ≤ n) :
    0 ≤ bank q n C k m := by
  have he : 0 ≤ slack q n C (prior k m) := sub_nonneg.mpr
    (sharp_lower h _ (prior_primes _ _) hc hd ((product _ _ hm).trans hn))
  exact add_nonneg (div_nonneg he (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)))
    (mul_nonneg (by norm_num) (per_nonneg _ _ _))

omit [NeZero n] in
theorem prior_mass (hk : k ≤ j) :
    Budget.mass (prior k (j+1)) = Budget.mass (prior k j) + Budget.mass (Wide.band j) := by
  rw [prior_next hk]
  refine sum_union ?_
  refine disjoint_left.mpr fun p hp hf => ?_
  exact (not_lt_of_ge (prior_mem.mp hp).2.1) (Wide.mem.mp hf).2.2

theorem estimate (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (hk : 12000 ≤ k) (hck : C ≤ k) (hkm : k ≤ m) (hn : start m ≤ n)
    (hb : ∀ j, k ≤ j → j < m →
      n * (858/10000) * Budget.mass (Wide.band j) ≤ bank q n C k j - bank q n C k (j+1)) :
    858/10000 * Budget.mass (prior k m) ≤
      1 + 1252/1000 * (Real.log (C+1:ℝ) + Real.log 2 + 2) := by
  have hall (r : ℕ) (hr : k ≤ r) (hl : r ≤ m) :
      n * (858/10000) * Budget.mass (prior k r) + bank q n C k r ≤ bank q n C k k := by
    induction r,hr using Nat.le_induction with
    | base => simp [prior_start,Budget.mass]
    | succ j hj ih =>
      rw [prior_mass hj]
      linarith only [ih (by omega),hb j hj hl]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)
  linarith only [hall m hkm le_rfl,end_bank h hc hd k (by omega) hn,
    begin_bank h hc hd hk hck]


end

end Bounty.FullBand
