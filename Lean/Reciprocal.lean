import FullBand

namespace Bounty.Reciprocal

noncomputable section
open Classical Finset Filter Euler PrimeMass Wide FullBand
open scoped Topology
variable {k m r : ℕ} {p : Nat.Primes}

def eps := ((2:ℝ)^16)⁻¹
def x (m : ℕ) := (m:ℝ)⁻¹
def y (k : ℕ) := ((2:ℝ)^24*k)⁻¹

theorem small_end (hk : 0 < k) (m : ℕ) (hp : (p:ℕ) ≤ lo k) :
    weight (x m) p - weight (y k) p ≤ eps * weight (x m) p := by
  have hp' : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  have hl := (Real.log_le_log hp' (Nat.cast_le.mpr (hp.trans (lo_le k)))).trans
    (Scales.Y_log_le k)
  have hh : Real.log (p:ℕ) * (y k - x m) ≤ eps := by
    refine (mul_le_mul_of_nonneg_left (sub_le_self (y k) (show 0 ≤ x m by unfold x;positivity))
      (Real.log_natCast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hl (by unfold y; positivity : 0 ≤ y k)).trans ?_
    unfold y eps
    have he : 100*(k:ℝ)*((2:ℝ)^24*k)⁻¹ = 100*((2:ℝ)^24)⁻¹ := by field_simp
    rw [he]
    norm_num
  have hc := Real.add_one_le_exp (Real.log (p:ℕ) * (-(y k-x m)))
  have hv : 1 - ((p:ℕ):ℝ)^(-(y k-x m)) ≤ eps := by
    rw [Real.rpow_def_of_pos hp']
    linarith only [hh,hc]
  rw [Cutoff.shift p (x m) (y k)]
  linarith only [mul_le_mul_of_nonneg_right hv (weight_nn (x m) p)]

theorem big_end (hm : 0 < m) (k : ℕ) (hp : lo m < (p:ℕ)) :
    weight (x m) p - weight (y k) p ≤ eps * weight (x m/2) p := by
  have hp' : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  have hlo : 2^(32*m) ≤ (p:ℕ) := by
    refine le_trans ?_ hp.le
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    rw [show 64 = 2^6 from rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32*m+6 ≤ 100*m)
  have hl : 32*(m:ℝ)*Real.log 2 ≤ Real.log (p:ℕ) := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<2^(32*m))
      (show (2:ℝ)^(32*m) ≤ (p:ℕ) by exact_mod_cast hlo)
    rw [Real.log_pow] at hh
    push_cast at hh
    exact hh
  have hx : 0 < x m := by unfold x;positivity
  have hpow : ((p:ℕ):ℝ)^(-(x m-x m/2)) ≤ eps := by
    rw [Real.rpow_def_of_pos hp',← Real.le_log_iff_exp_le (by unfold eps;positivity),
      eps,Real.log_inv,Real.log_pow,Nat.cast_ofNat]
    have hs : 16 * Real.log 2 ≤ Real.log (p:ℕ) * (x m/2) := by
      calc
        _ = 32*(m:ℝ)*Real.log 2 * (x m/2) := by unfold x;field_simp;ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
    linarith only [hs]
  refine (sub_le_self _ (weight_nn _ _)).trans ?_
  rw [Cutoff.shift p (x m/2) (x m),mul_comm]
  exact mul_le_mul_of_nonneg_right hpow (weight_nn _ _)

theorem comparison (hk : 0 < k) (hm : 0 < m) (p : Nat.Primes) :
    weight (x m) p - weight (y k) p ≤
      eps * weight (x m) p + eps * weight (x m/2) p + onSet (prior k m) p := by
  have hx : 0 < x m := by unfold x;positivity
  have he : 0 ≤ eps := by unfold eps; positivity
  have h₁ := mul_nonneg he (weight_nn (x m) p)
  have h₂ := mul_nonneg he (weight_nn (x m/2) p)
  have h₃ := on_nonneg (prior k m) p
  by_cases hl : (p:ℕ) ≤ lo k
  · linarith only [h₃,h₂,small_end hk m hl]
  by_cases hu : (p:ℕ) ≤ lo m
  · have hr := prior_mem.mpr ⟨p.prop,hu,lt_of_not_ge hl⟩
    rw [show onSet (prior k m) p = _ from ite_eq_left hr]
    linarith only [h₁,h₂,weight_nn (y k) p,w_le hx.le p]
  · linarith only [h₃,h₁,big_end (p:=p) hm k (lt_of_not_ge hu)]

theorem bridge (hk : 0 < k) (hm : 0 < m) :
    W (x m) - W (y k) ≤ eps*W (x m) + eps*W (x m/2) + Budget.mass (prior k m) := by
  have hx : 0 < x m := by unfold x;positivity
  have hy : 0 < y k := by unfold y;positivity
  exact hasSum_le (comparison hk hm) ((ws hx).hasSum.sub (ws hy).hasSum)
    ((((ws hx).hasSum.mul_left _).add ((ws (half_pos hx)).hasSum.mul_left _)).add
      (has_on (prior_primes k m)))

def beginAt (r : ℕ) := 2^(21*r)
def endAt (r : ℕ) := 2^(318*r)

theorem begin_pos (r : ℕ) : 0 < beginAt r := by unfold beginAt;positivity
theorem end_pos (r : ℕ) : 0 < endAt r := by unfold endAt;positivity

theorem ordered (r : ℕ) : beginAt r ≤ endAt r :=
  Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 21*r ≤ 318*r)

theorem begin_ge (r : ℕ) : r < beginAt r :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : r ≤ 21*r))

theorem begin_top : Tendsto beginAt atTop atTop :=
  tendsto_atTop_mono (f := fun i => i) (fun i => (begin_ge i).le) tendsto_id

theorem end_top : Tendsto endAt atTop atTop :=
  tendsto_atTop_mono ordered begin_top

theorem x_top : Tendsto (fun r => x (endAt r)) atTop (𝓝[>] (0:ℝ)) := by
  have h : Tendsto (fun r => (endAt r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp end_top
  exact tendsto_nhdsWithin_iff.mpr ⟨h.inv_tendsto_atTop,Eventually.of_forall
    fun r => Set.mem_Ioi.mpr (by have := end_pos r;unfold x;positivity)⟩

theorem y_top : Tendsto (fun r => y (beginAt r)) atTop (𝓝[>] (0:ℝ)) := by
  have h : Tendsto (fun r => (beginAt r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp begin_top
  have h' := h.const_mul_atTop (by norm_num : (0:ℝ) < 2^24)
  exact tendsto_nhdsWithin_iff.mpr ⟨h'.inv_tendsto_atTop,Eventually.of_forall
    fun r => Set.mem_Ioi.mpr (by have := begin_pos r;unfold y;positivity)⟩

theorem half_top : Tendsto (fun r => x (endAt r)/2) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
    fun r => Set.mem_Ioi.mpr (by have := end_pos r;unfold x;positivity)⟩
  simpa using (tendsto_nhdsWithin_iff.mp x_top).1.div_const 2

theorem log_x (r : ℕ) : Real.log (x (endAt r)) = -318*(r:ℝ)*Real.log 2 := by
  rw [x,endAt,Real.log_inv,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  ring

theorem log_y (r : ℕ) : Real.log (y (beginAt r)) = -(24 + 21*(r:ℝ))*Real.log 2 := by
  rw [y,beginAt,Real.log_inv, Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem lower :
    ∀ᶠ r : ℕ in atTop, 296 * (r:ℝ) * Real.log 2 ≤ Budget.mass (prior (beginAt r) (endAt r)) := by
  have ht : Tendsto (fun r : ℕ => (r:ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ) < 2))
  filter_upwards [x_top.eventually w_bound,y_top.eventually w_bound,
    half_top.eventually w_bound,
    ht.eventually (eventually_ge_atTop (10*(totalErr+1)+100*Real.log 2))]
    with r hx hy hz he
  have h := bridge (begin_pos r) (end_pos r)
  have hp : 0 < x (endAt r) := by have := end_pos r;unfold x;positivity
  rw [Real.log_div hp.ne' (by norm_num), log_x] at hz
  rw [log_x] at hx
  rw [log_y] at hy
  unfold eps at h
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  linarith only [h,h2,he,(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).2,
    (abs_le.mp hz).2]

def price (r : ℕ) := 2^(20*r+6)

theorem price_pos (r : ℕ) : 0 < price r := by unfold price;positivity

theorem strict :
    ∀ᶠ r in atTop,
      1 + 1252/1000 * (Real.log (price r+1:ℝ) + Real.log 2 + 2) <
        858/10000 * Budget.mass (prior (beginAt r) (endAt r)) := by
  filter_upwards [lower, eventually_ge_atTop 1000] with r h hr
  have h₁ : (price r:ℝ) + 1 ≤ 2^(20*r+7) := by
    have h₂ : (1:ℝ) ≤ 2^(20*r+6) := one_le_pow₀ (by norm_num)
    rw [price,Nat.cast_pow,Nat.cast_ofNat,show 20*r+7 = 20*r+6+1 by omega,pow_succ _ (20*r+6)]
    linarith
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow] at h₂
  push_cast at h₂
  have hr' : (1000:ℝ) ≤ r := by exact_mod_cast hr
  have h₃ := mul_le_mul_of_nonneg_right hr' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [h,h₂,h₃,Real.log_two_gt_d9]



end

end Bounty.Reciprocal
