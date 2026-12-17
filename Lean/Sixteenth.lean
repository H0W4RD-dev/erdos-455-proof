import Reciprocal

namespace Bounty.Sixteenth

noncomputable section
open Classical Finset Filter ConvexPrimes Scales PlaneLists Intervals SieveSizes
  Reciprocal FullBand Arcs
variable {q : ℕ → ℕ} {j n r a a₀ N : ℕ}

def K (r : ℕ) := 2^(305*r)
def level (r : ℕ) := start (endAt r)

theorem price_small (hr : 1000 ≤ r) : 10^25 * price r ≤ beginAt r := by
  calc
    _ ≤ 2^84 * 2^(20*r+6) := Nat.mul_le_mul_right _ (by norm_num : 10^25 ≤ (2:ℕ)^84)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 84+(20*r+6) ≤ 21*r)

theorem length (hr : 1000 ≤ r) : 16000000 * (21*r) ≤ beginAt r :=
  j_dom (by omega)

theorem height_param (hr : 1000 ≤ r) (ha : beginAt r/10 ≤ a) :
    100*(limit (price r) + 20) ≤ small a := by
  have := price_pos r
  have := price_small hr
  unfold Intervals.limit small
  omega

theorem price_param (hr : 1000 ≤ r) (ha : beginAt r/10 ≤ a) :
    priceOK (exponent (K r)+14) (small a) := by
  have hk : 1 ≤ K r := by unfold K; exact Nat.one_le_pow _ _ (by decide)
  have hl : exponent (K r) + 14 + 1 ≤ 2^12 * K r := by unfold exponent;omega
  unfold priceOK
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 3)) ?_
  rw [K,← pow_add,← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have := length hr
  unfold small
  omega

theorem cap_param (hr : 1000 ≤ r) (hj : beginAt r ≤ j) : K r+1 ≤ 2^j := by
  unfold K
  apply Nat.pow_lt_pow_right (by decide)
  have := length hr
  omega

theorem window (hr : 1000 ≤ r) (hj : beginAt r ≤ j) :
    level (r+1) ≤ 2^((Y j)^K r) := by
  have h : endAt (r+1)*2 ≤ j*K r := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hj)
    rw [endAt,beginAt,K,← pow_succ,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold level start Y
  apply Nat.pow_le_pow_right (by decide)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ h

def Prepared (r : ℕ) : Prop :=
  1000 ≤ r ∧
  1 + 1252/1000 * (Real.log (price r+1:ℝ) + Real.log 2 + 2) <
    858/10000 * Budget.mass (prior (beginAt r) (endAt r)) ∧
  ∀ a ≥ beginAt r / 10, Restriction a (limit (price r)) (exponent (K r))

theorem eventually_ready (h : LogEst.Input) : ∀ᶠ r in atTop, Prepared r := by
  obtain ⟨a₀,ha⟩ := eventually_atTop.mp (StrongCurves.curves h)
  filter_upwards [eventually_ge_atTop (a₀+1000), Reciprocal.strict] with r hr he
  have hr' : 1000 ≤ r := by omega
  refine ⟨hr',he,fun a hl => ?_⟩
  have := length hr'
  exact ha a (by omega) _ _ (price_param hr' hl) (height_param hr' hl)

theorem level_large (r : ℕ) : beginAt r ≤ level r := by
  have hh := Y_large _ (end_pos r)
  exact (ordered r).trans ((show endAt r ≤ Y (endAt r) by omega).trans (lt_start _).le)

theorem gap_big (hp : Prepared r) (hn : level r ≤ n) (hu : n ≤ level (r+1))
    (h : Valid q) (hf : q 0 ≤ n^3) : price r*n < gap q (n+n) := by
  obtain ⟨hr,hstrict,hh⟩ := hp
  have hb := length hr
  have hc := price_pos r
  have hc' := price_small hr
  have hp := (begin_pos r).trans_le ((level_large r).trans hn)
  let _ : NeZero n := ⟨hp.ne'⟩
  by_contra! hd
  refine hstrict.not_ge (estimate h hc hd (by omega) (by omega) (ordered r) hn ?_)
  intro j hj hj'
  have hC : limit (price r) ≤ j := by unfold Intervals.limit;omega
  have h₁ := hh (j/10) (Nat.div_le_div_right hj)
  have h₂ := hh (10*j) (by omega)
  exact band_bound h hc (by omega) hC (by omega) (by unfold K; positivity : 0 < K r)
    (cap_param hr hj) h₁ h₂ ((start_mono hj').trans hn)
    (hu.trans (window hr hj)) hf hd hj

theorem height (hp : Prepared r) (hn : level r ≤ n) (hu : n ≤ level (r+1))
    (hl : 3*n ≤ N) (h : Valid q) : price r*n^2 < q N := by
  have hn' := (begin_pos r).trans_le ((level_large r).trans hn)
  by_cases hf : q 0 ≤ n^3
  · have hg := gap_big hp hn hu h hf
    have hh := (h.secant (n+n) n).1
    calc
      _ = n * (price r * n) := by ring
      _ < n * gap q (n+n) := Nat.mul_lt_mul_of_pos_left hg hn'
      _ ≤ q (n+n+n) := le_trans (Nat.le_add_left _ _) hh
      _ ≤ q N := h.1.monotone (by omega)
  · have h₁ := price_small hp.1
    have h₂ := (level_large r).trans hn
    calc
      _ ≤ n * n^2 := Nat.mul_le_mul_right _ (by omega)
      _ = n^3 := by ring
      _ < q 0 := lt_of_not_ge hf
      _ ≤ q N := h.1.monotone (Nat.zero_le N)

theorem finite_prefix (hp : Prepared r) (hl : 3*level r ≤ N) (hu : N < 3*level (r+1))
    (h : ValidThrough q N) : N^2*2^(20*r) < q N := by
  let n := N/3
  have hn : level r ≤ n := by unfold n;omega
  have he := (length hp.1).trans ((level_large r).trans hn)
  have hr := hp.1
  have h₁ : 1 ≤ N := by unfold n at he; omega
  have h₂ : N ≤ 4*n := by unfold n at *; omega
  have hh := height hp hn (by unfold n;omega) (by unfold n;omega : 3*n ≤ N) (Extend.valid h h₁)
  rw [Extend.agree le_rfl] at hh
  refine lt_of_le_of_lt ?_ hh
  calc
    _ ≤ (4*n)^2*2^(20*r) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ _)
    _ ≤ price r*n^2 := by unfold price;rw [pow_add];ring_nf;omega

theorem level_mono : Monotone level := fun _ _ h =>
  start_mono (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 318 h))

theorem crossing {r₀ : ℕ} (hn : 3*level r₀ ≤ N) :
    ∃ r ≥ r₀, 3*level r ≤ N ∧ N < 3*level (r+1) := by
  have hu : ∃ t, N < 3*level t := by
    refine ⟨N+1,?_⟩
    have h := (begin_ge (N+1)).trans_le (level_large (N+1))
    omega
  have hlt : r₀ < Nat.find hu := by
    by_contra! h
    exact (Nat.find_spec hu).not_ge ((Nat.mul_le_mul_left 3 (level_mono h)).trans hn)
  let r := Nat.find hu - 1
  refine ⟨r,by unfold r;omega, le_of_not_gt (Nat.find_min hu (by unfold r;omega)),?_⟩
  rw [show r+1 = Nat.find hu by unfold r; omega]
  exact Nat.find_spec hu

theorem bound_power (k : ℕ) : 2+200*(2:ℝ)^k ≤ 2^(8+k) := by
  rw [pow_add]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]

theorem rate (hr : 1000 ≤ r) (hN : 4 ≤ N) (hn : N < 3*level (r+1)) :
    factor N ≤ (2:ℝ)^(20*r) := by
  let k := 318*(r+1)
  have hu := Quantitative.loglog_bound (u := 2^k) hN hn.le
  push_cast at hu
  have hb : Real.log (Real.log N) ≤ (2:ℝ)^(320*r) := by
    calc
      _ ≤ 2+200*(2:ℝ)^k := hu
      _ ≤ 2^(8+k) := bound_power k
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold k; linarith only [hr])
  refine (Real.rpow_le_rpow (Real.log_nonneg (Quantitative.log_nonneg hN)) hb
    (by norm_num : (0:ℝ) ≤ 1/16)).trans ?_
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show ((320*r:ℕ):ℝ)*(1/16) = ((20*r:ℕ):ℝ) by push_cast;ring, Real.rpow_natCast]

theorem uniform (h : LogEst.Input) : FiniteEstimate := by
  obtain ⟨r₀,ha⟩ := eventually_atTop.mp (eventually_ready h)
  filter_upwards [eventually_ge_atTop (3*level r₀),eventually_ge_atTop (4:ℕ)]
    with N hn hN
  obtain ⟨r,hr,hl,hu⟩ := crossing hn
  have hp := ha r hr
  intro q hq
  refine (mul_le_mul_of_nonneg_left (rate hp.1 hN hu) (sq_nonneg (N:ℝ))).trans_lt ?_
  exact_mod_cast finite_prefix hp hl hu hq

theorem conclude (h : LogEst.Input) : Bounty.Statement := target_of_finite (uniform h)


end

end Bounty.Sixteenth
