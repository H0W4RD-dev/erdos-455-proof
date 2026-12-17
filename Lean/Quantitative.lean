import Extend
import QuantScales

/-!
# A uniform finite growth bound

Only the first N+1 values need satisfy the hypotheses. The free positive
power of log log N is deliberately conservative.
-/

namespace Bounty

open Filter ConvexPrimes QuantScales
namespace Quantitative

noncomputable section
open Classical

variable {r n N a₀ : ℕ} {q : ℕ → ℕ}

/-- Pass from a large slope to the ordinate at three times the working length. -/
theorem height (h₀ : Approved a₀) (hr : 1000 ≤ r) (hr' : a₀ ≤ r)
    (hn : onset r ≤ n) (hl : 3*n ≤ N) (h : Valid q) :
    slope r * n^2 < q N := by
  have hn' : 0 < n := lt_of_lt_of_le (by unfold onset Scales.start;positivity) hn
  by_cases hf : q 0 ≤ n^3
  · have hg := gap_big h₀ hr hr' hn h hf
    have hh := (h.secant (n+n) n).1
    calc
      _ = n * (slope r * n) := by ring
      _ < n * gap q (n+n) := Nat.mul_lt_mul_of_pos_left hg hn'
      _ ≤ q (n+n+n) := le_trans (Nat.le_add_left _ _) hh
      _ ≤ q N := h.1.monotone (by omega)
  · have hH : 1000 ≤ rounds r := by unfold rounds;omega
    have hc := (bounds hH (slope_bound hr) ((first_le r).trans hn)).2.1
    calc
      _ ≤ n * n^2 := Nat.mul_le_mul_right _ hc
      _ = n^3 := by ring
      _ < q 0 := lt_of_not_ge hf
      _ ≤ q N := h.1.monotone (Nat.zero_le N)

theorem finite_prefix (h₀ : Approved a₀) (hr : 1000 ≤ r) (hr' : a₀ ≤ r)
    (hn : 3*onset r ≤ N) (h : ValidThrough q N) :
    N^2*2^r < q N := by
  let n := N/3
  have hl : onset r ≤ n := by unfold n; omega
  have he := (big_first r).trans ((first_le r).trans hl)
  have h₁ : 1 ≤ N := by unfold n at he; omega
  have h₂ : N ≤ 4*n := by unfold n at *; omega
  have hh := height h₀ hr hr' hl (by unfold n;omega : 3*n ≤ N) (Extend.valid h h₁)
  rw [Extend.agree le_rfl] at hh
  refine lt_of_le_of_lt ?_ hh
  calc
    _ ≤ (4*n)^2*2^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₂ _)
    _ ≤ slope r*n^2 := by unfold QuantScales.slope;rw [pow_add];ring_nf;omega

open Scales

theorem onset_mono : Monotone onset := by
  intro a b h
  exact start_mono (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5
    (Nat.mul_le_mul_left 198000 h)))

theorem crossing {r₀ : ℕ} (hn : 3*onset r₀ ≤ N) :
    ∃ r ≥ r₀, 3*onset r ≤ N ∧ N < 3*onset (r+1) := by
  have hu : ∃ t, N < 3*onset t := by
    refine ⟨N+1,?_⟩
    have h := (big_first (N+1)).trans (first_le (N+1))
    omega
  have hlt : r₀ < Nat.find hu := by
    by_contra! h
    exact (Nat.find_spec hu).not_ge ((Nat.mul_le_mul_left 3 (onset_mono h)).trans hn)
  let r := Nat.find hu - 1
  refine ⟨r,by unfold r;omega, le_of_not_gt (Nat.find_min hu (by unfold r;omega)),?_⟩
  rw [show r+1 = Nat.find hu by unfold r; omega]
  exact Nat.find_spec hu

theorem log_nonneg (hN : 4 ≤ N) : 1 ≤ Real.log N := by
  have h : (2:ℝ)^2 ≤ N := by exact_mod_cast hN
  have hl := Real.log_le_log (by norm_num) h
  rw [Real.log_pow] at hl
  push_cast at hl
  linarith [Real.log_two_gt_d9]

theorem loglog_bound (hN : 4 ≤ N) {u : ℕ} (hn : N ≤ 3*start u) :
    Real.log (Real.log N) ≤ 2+200*(u:ℝ) := by
  have hs : 0 < (start u:ℝ) := by unfold start;positivity
  have hu : 0 < (Y u:ℝ) := by unfold Y;positivity
  have h₁ : Real.log N ≤ 4 * (Y u:ℝ)^2 := by
    have h := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (show (N:ℝ) ≤ 3*start u by exact_mod_cast hn)
    rw [Real.log_mul (by norm_num) hs.ne', start, Nat.cast_pow, Real.log_pow] at h
    push_cast at h
    have ht : 1 ≤ (Y u:ℝ) := by exact_mod_cast (show 1 ≤ Y u by unfold Y; exact Nat.one_le_pow _ _ (by decide))
    have ht' : 1 ≤ (Y u:ℝ)^2 := one_le_pow₀ ht
    linarith [mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
      (sq_nonneg (Y u:ℝ)), Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h₂ := Real.log_le_log (by linarith [log_nonneg hN]) h₁
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h₂
  have h₃ : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  push_cast at h₂
  linarith [Y_log_le u]

theorem rate (hr : 1000 ≤ r) (hN : 4 ≤ N) (hn : N < 3*onset (r+1)) :
    Real.log (Real.log N) ^ (1/1000000:ℝ) ≤ (2:ℝ)^r := by
  let k := 5*rounds (r+1)
  have hu := loglog_bound (u := 2^k) hN hn.le
  push_cast at hu
  have hb : Real.log (Real.log N) ≤ (2:ℝ)^(1000000*r) := by
    calc
      _ ≤ 2+200*(2:ℝ)^k := hu
      _ ≤ 2^(8+k) := by
        rw [pow_add]
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold k rounds; linarith only [hr])
  refine (Real.rpow_le_rpow (Real.log_nonneg (log_nonneg hN)) hb
    (by norm_num : (0:ℝ) ≤ 1/1000000)).trans ?_
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [show ((1000000*r:ℕ):ℝ)*(1/1000000) = r by push_cast;ring, Real.rpow_natCast]

/-- A uniform strengthening for every finite prefix, in terms of its length only. -/
theorem uniform (h : LogEst.Input) : ∀ᶠ N : ℕ in atTop, ∀ q : ℕ → ℕ,
    ValidThrough q N → (N:ℝ)^2 * Real.log (Real.log N)^(1/1000000:ℝ) < (q N:ℝ) := by
  obtain ⟨a₀,ha⟩ := eventually_atTop.mp (UniformCut.curves h)
  filter_upwards [eventually_ge_atTop (3*onset (a₀+1000)),eventually_ge_atTop (4:ℕ)]
    with N hn hN
  obtain ⟨r,hr,hl,hu⟩ := crossing hn
  intro q hq
  refine (mul_le_mul_of_nonneg_left (rate (by omega) hN hu) (sq_nonneg (N:ℝ))).trans_lt ?_
  exact_mod_cast finite_prefix (show Approved a₀ from ha) (by omega : 1000 ≤ r)
    (by omega) hl hq

end

end Quantitative
end Bounty
