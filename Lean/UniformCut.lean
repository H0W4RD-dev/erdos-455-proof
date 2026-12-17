import Core455

/-!
# Uniform constants for the curve bound

A radius inversely proportional to the input exponent suffices in the three-circles
lemma. Its contribution to the required scale is at most cubic in the exponent.
-/

namespace Bounty

open Filter LogEst SieveSizes Euler Cutoff
namespace UniformCut

noncomputable section
open Classical

def radius (K : ℕ) : ℝ := 1/(2^20*((K:ℝ)+1))

theorem radius_good (K : ℕ) : Suitable K (radius K) := by
  let d := radius K
  have hd : 0 < d := by unfold d radius; positivity
  have hp : d < 1/16 := by
    apply one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<16)
    linarith [Nat.cast_nonneg (α := ℝ) K]
  refine ⟨hd,hp,?_⟩
  have h₁ := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+d)
  have hl : 0 < 1-d := by linarith
  have h₂ := Real.one_sub_inv_le_log_of_pos hl
  have h₃ : (1-d)⁻¹ ≤ 1+2*d := by
    rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith
  have h₄ : 1/17 ≤ Real.log (17/16) := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<17/16) using 1
    norm_num
  have h₅ := Real.log_le_sub_one_of_pos hl
  have hn : 1/17 ≤ Real.log (17/16) - Real.log (1-d) := by linarith
  calc
    _ ≤ 51*d := by
      unfold theta
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hn)]
      linarith [mul_le_mul_of_nonneg_left hn hd.le]
    _ < _ := by
      unfold d radius
      field_simp
      norm_num

theorem charge (K : ℕ) : allowance (radius K) ≤ 2^80*((K:ℝ)+1)^3 := by
  let d := radius K
  have hd : 0 < d := (radius_good K).1
  have he : allowance d = 25600*(d⁻¹)^3 - 22400*(d⁻¹)^2 - 2400*d⁻¹ := by
    unfold allowance innerNorm innerRe
    rw [show 1-d/2-(1-d) = d/2 by ring]
    field_simp
    ring
  calc
    _ ≤ 25600*(d⁻¹)^3 := he.le.trans ((sub_le_self _ (by positivity)).trans
      (sub_le_self _ (by positivity)))
    _ = 25600*(2^20)^3*((K:ℝ)+1)^3 := by
      unfold d radius
      rw [one_div, inv_inv, mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- A single threshold for the zeta estimate works for all conductors and demands. -/
theorem prepared : ∀ᶠ b : ℕ in atTop, ∀ K M : ℕ,
    2^90*(K+1)^3 + 100*M ≤ b → Ready b M (radius K) := by
  have h₁ : ∀ᶠ b : ℕ in atTop, 100*(|totalErr|+1) ≤ (b:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (60:ℕ),h₁,limit_x.eventually w_bound,
    limit_y.eventually w_bound,limit_half.eventually w_bound] with b hb he hx hw hh
  intro K M h
  have h' : 2^90*((K:ℝ)+1)^3 + 100*(M:ℝ) ≤ (b:ℝ) := by exact_mod_cast h
  have ha : 2*(2*(M:ℝ)+8+allowance (radius K)+4*totalErr) ≤ (b:ℝ) := by
    linarith [le_abs_self totalErr, charge K, show 0 ≤ ((K:ℝ)+1)^3 by positivity,
      abs_nonneg totalErr,Nat.cast_nonneg (α := ℝ) M]
  have hy : y b < radius K := by
    have hle : 2^20*(K+1) ≤ b := (Nat.mul_le_mul
      (by norm_num : 2^20 ≤ (2:ℕ)^90) (Nat.le_self_pow (by decide : 3 ≠ 0) (K+1))).trans
      (Nat.le_trans (Nat.le_add_right _ _) h)
    have he' : 2^20*((K:ℝ)+1) < (2:ℝ)^b := by exact_mod_cast hle.trans_lt Nat.lt_two_pow_self
    exact ((le_div_iff₀ (show (0:ℝ) < 2^b by positivity)).mpr (size b)).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) he')
  rw [log_x] at hx
  rw [log_y] at hw
  rw [Real.log_div (xpos b).ne' (by norm_num),log_x] at hh
  have hg : 16000000*(b:ℝ) ≤ R b := by unfold R;exact_mod_cast Scales.j_dom hb
  have hc : (60:ℝ) ≤ b := by exact_mod_cast hb
  have hhi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hlo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have ht := le_abs_self totalErr
  have hn := abs_nonneg totalErr
  refine ⟨hb,hy,?_,?_,?_⟩
  · rw [inv_mul_le_iff₀ (pos b),mul_one]
    linarith [abs_le.mp hx]
  · rw [inv_mul_le_iff₀ (pos b),mul_one]
    linarith [abs_le.mp hh,Real.log_two_lt_d9]
  · linarith [abs_le.mp hx,abs_le.mp hw]

open PrimeMass

theorem abundant (h : Input) {a K M : ℕ} (ha : 1000000 ≤ a) (hk : K ≤ a)
    (hr : Ready (small a) M (radius (K+1))) : Abundant a M K := by
  have hδ := radius_good (K+1)
  intro B Δ hB hΔ hb hd
  obtain ⟨χ,he⟩ := Symbol.characters Δ hΔ
  have hn := Int.natAbs_pos.mpr hΔ
  let _ : NeZero (8*Δ.natAbs) := ⟨by positivity⟩
  have hg := gain χ h (by omega) (conductor ha hd) hδ (xpos (small a)) (xy _)
    hr.small (size _)
  have hu := upper_bound B he hr.big
  have hv := bad_cost ha hk hB hb
  linarith only [hg,hu,hv,hr.left,hr.right,hr.enough]

/-- A sufficient scale for the curve estimate, apart from an absolute constant. -/
def price (H K : ℕ) : ℕ := 2048*(2^90*(K+15)^3+100*(H+20))

theorem curves (h : Input) : ∀ᶠ a : ℕ in atTop, ∀ H K : ℕ,
    price H K ≤ a → PlaneLists.Restriction a H K := by
  filter_upwards [eventually_ge_atTop (1000000:ℕ),small_limit.eventually prepared] with a ha hr
  intro H K hp
  unfold price at hp
  have hx := Nat.le_self_pow (by decide : 3 ≠ 0) (K+15)
  have hk : K+13 ≤ a := by omega
  have hh : H ≤ a := by omega
  have hm : Abundant a (H+20) (K+13) := abundant h ha hk (hr (K+13+1) (H+20)
    (by rw [small,Nat.le_div_iff_mul_le (by decide),mul_comm _ 2048];exact hp))
  exact GraphReduction.restrict (by omega) (by omega) hh
    (Records.thin ha hh (Linked.linked ha (by omega) hh hm))

end

end UniformCut
end Bounty
