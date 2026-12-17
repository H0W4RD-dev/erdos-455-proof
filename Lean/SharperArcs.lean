import Quantitative

namespace Bounty.Arcs

noncomputable section
open Set Filter Metric LogEst DirichletCharacter SieveSizes UniformCut
open scoped Topology
open Classical
section
variable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
  {x y δ : ℝ} {K a : ℕ}

theorem sharp_variation (h : Input) (hn : χ ≠ 1)
    (ha : 4096 ≤ a) (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < δ)
    (hsize : allowance δ * (y * 2^small a) ≤ 1) :
    logL χ (pt y) - logL χ (pt x) ≤ 1 := by
  obtain ⟨g,hg⟩ := branch h hn
  have hp := hd.1
  have hx' := hd.2.1
  let W := innerNorm δ * 400 * (2:ℝ)^small a
  have hbase : dist (pt x) 2 ≤ 1 := dist_two hx (by linarith)
  have hsub : ball (pt x) δ ⊆ closedBall (2:ℂ) (1+δ) := by
    intro z hz
    have hu := mem_ball.mp hz
    exact mem_closedBall.mpr (by linarith [dist_triangle z (pt x) 2])
  have ho := hsub.trans (closedBall_subset_ball (by linarith : 1+δ < 9/8))
  have hc (z : ℂ) (hz : z ∈ ball (pt x) δ) : ‖g z‖ ≤ W :=
    control h hn hg ha hm hd (hsub hz)
  have hb := hc (pt x) (mem_ball_self hp)
  have hmap : MapsTo g (ball (pt x) δ) (closedBall (g (pt x)) (2*W)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hc z hz])
  have hm' : pt y ∈ ball (pt x) δ := by
    rw [mem_ball,dist_pt,abs_of_nonneg (by linarith : 0 ≤ y-x)]
    linarith
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hg.diff.mono ho) hmap hm'
  rw [dist_pt,abs_of_nonneg (by linarith : 0 ≤ y-x),dist_eq_norm] at hs
  have hv := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hs)
  rw [Complex.sub_re,hg.val _ (ho hm'),hg.val _ (ho (mem_ball_self hp)),
    sub_sub_sub_cancel_right] at hv
  have hi := innerNorm_ge hd
  have hpos : 0 ≤ allowance δ := by unfold allowance;positivity
  refine hv.trans ?_
  calc
    _ = allowance δ * ((y-x)*2^small a) := by unfold W allowance;ring
    _ ≤ 1 := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sub_le_self y hx) (by positivity)) hpos).trans hsize

open Euler

theorem strong_gain (χ : DirichletCharacter ℂ m) {K a : ℕ} {δ : ℝ} (h : Input) (ha : 4096 ≤ a)
    (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < δ) (hsize : allowance δ * (y * 2^SieveSizes.small a) ≤ 1) :
    W x - W y - (1 + 2*totalErr) ≤ combined χ x y := by
  unfold combined
  have hx' := abs_le.mp (accuracy χ hx)
  have hy' := abs_le.mp (accuracy χ (hx.trans_le hxy))
  by_cases hn : χ = 1
  · have hp := principal (m := m) hx hxy
    rw [← hn] at hp
    linarith
  · have hv := sharp_variation h hn ha hm hd hx.le hxy hy hsize
    linarith

end

open Cutoff Euler

def priceOK (K b : ℕ) : Prop := 2^90*(K+1)^3 < 2^b

theorem priceOK.min {K b : ℕ} (h : priceOK K b) :
    2^20*(K+1) < 2^b :=
  lt_of_le_of_lt (Nat.mul_le_mul (by norm_num : 2^20 ≤ (2:ℕ)^90)
    (Nat.le_self_pow (by decide : 3 ≠ 0) (K+1))) h

theorem priceOK.pay {K b : ℕ} (h : priceOK K b) :
    allowance (radius K) * (y b * 2^b) ≤ 1 := by
  have h₁ : 2^80*((K:ℝ)+1)^3 ≤ R b := by
    unfold R
    exact_mod_cast (Nat.mul_le_mul_right ((K+1)^3) (by norm_num : 2^80 ≤ (2:ℕ)^90)).trans h.le
  have h₂ := pos b
  calc
    _ ≤ R b * (y b * 2^b) :=
      mul_le_mul_of_nonneg_right ((charge K).trans h₁) (mul_nonneg (ypos b).le (by positivity))
    _ = (R b)⁻¹ := by
      change R b * ((R b ^ 3)⁻¹ * R b) = _
      field_simp
    _ ≤ 1 := inv_le_one_of_one_le₀ (ge b)

structure SharpReady (b M : ℕ) (δ : ℝ) : Prop where
  big : 60 ≤ b
  small : y b < δ
  left : (R b)⁻¹ * W (x b) ≤ 1
  right : (R b)⁻¹ * W (x b/2) ≤ 1
  enough : 2*(M:ℝ)+6 ≤ W (x b) - W (y b) - (1 + 2*totalErr)

theorem prepare : ∀ᶠ b : ℕ in atTop, ∀ K M : ℕ,
    priceOK K b → 100*M ≤ b → SharpReady b M (radius K) := by
  have h₁ : ∀ᶠ b : ℕ in atTop, 100*(|totalErr|+1) ≤ (b:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (60:ℕ),h₁,limit_x.eventually w_bound,
    limit_y.eventually w_bound,limit_half.eventually w_bound] with b hb he hx hw hh
  intro K M hhK h
  have h' : 100*(M:ℝ) ≤ (b:ℝ) := by exact_mod_cast h
  have ha : 2*(2*(M:ℝ)+8+1+4*totalErr) ≤ (b:ℝ) := by
    linarith [le_abs_self totalErr,abs_nonneg totalErr,Nat.cast_nonneg (α := ℝ) M]
  have hy : y b < radius K := by
    have he' : 2^20*((K:ℝ)+1) < (2:ℝ)^b := by exact_mod_cast hhK.min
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

open PrimeMass Finset

section

variable {a K : ℕ} {B : ℤ}

theorem bad_small (ha : 1000000 ≤ a) (hk : K ≤ 2^(small a))
    (hB : B ≠ 0) (hh : B.natAbs ≤ 2^(2^(K*a))) : Sieve.total (bad a B) ≤ 1 := by
  let t := Cutoff.lower (small a)
  have hp : 0 < t := by unfold t Cutoff.lower;positivity
  have hc : #(bad a B) ≤ t := by
    refine (bad_card hB hh).trans (Nat.pow_le_pow_right (by decide) ?_)
    have hg := dominates ha
    rw [mul_comm 2,pow_mul,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have ht : (0:ℝ) < t := by positivity
  calc
    Sieve.total (bad a B) ≤ ∑ _ ∈ bad a B, (t:ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp'
      exact inv_anti₀ ht (Nat.cast_le.mpr (mem_filter.mp hp').2.1.le)
    _ = #(bad a B) * (t:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 1 := by rw [← div_eq_mul_inv,div_le_iff₀ ht,one_mul];exact_mod_cast hc

end

theorem mass_bound (h : Input) {a K M : ℕ} (ha : 1000000 ≤ a) (hk : priceOK (K+1) (small a))
    (hr : SharpReady (small a) M (radius (K+1))) : Abundant a M K := by
  have hδ := radius_good (K+1)
  intro B Δ hB hΔ hb hd
  obtain ⟨χ,he⟩ := Symbol.characters Δ hΔ
  have hn := Int.natAbs_pos.mpr hΔ
  let _ : NeZero (8*Δ.natAbs) := ⟨by positivity⟩
  have hg := strong_gain χ h (by omega) (conductor ha hd) hδ (xpos (small a)) (xy _)
    hr.small hk.pay
  have hu := upper_bound B he hr.big
  have hv := bad_small ha (by have := hk.min;omega : K ≤ 2^small a) hB hb
  linarith only [hg,hu,hv,hr.left,hr.right,hr.enough]



end

end Bounty.Arcs
