import UniformCut

/-!
# Counting the prime scales quantitatively

The interval of available tests pays more than the entropy budget whenever a slope
multiplier of 2^(r+6) is used past the scale `onset r`.
-/

namespace Bounty

open Finset Filter ConvexPrimes Bounty.Cycle Bands Scales Intervals Sizes
open PlaneLists UniformCut
namespace QuantScales

noncomputable section
open Classical

/-- We spend `rounds r` doublings to rule out the slope bound with multiplier `slope r`. -/
def rounds (r : ℕ) := 198000*r
def slope (r : ℕ) : ℕ := 2^(r+6)
def cap (H : ℕ) : ℕ := 4*2^H
def first (H : ℕ) : ℕ := 2^(4*H)
def onset (r : ℕ) : ℕ := start (2^(5*rounds r))

theorem budget {r : ℕ} (hr : 1000 ≤ r) :
    Bands.allowance (slope r) < (rounds r : ℝ) / 140000 := by
  have hs : slope r + 1 ≤ 2^(r+7) := by
    unfold slope
    rw [pow_succ _ (r+6)]
    have hp : 0 < (2:ℕ)^(r+6) := by positivity
    omega
  have hx : (slope r:ℝ)+1 ≤ 2^(r+7) := by exact_mod_cast hs
  have hl := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at hl
  unfold Bands.allowance rounds
  push_cast at *
  have hr' : (1000:ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (by positivity : (0:ℝ) ≤ r+7)]

theorem slope_bound {r : ℕ} (hr : 1000 ≤ r) : slope r ≤ 2^(rounds r) :=
  Nat.pow_le_pow_right (by decide) (by unfold rounds; omega)

theorem cap_bound (H : ℕ) : exponent (cap H) + 15 ≤ 2^(H+15) := by
  rw [exponent,cap,pow_add]
  have hp : 0 < (2:ℕ)^H := by positivity
  omega

theorem limit_bound {H C : ℕ} (hc : C ≤ 2^H) :
    limit C + 20 ≤ 2^(H+60) := by
  rw [limit,pow_add]
  have hp : 0 < (2:ℕ)^H := by positivity
  omega

variable {H C j r : ℕ}

theorem affordable (hH : 1000 ≤ H) (hc : C ≤ 2^H) :
    10 * UniformCut.price (limit C) (exponent (cap H)) ≤ first H := by
  have ha : 2^90*(exponent (cap H)+15)^3 ≤ (2:ℕ)^(3*H+135) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cap_bound H) 3)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 100*(limit C+20) ≤ 2^(3*H+135) := by
    refine (Nat.mul_le_mul (by decide : 100 ≤ (2:ℕ)^7) (limit_bound hc)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hT : 2^16*2^(3*H+135) ≤ first H := by
    rw [first, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold UniformCut.price
  omega

theorem bounds (hH : 1000 ≤ H) (hc : C ≤ 2^H) (hj : first H ≤ j) :
    1200 ≤ j ∧ C ≤ j ∧ limit C ≤ j ∧ cap H ≤ j := by
  have h₁ : 2^H ≤ j :=
    (Nat.pow_le_pow_right (by decide) (by omega : H ≤ 4*H)).trans hj
  have h₂ := limit_bound hc
  have h₃ : 2^(H+60) ≤ j :=
    (Nat.pow_le_pow_right (by decide) (by omega : H+60 ≤ 4*H)).trans hj
  have h₄ : H*4 < first H := by
    rw [mul_comm]
    exact Nat.lt_two_pow_self
  have h₅ : cap H ≤ first H := by
    rw [cap,first,show (4:ℕ) = 2^2 from rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by norm_num;omega)
  omega

theorem loss_le (hH : 1000 ≤ H) (hC : 0 < C) (hc : C ≤ 2^H) :
    loss C ≤ first H := by
  have h₁ : C+1 ≤ 2^(H+1) := by
    rw [pow_succ]
    omega
  have h₂ : 16*(1600*C) ≤ 2^(15+H) := by
    rw [pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) hc
  have h₃ : (C+1)*(16*(1600*C)) ≤ first H := by
    refine (Nat.mul_le_mul h₁ h₂).trans ?_
    rw [← pow_add, first]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₄ : ((C:ℝ)+1)*(16*(1600*C)) ≤ first H := by exact_mod_cast h₃
  unfold loss
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < ((C:ℝ)+1)*(16*(1600*C)))]

def Approved (a₀ : ℕ) : Prop :=
  ∀ a ≥ a₀, ∀ H K, UniformCut.price H K ≤ a → Restriction a H K

variable {a₀ n : ℕ} {q : ℕ → ℕ}

theorem quota (h₀ : Approved a₀) (hH : 1000 ≤ H) (hC : 0 < C) (hc : C ≤ 2^H)
    (hj : first H ≤ j) (ha : 10*a₀ ≤ j) (hn : start j ≤ n) (hu : n ≤ 2^((Y j)^(cap H)))
    (h : Valid q) (hf : q 0 ≤ n^3) (hd : gap q (n+n) ≤ C*n) [NeZero n] :
    Quota q n (B j) (J j) (S j) := by
  obtain ⟨ht,hc',hL,hk⟩ := bounds hH hc hj
  have hz := close j (by omega)
  have hp := (affordable hH hc).trans hj
  refine quota_of_counts q _ _ (Y j) _ (new_primes _) (fun p hp => (hz p hp).1)
    (fun p hp => (hz p hp).2) (fun p hp => ((S_iff _ p).mp hp).2.1) ?_
  refine count_in_window hC hn hu h hf hd ht hL ?_
  intro o hw
  exact ⟨short h hw ht hc' hL (h₀ (j/10) (by omega) _ _ (by omega)),
    long h hw ht hc' (by unfold cap;positivity) hk hL (h₀ (10*j) (by omega) _ _ (by omega))⟩

theorem big_first (r : ℕ) : 10*r ≤ first (rounds r) := by
  have ht : 4*rounds r < first (rounds r) := Nat.lt_two_pow_self
  unfold rounds at *
  omega

theorem onset_eq (r : ℕ) : onset r = start (2^(rounds r)*first (rounds r)) := by
  rw [onset,first,← pow_add,show rounds r + 4*rounds r = 5*rounds r by omega]

theorem first_le (r : ℕ) : first (rounds r) ≤ onset r := by
  rw [onset_eq]
  let u := 2^rounds r * first (rounds r)
  have hu : first (rounds r) ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
  have hu' : 0 < u := Nat.lt_of_lt_of_le (by unfold first;positivity) hu
  exact hu.trans ((Nat.le_mul_of_pos_left u (by decide : 0 < 65536)).trans
    ((Y_large u hu').trans (lt_start _).le))

theorem gap_big (h₀ : Approved a₀) (hr : 1000 ≤ r) (hr' : a₀ ≤ r)
    (hn : onset r ≤ n) (h : Valid q) (hf : q 0 ≤ n^3) :
    slope r*n < gap q (n+n) := by
  let H := rounds r
  have hH : 1000 ≤ H := by unfold H rounds; omega
  have hc : 0 < slope r := by unfold slope; positivity
  have hd' := slope_bound hr
  have hpos : 0 < n := lt_of_lt_of_le (by unfold onset start;positivity) hn
  let _ : NeZero n := ⟨hpos.ne'⟩
  rw [onset_eq] at hn
  obtain ⟨k,hk,hwin⟩ := window H (first H) n (by unfold first; positivity) hn
  have ha := (Nat.mul_le_mul_left 10 hr').trans ((big_first r).trans hk)
  obtain ⟨h60,hC,_,_⟩ := bounds hH hd' hk
  have hL : loss (slope r) ≤ k := (loss_le hH hc hd').trans (Nat.cast_le.mpr hk)
  by_contra! hd
  have hbudget := bound h hc hd (fun j => S (k+j)) (fun j => Y (k+j)) (fun j => B (k+j))
    (fun j => J (k+j)) (2^H*k-k) (fun j _ => J_pos _) (fun j _ => J_div _)
    (fun j hj => valid_scale (by omega) hC hL (hwin j hj).1)
    (fun j hj => quota h₀ hH hc hd' (hk.trans (Nat.le_add_right k j))
      (ha.trans (Nat.le_add_right k j)) (hwin j hj).1 (hwin j hj).2 h hf hd)
  exact (budget hr).not_ge ((many k H (by omega)).trans hbudget)

end

end QuantScales
end Bounty
