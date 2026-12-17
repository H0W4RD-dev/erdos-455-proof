import Mathlib

namespace Bounty

/-- The affirmative answer to problem 455, with the target written out. -/
abbrev Statement : Prop :=
  True ↔
    ∀ (q : ℕ → ℕ), StrictMono q →
      (∀ n, Nat.Prime (q n) ∧ q (n+2) - q (n+1) ≥ q (n+1) - q n) →
      Filter.Tendsto (fun n => (q n : ℝ) / (n:ℝ)^2) Filter.atTop Filter.atTop

end Bounty

/-!
# Convex prime sequences

The finite estimate implies the pinned proposition. Independently, the proposition
is equivalent to zero asymptotic density of the set of distinct gaps.
-/

namespace Bounty

open Filter Finset

namespace ConvexPrimes

def gap (q : ℕ → ℕ) (i : ℕ) : ℕ := q (i+1) - q i

def Valid (q : ℕ → ℕ) : Prop :=
  StrictMono q ∧ ∀ n, (q n).Prime ∧ gap q n ≤ gap q (n+1)

def ValidThrough (q : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ i < N, q i < q (i+1)) ∧ (∀ i ≤ N, (q i).Prime) ∧
    ∀ i, i + 2 ≤ N → gap q i ≤ gap q (i+1)

noncomputable def factor (n : ℕ) : ℝ := Real.log (Real.log (n : ℝ)) ^ (1/16 : ℝ)

/-- The finite assertion of Theorem 1 in the accompanying manuscript. -/
def FiniteEstimate : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ q : ℕ → ℕ, ValidThrough q N →
    (N : ℝ)^2 * factor N < (q N : ℝ)

theorem factor_tendsto : Tendsto factor atTop atTop := by
  exact (tendsto_rpow_atTop (show (0 : ℝ) < 1/16 by norm_num)).comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem Valid.through {q : ℕ → ℕ} (h : Valid q) (N : ℕ) : ValidThrough q N :=
  ⟨fun i _ => h.1 (Nat.lt_succ_self i), fun i _ => (h.2 i).1, fun i _ => (h.2 i).2⟩

theorem target_of_finite (h : FiniteEstimate) :
    Bounty.Statement := by
  refine ⟨fun _ q hq hcond => ?_, fun _ => True.intro⟩
  apply tendsto_atTop_mono' atTop _ factor_tendsto
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  have hpath : Valid q := ⟨hq, hcond⟩
  have hp : 0 < (n : ℝ)^2 := by positivity
  exact ((le_div_iff₀ hp).2 (by
    rw [mul_comm]
    exact (hn q (hpath.through n)).le))

variable {q : ℕ → ℕ}

theorem Valid.gap_mono (h : Valid q) : Monotone (gap q) :=
  monotone_nat_of_le_succ (fun i => (h.2 i).2)

theorem Valid.gap_pos (h : Valid q) (i : ℕ) : 0 < gap q i :=
  Nat.sub_pos_of_lt (h.1 (Nat.lt_succ_self i))

theorem Valid.step (h : Valid q) (i : ℕ) : q (i+1) = q i + gap q i :=
  (Nat.add_sub_of_le (h.1.monotone (Nat.le_succ i))).symm

theorem Valid.secant (h : Valid q) (i t : ℕ) :
    q i + t * gap q i ≤ q (i+t) ∧ q (i+t) ≤ q i + t * gap q (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ := h.gap_mono (Nat.le_add_right i t)
    have h₂ : gap q (i+t) ≤ gap q (i+t+1) := h.gap_mono (Nat.le_succ (i+t))
    rw [← Nat.add_assoc, h.step (i+t), Nat.succ_mul, Nat.succ_mul]
    constructor
    · omega
    · have := Nat.mul_le_mul_left t h₂
      omega

/-- An integer formulation that avoids division at the index zero. -/
def QuadraticGrowth (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * n^2 ≤ q n

def GapGrowth (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * n ≤ gap q n

theorem limit_iff_quadratic :
    Tendsto (fun n : ℕ => (q n : ℝ) / (n : ℝ)^2) atTop atTop ↔ QuadraticGrowth q := by
  constructor
  · intro ht k
    filter_upwards [ht.eventually (eventually_ge_atTop (k : ℝ)),
      eventually_gt_atTop (0 : ℕ)] with n hn hp
    have hx : (k : ℝ) * (n : ℝ)^2 ≤ q n :=
      (le_div_iff₀ (show (0 : ℝ) < (n : ℝ)^2 by positivity)).mp hn
    exact_mod_cast hx
  · intro h
    apply tendsto_atTop.2
    intro b
    obtain ⟨k,hk⟩ := exists_nat_gt b
    filter_upwards [h k, eventually_gt_atTop (0 : ℕ)] with n hn hp
    refine hk.le.trans ((le_div_iff₀ (show (0 : ℝ) < (n : ℝ)^2 by positivity)).mpr ?_)
    exact_mod_cast hn

theorem Valid.quadratic_iff_gap (h : Valid q) : QuadraticGrowth q ↔ GapGrowth q := by
  constructor
  · intro hq k
    filter_upwards [hq (k+1), eventually_gt_atTop (q 0)] with n hn h0
    have hs := (h.secant 0 n).2
    rw [zero_add] at hs
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) n]
  · intro hd k
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hd (9*k))
    filter_upwards [eventually_ge_atTop (2*m+2)] with n hn
    let t := n / 2
    have ht : m ≤ t := by omega
    have h1 : n ≤ 3*t := by omega
    have h2 : t ≤ n-t := by omega
    have hs := (h.secant t (n-t)).1
    rw [Nat.add_sub_of_le (by omega : t ≤ n)] at hs
    calc
      k * n^2 ≤ k * (3*t)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = t * (9*k*t) := by ring
      _ ≤ (n-t) * gap q t := Nat.mul_le_mul h2 (hm t ht)
      _ ≤ q n := by omega

/- Runs of equal gaps -/

/-- Distinct step sizes among the first n steps. -/
def steps (q : ℕ → ℕ) (n : ℕ) := (range n).image (gap q)

def reps (q : ℕ → ℕ) (n d : ℕ) := #{i ∈ range n | gap q i = d}

theorem Valid.step_bounds (h : Valid q) {n d : ℕ} (hd : d ∈ steps q n) :
    0 < d ∧ d ≤ gap q n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
  exact ⟨h.gap_pos _, h.gap_mono (mem_range.mp hi).le⟩

theorem reps_sum (q : ℕ → ℕ) (n : ℕ) : ∑ d ∈ steps q n, reps q n d = n := by
  unfold reps
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (p := fun i => gap q i ∈ steps q n)
    (s := range n) (fun _ hi => mem_image_of_mem (gap q) hi),
    card_range]

theorem Valid.run (h : Valid q) {n d : ℕ} (hd : 0 < reps q n d) :
    ∃ i : ℕ, ∀ t < reps q n d, q (i+t) = q i + t*d := by
  let s := {i ∈ range n | gap q i = d}
  have hs : s.Nonempty := card_pos.mp hd
  let i := s.min' hs
  let j := s.max' hs
  have hi : gap q i = d := (mem_filter.mp (min'_mem s hs)).2
  have hj : gap q j = d := (mem_filter.mp (max'_mem s hs)).2
  have hz : s ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨s.min'_le _ hx, s.le_max' _ hx⟩
  have hl : reps q n d ≤ j+1-i := (card_le_card hz).trans_eq (Nat.card_Icc _ _)
  refine ⟨i, fun t ht => ?_⟩
  have hgap : gap q (i+t) = d := le_antisymm
    ((h.gap_mono (by omega : i+t ≤ j)).trans_eq hj)
    (hi.symm.trans_le (h.gap_mono (Nat.le_add_right _ _)))
  have hs' := h.secant i t
  rw [hi, hgap] at hs'
  exact le_antisymm hs'.2 hs'.1

/-- Two full periods eliminate even the exceptional term equal to p. -/
theorem Valid.dvd_of_run (h : Valid q) {n d p : ℕ} (hp : p.Prime)
    (hr : 2*p ≤ reps q n d) : p ∣ d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos := hp.pos
  obtain ⟨i,hi⟩ := h.run (show 0 < reps q n d by omega)
  by_contra hnd
  have hd : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hnd
  let a : ZMod p := -(q i : ZMod p) / (d : ZMod p)
  have ha : (q i : ZMod p) + a * d = 0 := by
    unfold a
    rw [div_mul_cancel₀ _ hd, add_neg_cancel]
  have hz (t : ℕ) (ht : t < 2*p) (ht' : (t : ZMod p) = a) : p = q (i+t) := by
    apply (Nat.prime_dvd_prime_iff_eq hp (h.2 (i+t)).1).mp
    rw [hi t (lt_of_lt_of_le ht hr), ← ZMod.natCast_eq_zero_iff]
    push_cast
    exact ht'.symm ▸ ha
  have hlt : a.val < p := a.val_lt
  have h0 := hz a.val (by omega) (ZMod.natCast_zmod_val a)
  have h1 := hz (a.val + p) (by omega) (by simp)
  have he := h.1.injective (h0.symm.trans h1)
  omega

def frequent (q : ℕ → ℕ) (n K : ℕ) := {d ∈ steps q n | 8*K ≤ reps q n d}

theorem Valid.frequent_bound (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    #(frequent q n K) * (K * (K+1)) ≤ gap q n := by
  obtain ⟨p,hp,hp₁,hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul K hk.ne'
  obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.exists_prime_lt_and_le_two_mul (2*K) (by omega)
  have hcop := (Nat.coprime_primes hp hr).mpr (by omega)
  have hpr : 0 < p * r := Nat.mul_pos hp.pos hr.pos
  have dv (d : ℕ) (hd : d ∈ frequent q n K) : p*r ∣ d := by
    have := (mem_filter.mp hd).2
    exact hcop.mul_dvd_of_dvd_of_dvd (h.dvd_of_run hp (n := n) (by omega))
      (h.dvd_of_run hr (n := n) (by omega))
  have hcard : #(frequent q n K) ≤ #(Ioc 0 (gap q n / (p*r))) := by
    refine card_le_card_of_injOn (fun d => d / (p*r)) ?_ ?_
    · intro d hd
      have hb := h.step_bounds (mem_filter.mp hd).1
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb.1 (dv d hd)) hpr,
        Nat.div_le_div_right hb.2⟩
    · intro d hd e he hde
      exact (Nat.div_mul_cancel (dv d hd)).symm.trans
        ((congrArg (· * (p*r)) hde).trans (Nat.div_mul_cancel (dv e he)))
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp₁.le (show K+1 ≤ r by omega))).trans
    ((Nat.le_div_iff_mul_le hpr).mp hcard)

theorem Valid.frequent_telescope (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    #(frequent q n K) + gap q n / (K+1) ≤ gap q n / K := by
  have hs := h.frequent_bound n hk
  rw [← Nat.mul_assoc] at hs
  have hx : #(frequent q n K) * K ≤ gap q n / (K+1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < K+1)).mpr hs
  rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
  have hz := Nat.div_mul_le_self (gap q n) (K+1)
  rw [Nat.mul_succ] at hz
  omega

/-- Keep at most 8K copies of each gap. -/
def capped (q : ℕ → ℕ) (n K : ℕ) := ∑ d ∈ steps q n, min (reps q n d) (8*K)

theorem capped_le (q : ℕ → ℕ) (n K : ℕ) : capped q n K ≤ #(steps q n) * (8*K) := by
  calc
    _ ≤ ∑ _ ∈ steps q n, 8*K := sum_le_sum fun _ _ => min_le_right _ _
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem capped_eq (q : ℕ → ℕ) {n K : ℕ} (hle : n ≤ 8*K) : capped q n K = n := by
  refine Eq.trans (sum_congr rfl ?_) (reps_sum q n)
  intro d _
  apply min_eq_left
  exact (card_filter_le (range n) (fun i => gap q i = d)).trans ((card_range _).le.trans hle)

theorem capped_step (q : ℕ → ℕ) (n K : ℕ) :
    capped q n (K+1) ≤ capped q n K + #(frequent q n K)*8 := by
  calc
    _ ≤ ∑ d ∈ steps q n, (min (reps q n d) (8*K) + if 8*K ≤ reps q n d then 8 else 0) := by
      apply sum_le_sum
      intro d _
      split <;> omega
    _ = _ := by
      unfold capped frequent
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]

/-- The total excess above the cap is bounded independently of the number
of distinct gaps. The floor functions telescope without rounding losses. -/
theorem Valid.cap_tail (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    n ≤ capped q n K + (gap q n / K)*8 := by
  have ha (j : ℕ) : capped q n (K+j) + (gap q n / (K+j))*8 ≤
      capped q n K + (gap q n / K)*8 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc]
      have h₁ := h.frequent_telescope n (show 0 < K+j by omega)
      have h₂ := capped_step q n (K+j)
      omega
  have hz := ha n
  rw [capped_eq q (show n ≤ 8*(K+n) by omega)] at hz
  omega

theorem Valid.counting (h : Valid q) (n : ℕ) {K : ℕ} (hk : 0 < K) :
    n ≤ #(steps q n) * (8*K) + (gap q n / K)*8 :=
  (h.cap_tail n hk).trans (Nat.add_le_add_right (capped_le q n K) _)

/-- The number of distinct steps in a prefix is negligible relative to the next gap. -/
def ThinSteps (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, k * #(steps q n) ≤ gap q n

theorem Valid.gap_iff_thin (h : Valid q) : GapGrowth q ↔ ThinSteps q := by
  constructor
  · intro hg k
    filter_upwards [hg k] with n hn
    have hl : #(steps q n) ≤ n := card_image_le.trans (card_range n).le
    exact (Nat.mul_le_mul_left k hl).trans hn
  · intro ht k
    let K := 16*k+1
    have hk : 0 < K := by omega
    filter_upwards [ht (16*k*K)] with n hn
    have ha := Nat.mul_le_mul_left (2*k) (h.counting n hk)
    have hb : 16*k * (gap q n / K) ≤ gap q n :=
      (Nat.mul_le_mul_right _ (show 16*k ≤ K by omega)).trans (Nat.mul_div_le _ _)
    nlinarith

theorem target_iff_thin :
    (Bounty.Statement) ↔ ∀ q : ℕ → ℕ, Valid q → ThinSteps q := by
  constructor
  · intro hp q hq
    exact hq.gap_iff_thin.mp (hq.quadratic_iff_gap.mp
      (limit_iff_quadratic.mp (hp.mp trivial q hq.1 hq.2)))
  · intro hp
    refine ⟨fun _ q hq hc => ?_, fun _ => trivial⟩
    have hv : Valid q := ⟨hq,hc⟩
    exact limit_iff_quadratic.mpr (hv.quadratic_iff_gap.mpr
      (hv.gap_iff_thin.mpr (hp q hv)))

/- Count the gap set by numerical height, independently of the indexing. -/

open Classical in
noncomputable def below (q : ℕ → ℕ) (D : ℕ) : Finset ℕ :=
  {d ∈ Ioc 0 D | ∃ i, gap q i = d}

theorem mem_below {d D : ℕ} :
    d ∈ below q D ↔ (0 < d ∧ d ≤ D) ∧ ∃ i, gap q i = d := by
  classical
  simp only [below, mem_filter, mem_Ioc]

theorem Valid.subset_below (h : Valid q) (n : ℕ) : steps q n ⊆ below q (gap q n) := by
  intro d hd
  obtain ⟨i,_,hi⟩ := mem_image.mp hd
  exact mem_below.mpr ⟨h.step_bounds hd, i, hi⟩

theorem Valid.index_le (h : Valid q) (n : ℕ) : n ≤ 16 * gap q n := by
  classical
  have hf : #(steps q n) ≤ gap q n := by
    apply (card_le_card (h.subset_below n)).trans
    unfold below
    exact (card_filter_le _ _).trans (by simp)
  have hz := h.counting n (show 0 < 1 by decide)
  rw [Nat.div_one] at hz
  omega

theorem Valid.gap_tendsto (h : Valid q) : Tendsto (gap q) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (16*m)] with n hn
  exact Nat.le_of_mul_le_mul_left (hn.trans (h.index_le n)) (by decide)

/-- The set of realized gap values has asymptotic density zero. -/
def ZeroDensity (q : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ D : ℕ in atTop, k * #(below q D) ≤ D

theorem Valid.gap_iff_density (h : Valid q) : GapGrowth q ↔ ZeroDensity q := by
  constructor
  · intro hg k
    by_cases hk : k = 0
    · simp [hk]
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨M,hM⟩ := eventually_atTop.mp (hg (2*k))
    filter_upwards [eventually_ge_atTop ((M+1)*k)] with D hD
    let n := D/k
    have hn : M+1 ≤ n := (Nat.le_div_iff_mul_le hk').mpr hD
    have hx : D < gap q n := by
      have hm := Nat.mod_lt D hk'
      have he : k*n + D%k = D := Nat.div_add_mod D k
      have hy : k ≤ k*n := by simpa using Nat.mul_le_mul_left k (by omega : 1 ≤ n)
      have hz := hM n (by omega)
      rw [Nat.mul_assoc] at hz
      omega
    have hs : below q D ⊆ steps q n := by
      intro d hd
      obtain ⟨⟨_,hld⟩,i,hi⟩ := mem_below.mp hd
      refine mem_image.mpr ⟨i,mem_range.mpr ?_,hi⟩
      by_contra! hni
      have := h.gap_mono hni
      omega
    have hc : #(below q D) ≤ n :=
      (card_le_card hs).trans (card_image_le.trans (card_range _).le)
    exact (Nat.mul_le_mul_left _ hc).trans (Nat.mul_div_le _ _)
  · intro hd
    refine h.gap_iff_thin.mpr ?_
    intro k
    filter_upwards [h.gap_tendsto.eventually (hd k)] with n hn
    exact (Nat.mul_le_mul_left k (card_le_card (h.subset_below n))).trans hn

theorem target_iff_density :
    (Bounty.Statement) ↔ ∀ q : ℕ → ℕ, Valid q → ZeroDensity q := by
  rw [target_iff_thin]
  exact forall_congr' fun q => forall_congr' fun hv =>
    hv.gap_iff_thin.symm.trans hv.gap_iff_density

theorem density_limit_iff :
    Tendsto (fun D : ℕ => (#(below q D) : ℝ) / D) atTop (nhds 0) ↔ ZeroDensity q := by
  constructor
  · intro h k
    have hk : 0 < (k : ℝ) + 1 := by positivity
    filter_upwards [h.eventually (gt_mem_nhds (one_div_pos.mpr hk)),
      eventually_gt_atTop (0 : ℕ)] with D hD hpos
    have hp : 0 < (D : ℝ) := by positivity
    have hv := (div_lt_div_iff₀ hp hk).mp hD
    have hm : (k : ℝ) * #(below q D) ≤ D := by
      nlinarith [Nat.cast_nonneg (α := ℝ) #(below q D)]
    exact_mod_cast hm
  · intro h
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall fun D => hb.trans_le (by positivity)
    · intro b hb
      obtain ⟨k,hk⟩ := exists_nat_gt (1/b)
      have hk' : 0 < (k : ℝ) := (one_div_pos.mpr hb).trans hk
      have hlt := (div_lt_iff₀ hb).mp hk
      filter_upwards [h k, eventually_gt_atTop (0 : ℕ)] with D hD hp
      have hp' : 0 < (D : ℝ) := by positivity
      apply (div_lt_iff₀ hp').mpr
      apply lt_of_mul_lt_mul_left _ hk'.le
      have hx : (k : ℝ) * #(below q D) ≤ D := by exact_mod_cast hD
      rw [← mul_assoc]
      exact hx.trans_lt (lt_mul_of_one_lt_left hp' hlt)

theorem target_iff_density_limit :
    (Bounty.Statement) ↔ ∀ q : ℕ → ℕ, Valid q →
      Tendsto (fun D : ℕ => (#(below q D) : ℝ) / D) atTop (nhds 0) := by
  rw [target_iff_density]
  exact forall_congr' fun _ => forall_congr' fun _ => density_limit_iff.symm

end ConvexPrimes

end Bounty

/-!
# Finite information inequalities for transported tests

This file works entirely with finite equivalence classes. It needs no
probability library. The main results are `exclusion`, `band` and `telescope`.
-/

namespace Bounty

open Finset
namespace Info

noncomputable section
open Classical

variable {ι : Type} [Fintype ι]

/-- Partitions are equivalence relations, ordered by refinement.
All costs are measured in nats and multiplied by the sample size. -/
def fiber (P : Setoid ι) (i : ι) := univ.filter (P i)

def size (P : Setoid ι) (i : ι) : ℝ := #(fiber P i)

def avg (P : Setoid ι) (i : ι) (f : ι → ℝ) : ℝ :=
  (∑ j ∈ fiber P i, f j) / size P i

def volume (P : Setoid ι) := ∑ i, Real.log (size P i)

def cost (P X : Setoid ι) := volume P - volume (P ⊓ X)

@[simp] theorem mem_fiber {P : Setoid ι} {i j : ι} :
    j ∈ fiber P i ↔ P i j := by simp [fiber]

theorem fiber_eq {P : Setoid ι} {i j : ι} (h : P i j) : fiber P i = fiber P j := by
  ext k
  simp only [mem_fiber]
  exact ⟨fun g => P.iseqv.trans (P.iseqv.symm h) g, P.iseqv.trans h⟩

theorem size_eq {P : Setoid ι} {i j : ι} (h : P i j) : size P i = size P j := by
  unfold size
  rw [fiber_eq h]

theorem size_pos (P : Setoid ι) (i : ι) : 0 < size P i := by
  have h : 0 < #(fiber P i) := card_pos.mpr ⟨i,mem_fiber.mpr (P.iseqv.refl _)⟩
  unfold size
  exact_mod_cast h

theorem size_mono {P Q : Setoid ι} (h : P ≤ Q) (i : ι) : size P i ≤ size Q i := by
  unfold size
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun _ hj => mem_fiber.mpr (Setoid.le_def.mp h (mem_fiber.mp hj))

theorem volume_mono {P Q : Setoid ι} (h : P ≤ Q) : volume P ≤ volume Q :=
  sum_le_sum fun i _ => Real.log_le_log (size_pos _ _) (size_mono h i)

theorem cost_nonneg (P X : Setoid ι) : 0 ≤ cost P X :=
  sub_nonneg.mpr (volume_mono inf_le_left)

theorem cost_eq (P X : Setoid ι) :
    cost P X = ∑ i, Real.log (size P i / size (P ⊓ X) i) := by
  simp only [cost,volume,Real.log_div (size_pos _ _).ne' (size_pos _ _).ne',sum_sub_distrib]

theorem cost_chain (P X Y : Setoid ι) :
    cost P (X ⊓ Y) = cost P X + cost (P ⊓ X) Y := by
  unfold cost
  rw [inf_assoc]
  ring

theorem cost_mono (P : Setoid ι) {X Y : Setoid ι} (h : X ≤ Y) : cost P Y ≤ cost P X :=
  sub_le_sub_left (volume_mono (inf_le_inf_left _ h)) _

theorem swap (P : Setoid ι) (f : ι → ι → ℝ) :
    ∑ i, ∑ j ∈ fiber P i, f i j = ∑ j, ∑ i ∈ fiber P j, f i j := by
  simp only [fiber, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show P j i ↔ P i j from ⟨P.iseqv.symm, P.iseqv.symm⟩]

theorem avg_const (P : Setoid ι) (i : ι) (a : ℝ) : avg P i (fun _ => a) = a := by
  rw [avg, sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (size_pos P i).ne'

theorem avg_mono (P : Setoid ι) (i : ι) {f g : ι → ℝ}
    (h : ∀ j, P i j → f j ≤ g j) : avg P i f ≤ avg P i g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun j hj => h j (mem_fiber.mp hj))) (size_pos P i).le

theorem avg_sub (P : Setoid ι) (i : ι) (f g : ι → ℝ) :
    avg P i (fun j => f j - g j) = avg P i f - avg P i g := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_add (P : Setoid ι) (i : ι) (f g : ι → ℝ) :
    avg P i (fun j => f j + g j) = avg P i f + avg P i g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul (P : Setoid ι) (i : ι) (f : ι → ℝ) (a : ℝ) :
    avg P i (fun j => f j * a) = avg P i f * a := by
  simp only [avg, ← sum_mul]
  ring

theorem sum_avg (P : Setoid ι) (f : ι → ℝ) :
    ∑ i, avg P i f = ∑ i, f i := by
  simp only [avg,sum_div]
  rw [swap P (fun i j => f j / size P i)]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _ ∈ fiber P j, f j / size P j := by
      refine sum_congr rfl fun i hi => ?_
      rw [size_eq (mem_fiber.mp hi)]
    _ = _ := by rw [← sum_div]; exact avg_const P j (f j)

/-- When observation D rules out a candidate, the realized state cannot have
that value. The score may be fractional. -/
def Excludes (D X : Setoid ι) (f : ι → ι → ℝ) : Prop :=
  ∀ i j, f i j ≤ 1 ∧ (∀ k, D i k → X k j → f i j ≤ 0)

theorem class_bound {D X : Setoid ι} {f : ι → ι → ℝ}
    (hf : Excludes D X f) (i j : ι) :
    (∑ k ∈ fiber D i, if X k j then 1 / size (D ⊓ X) k else 0) ≤ 1 - f i j := by
  rw [← sum_filter]
  by_cases he : ∃ k, D i k ∧ X k j
  · obtain ⟨k,hk,hx⟩ := he
    have heq : {l ∈ fiber D i | X l j} = fiber (D ⊓ X) k := by
      ext l
      simp only [mem_filter, mem_fiber]
      exact and_congr
        ⟨fun hl => D.iseqv.trans (D.iseqv.symm hk) hl, D.iseqv.trans hk⟩
        ⟨fun hl => X.iseqv.trans hx (X.iseqv.symm hl),
          fun hl => X.iseqv.trans (X.iseqv.symm hl) hx⟩
    rw [heq]
    calc
      _ = ∑ _ ∈ fiber (D ⊓ X) k, 1 / size (D ⊓ X) k := by
        refine sum_congr rfl fun l hl => ?_
        rw [size_eq (mem_fiber.mp hl)]
      _ = 1 := by rw [← sum_div]; exact avg_const _ _ _
      _ ≤ _ := by linarith [(hf i j).2 k hk hx]
  · have hem : {l ∈ fiber D i | X l j} = ∅ := by
      ext l
      simp only [mem_filter, mem_fiber, notMem_empty, iff_false]
      exact fun h => he ⟨l,h⟩
    rw [hem, sum_empty]
    exact sub_nonneg.mpr (hf i j).1

def ratio (P D X : Setoid ι) (k : ι) :=
  (size D k / size (D ⊓ X) k) / (size P k / size (P ⊓ X) k)

theorem prior_bound {P D X : Setoid ι} (h : D ≤ P) {f : ι → ι → ℝ}
    (hf : Excludes D X f) (i : ι) :
    avg D i (ratio P D X) ≤ 1 - avg P i (f i) := by
  have main (k : ι) (hk : k ∈ fiber D i) :
      ratio P D X k / size D i =
        (∑ j ∈ fiber P i, if X k j then 1 / size (D ⊓ X) k else 0) / size P i := by
    have hd := mem_fiber.mp hk
    have hp := Setoid.le_def.mp h hd
    have he : {j ∈ fiber P i | X k j} = fiber (P ⊓ X) k := by
      rw [fiber_eq hp]
      ext j
      simp only [mem_filter,mem_fiber]
      exact Iff.rfl
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, size_eq hd, size_eq hp]
    change ratio P D X k / size D k = size (P ⊓ X) k * _ / size P k
    unfold ratio
    have h₁ := (size_pos D k).ne'
    have h₂ := (size_pos (P ⊓ X) k).ne'
    have h₃ := (size_pos (D ⊓ X) k).ne'
    have h₄ := (size_pos P k).ne'
    field_simp
  rw [avg, sum_div, sum_congr rfl main, ← sum_div, sum_comm]
  calc
    _ ≤ avg P i (fun j => 1 - f i j) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun j _ => class_bound hf i j)) (size_pos P i).le
    _ = _ := by rw [avg_sub P i (fun _ => 1) (f i), avg_const]

/-- A conditional information bound by an excluded fraction of the prior.
Taking the zero score proves monotonicity under conditioning. -/
theorem exclusion {P D X : Setoid ι} (h : D ≤ P) {f : ι → ι → ℝ}
    (hf : Excludes D X f) :
    ∑ i, avg P i (f i) ≤ cost P X - cost D X := by
  have lower (i : ι) : 1 - ratio P D X i ≤
      Real.log (size P i / size (P ⊓ X) i) - Real.log (size D i / size (D ⊓ X) i) := by
    have hp := div_pos (size_pos P i) (size_pos (P ⊓ X) i)
    have hd := div_pos (size_pos D i) (size_pos (D ⊓ X) i)
    have hl := Real.log_le_sub_one_of_pos (div_pos hd hp)
    rw [Real.log_div hd.ne' hp.ne'] at hl
    unfold ratio
    linarith
  calc
    _ ≤ ∑ i, (1 - avg D i (ratio P D X)) := by
      refine sum_le_sum fun i _ => ?_
      linarith [prior_bound h hf i]
    _ = ∑ i, (1 - ratio P D X i) := by rw [sum_sub_distrib,sum_avg,sum_sub_distrib]
    _ ≤ _ := by
      rw [cost_eq,cost_eq,← sum_sub_distrib]
      exact sum_le_sum fun i _ => lower i

theorem condition {P D : Setoid ι} (h : D ≤ P) (X : Setoid ι) : cost D X ≤ cost P X := by
  have hf : Excludes D X (fun _ _ => 0) :=
    fun _ _ => ⟨zero_le_one,fun _ _ _ => le_rfl⟩
  have hx := exclusion h hf
  simp only [avg_const,sum_const_zero] at hx
  exact sub_nonneg.mp hx

def surprise (P X : Setoid ι) (i : ι) := Real.log (size P i / size (P ⊓ X) i)

variable {α : Type}

theorem mass_fiber (P : Setoid ι) (i : ι) (x : ι → α) (a : α) (w : ℝ) (hw : 0 ≤ w) :
    (∑ j ∈ fiber P i with x j = a, w / size (P ⊓ Setoid.ker x) j) ≤ w := by
  by_cases hn : ∃ k, P i k ∧ x k = a
  · obtain ⟨k,hk,rfl⟩ := hn
    have heq : {j ∈ fiber P i | x j = x k} = fiber (P ⊓ Setoid.ker x) k := by
      ext j
      rw [fiber_eq hk, mem_filter,mem_fiber,mem_fiber,Setoid.inf_iff_and,Setoid.ker_def]
      exact and_congr_right fun _ => eq_comm
    rw [heq]
    calc
      _ = ∑ _ ∈ fiber (P ⊓ Setoid.ker x) k, w / size (P ⊓ Setoid.ker x) k := by
        refine sum_congr rfl fun j hj => ?_
        rw [size_eq (mem_fiber.mp hj)]
      _ ≤ _ := by rw [← sum_div]; exact (avg_const _ _ _).le
  · have he : {j ∈ fiber P i | x j = a} = ∅ := by
      ext j
      simp only [mem_filter,mem_fiber,notMem_empty,iff_false]
      exact fun h => hn ⟨j,h⟩
    rw [he,sum_empty]
    exact hw

theorem kraft (P : Setoid ι) (i : ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, P i j → x j ∈ t) (w : α → ℝ) (hw : ∀ a ∈ t, 0 < w a)
    (hs : ∑ a ∈ t, w a ≤ 1) :
    ∑ j ∈ fiber P i, w (x j) / size (P ⊓ Setoid.ker x) j ≤ 1 := by
  rw [← sum_fiberwise_of_maps_to (s := fiber P i) (t := t) (g := x)
    (fun j hj => hx j (mem_fiber.mp hj))]
  refine le_trans (sum_le_sum ?_) hs
  intro a ha
  refine le_trans ?_ (mass_fiber P i x a (w a) (hw a ha).le)
  refine sum_le_sum fun j hj => ?_
  rw [(mem_filter.mp hj).2]

theorem code (P : Setoid ι) (i : ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, P i j → x j ∈ t) (w : α → ℝ) (hw : ∀ a ∈ t, 0 < w a)
    (hs : ∑ a ∈ t, w a ≤ 1) :
    avg P i (surprise P (Setoid.ker x)) ≤ avg P i (fun j => -Real.log (w (x j))) := by
  let X := Setoid.ker x
  have hk := mul_le_mul_of_nonneg_left (kraft P i x t hx w hw hs) (size_pos P i).le
  rw [mul_one,mul_sum] at hk
  have h₁ : (∑ j ∈ fiber P i, (surprise P X j - -Real.log (w (x j)) + 1)) ≤ size P i := by
    refine le_trans (sum_le_sum ?_) hk
    intro j hj
    have hj' := mem_fiber.mp hj
    have ha := hw (x j) (hx j hj')
    have hb := size_pos (P ⊓ X) j
    have hc := div_pos (size_pos P i) hb
    have hl := Real.log_le_sub_one_of_pos (mul_pos hc ha)
    rw [Real.log_mul hc.ne' ha.ne', div_mul_eq_mul_div] at hl
    unfold surprise
    rw [← size_eq hj']
    change _ ≤ _ * (w _ / size (P ⊓ X) j)
    rw [← mul_div_assoc]
    linarith
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at h₁
  change _ + size P i ≤ size P i at h₁
  exact div_le_div_of_nonneg_right (by change (∑ j ∈ fiber P i, surprise P X j) ≤ _; linarith)
    (size_pos P i).le

theorem priced (P : Setoid ι) (x : ι → α) (fee : ι → ι → ℝ)
    (hc : ∀ i, ∃ (t : Finset α) (w : α → ℝ),
      (∀ j, P i j → x j ∈ t) ∧ (∀ a ∈ t, 0 < w a) ∧ (∑ a ∈ t, w a ≤ 1) ∧
      ∀ j, P i j → -Real.log (w (x j)) ≤ fee i j) :
    cost P (Setoid.ker x) ≤ ∑ i, avg P i (fee i) := by
  rw [show cost P (Setoid.ker x) = ∑ i, surprise P (Setoid.ker x) i from cost_eq _ _,
    ← sum_avg P]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨t,w,hx,hw,hs,hf⟩ := hc i
  exact (code P i x t hx w hw hs).trans (avg_mono P i hf)

theorem table_cost (P : Setoid ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, x j ∈ t) (A : ℝ) (ha : 0 < A) (ht : (#t : ℝ) ≤ A)
    (E : ι → Finset α) (M : ι → ℝ) (hm : ∀ i, 1 ≤ M i) (he : ∀ i, (#(E i) : ℝ) ≤ M i)
    (fee : ι → ι → ℝ) (hf : ∀ i j, 0 ≤ fee i j)
    (houtside : ∀ i j, x j ∉ E i → Real.log A ≤ fee i j) :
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
      have hm' := Real.log_nonneg (hm i)
      rw [Real.log_inv,Real.log_mul (by norm_num) ha.ne'] at hl
      rw [Real.log_mul (by norm_num) hmi.ne']
      linarith [houtside i j hb]

theorem card_cost (P : Setoid ι) (x : ι → α) (t : Finset α)
    (hx : ∀ j, x j ∈ t) (A : ℝ) (ha : 0 < A) (ht : (#t : ℝ) ≤ A) :
    cost P (Setoid.ker x) ≤ Fintype.card ι * Real.log A := by
  have he : cost P (Setoid.ker x) ≤ ∑ i : ι, avg P i (fun _ => Real.log A) := by
    apply priced P x (fun _ _ => Real.log A)
    intro i
    refine ⟨t,(fun _ => A⁻¹),fun j _ => hx j,fun _ _ => inv_pos.mpr ha,?_,?_⟩
    · rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ ha,one_mul]
      exact ht
    · intro j _
      simp
  simpa only [avg_const,sum_const,card_univ,nsmul_eq_mul] using he

theorem shift_volume (e : Equiv.Perm ι) (P : Setoid ι) : volume (P.comap e) = volume P := by
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hz : #(fiber (P.comap e) i) = #(fiber P (e i)) := by
    apply card_equiv e
    intro j
    rw [mem_fiber,mem_fiber]
    exact Iff.rfl
  change Real.log (size (P.comap e) i) = Real.log (size P (e i))
  unfold size
  rw [hz]

theorem shift_cost (e : Equiv.Perm ι) (P X : Setoid ι) :
    cost (P.comap e) (X.comap e) = cost P X := by
  unfold cost
  rw [shift_volume, show P.comap e ⊓ X.comap e = (P ⊓ X).comap e from rfl, shift_volume]

/-- Transport a partition through a shift using a short auxiliary record R. -/
def Travels (e : Equiv.Perm ι) (R P : Setoid ι) := P ⊓ R = P.comap e ⊓ R

theorem transport_one {e : Equiv.Perm ι} {R P : Setoid ι} (h : Travels e R P)
    (V : Setoid ι) :
    cost P (R ⊓ V.comap e) ≤ cost ⊤ R + cost P V ∧
    cost P V ≤ cost ⊤ R + cost P (R ⊓ V.comap e) := by
  rw [cost_chain,h]
  have a := condition (show P ≤ ⊤ from le_top) R
  have b := condition (show P.comap e ⊓ R ≤ P.comap e from inf_le_left) (V.comap e)
  rw [shift_cost] at b
  have c := cost_mono (P.comap e) (show R ⊓ V.comap e ≤ V.comap e from inf_le_right)
  rw [shift_cost,cost_chain] at c
  have d := condition (show P.comap e ≤ ⊤ from le_top) R
  constructor <;> linarith [cost_nonneg P R]

theorem transport {e : Equiv.Perm ι} {R P Q : Setoid ι} (h : Travels e R P)
    (g : Travels e R Q) (V : Setoid ι) :
    cost P (R ⊓ V.comap e) - cost Q (R ⊓ V.comap e) ≤
      cost P V - cost Q V + 2 * cost ⊤ R := by
  linarith [(transport_one h V).1, (transport_one g V).2]

theorem symmetry (P X D : Setoid ι) :
    cost P X - cost (P ⊓ D) X = cost P D - cost (P ⊓ X) D := by
  have hz := cost_chain P X D
  rw [inf_comm X D,cost_chain] at hz
  linarith

theorem sum_avg_right (P : Setoid ι) (i : ι) {τ : Type} (T : Finset τ) (f : τ → ι → ℝ) :
    avg P i (fun j => ∑ t ∈ T, f t j) = ∑ t ∈ T, avg P i (f t) := by
  simp only [avg]
  rw [sum_comm,sum_div]

/-- A family of tests in a common band. The fee is in nats per successful
test, with the sampling probability already included. -/
structure Test {τ : Type} (T : Finset τ) (D : τ → Setoid ι)
    (x : ι → α) (rate charge : ℝ) : Prop where
  data : ∃ (alphabet : Finset α) (A : ℝ) (E : ι → Finset α) (M : ι → ℝ)
      (f : τ → ι → ι → ℝ),
    (∀ i, x i ∈ alphabet) ∧ 0 < A ∧ (#alphabet : ℝ) ≤ A ∧
    (∀ i, 1 ≤ M i) ∧ (∀ i, (#(E i) : ℝ) ≤ M i) ∧
    (∑ i, Real.log (2*M i)) ≤ charge ∧
    (∀ t ∈ T, Excludes (D t) (Setoid.ker x) (f t)) ∧
    (∀ t ∈ T, ∀ i j, 0 ≤ f t i j) ∧
    ∀ i j, x j ∉ E i → Real.log A ≤ (∑ t ∈ T, f t i j) * rate

variable {τ : Type} {T : Finset τ} {D : τ → Setoid ι} {x : ι → α} {rate charge : ℝ}

theorem Test.bound (ht : Test T D x rate charge) (hr : 0 ≤ rate) (P : Setoid ι) :
    cost P (Setoid.ker x) ≤ charge + (∑ t ∈ T,
      (cost P (D t) - cost (P ⊓ Setoid.ker x) (D t))) * rate := by
  obtain ⟨a,A,E,M,f,hx,ha,hs,hm,he,hc,hf,hpos,hout⟩ := ht.data
  have lower (t : τ) (hst : t ∈ T) :
      ∑ i, avg P i (f t i) ≤ cost P (D t) - cost (P ⊓ Setoid.ker x) (D t) := by
    have hu : Excludes (P ⊓ D t) (Setoid.ker x) (f t) :=
      fun i j => ⟨(hf t hst i j).1,fun k hk => (hf t hst i j).2 k hk.2⟩
    rw [← symmetry]
    exact exclusion inf_le_left hu
  have nonneg (i j : ι) : 0 ≤ (∑ t ∈ T, f t i j) * rate :=
    mul_nonneg (sum_nonneg (fun t hst => hpos t hst i j)) hr
  have h := table_cost P x a hx A ha hs E M hm he (fun i j => (∑ t ∈ T, f t i j) * rate)
    nonneg hout
  refine h.trans (add_le_add hc ?_)
  have heq (i : ι) : avg P i (fun j => (∑ t ∈ T, f t i j) * rate) =
      (∑ t ∈ T, avg P i (f t i)) * rate := by
    rw [avg_mul P i (fun j => ∑ t ∈ T, f t i j),sum_avg_right P i T (fun t => f t i)]
  simp only [heq, ← sum_mul]
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_right (sum_le_sum lower) hr

def joint {κ : Type} (s : Finset κ) (u : κ → ι → α) : Setoid ι :=
  s.inf (fun p => Setoid.ker (u p))

omit [Fintype ι] in
theorem joint_iff {κ : Type} {s : Finset κ} {u : κ → ι → α} {i j : ι} :
    joint s u i j ↔ ∀ p ∈ s, u p i = u p j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [joint,inf_empty]
    exact ⟨fun _ _ h => False.elim (notMem_empty _ h),fun _ => trivial⟩
  | @insert p s hp ih =>
    rw [joint,inf_insert,Setoid.inf_iff_and,Setoid.ker_def]
    exact (and_congr_right (fun _ => ih)).trans (forall_mem_insert p s (fun r => u r i = u r j)).symm

theorem joined_bound {κ : Type} (s : Finset κ) (u : κ → ι → α) (pay : κ → ℝ)
    (ht : ∀ p ∈ s, Test T D (u p) rate (pay p)) (hr : 0 ≤ rate) (P : Setoid ι) :
    cost P (joint s u) ≤ (∑ p ∈ s, pay p) +
      (∑ t ∈ T, (cost P (D t) - cost (P ⊓ joint s u) (D t))) * rate := by
  induction s using Finset.induction_on generalizing P with
  | empty => simp [joint,cost]
  | @insert p s hp ih =>
    have hh := (ht p (mem_insert_self _ _)).bound hr P
    have hs := ih (fun q hq => ht q (mem_insert_of_mem hq)) (P ⊓ Setoid.ker (u p))
    rw [show joint (insert p s) u = Setoid.ker (u p) ⊓ joint s u from inf_insert,
      cost_chain, ← inf_assoc, sum_insert hp]
    simp only [sum_sub_distrib] at hh hs ⊢
    linarith

/-- Per-band bound after transporting all the tests to the same word.
The variable Q records all previous labels together with the current ones. -/
theorem transported_bound {κ : Type} (s : Finset κ) (u : κ → ι → α) (pay : κ → ℝ)
    (P Q V : Setoid ι) (hq : Q = P ⊓ joint s u)
    (e : τ → Equiv.Perm ι) (R : τ → Setoid ι)
    (ht : ∀ p ∈ s, Test T (fun t => R t ⊓ V.comap (e t)) (u p) rate (pay p))
    (hr : 0 ≤ rate) (hs : ∀ t ∈ T, Travels (e t) (R t) P ∧ Travels (e t) (R t) Q)
    (a : ℝ) (ha : ∀ t ∈ T, cost ⊤ (R t) ≤ a) :
    volume P - volume Q ≤ (∑ p ∈ s, pay p) +
      (cost P V - cost Q V + 2*a) * (#T * rate) := by
  have h := joined_bound s u pay ht hr P
  unfold cost at h
  rw [← hq] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [← mul_assoc, mul_comm _ (#T : ℝ)]
  apply mul_le_mul_of_nonneg_right _ hr
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht' => ?_
  exact (transport (hs t ht').1 (hs t ht').2 V).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha t ht') (by norm_num)))

/-- A cyclic word system. State P need only be recoverable forwards if the
initial state and the letters so far are known. -/
structure Tape (ι : Type) where
  move : ℕ → Equiv.Perm ι
  word : ℕ → Setoid ι
  empty : word 0 = ⊤
  append : ∀ m n, word (m+n) = word m ⊓ (word n).comap (move m)

def Predicts (W : Tape ι) (P : Setoid ι) : Prop :=
  ∀ m, P ⊓ W.word m ≤ P.comap (W.move m)

def per (W : Tape ι) (P : Setoid ι) (n : ℕ) := cost P (W.word n) / n

theorem Predicts.subadd {W : Tape ι} {P : Setoid ι} (hp : Predicts W P) (m n : ℕ) :
    cost P (W.word (m+n)) ≤ cost P (W.word m) + cost P (W.word n) := by
  rw [W.append,cost_chain]
  have h := condition (hp m) ((W.word n).comap (W.move m))
  rw [shift_cost] at h
  exact add_le_add le_rfl h

theorem Predicts.mult {W : Tape ι} {P : Setoid ι} (hp : Predicts W P) (k n : ℕ) :
    cost P (W.word (n*k)) ≤ k * cost P (W.word n) := by
  induction k with
  | zero => simp [W.empty,cost]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul]
    exact (hp.subadd (n*k) n).trans (add_le_add ih le_rfl)

theorem Predicts.decrease {W : Tape ι} {P : Setoid ι} (hp : Predicts W P)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n) : per W P n ≤ per W P m := by
  obtain ⟨k,rfl⟩ := hd
  unfold per
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (hp.mult k m) (by positivity)).trans_eq (by ring)

theorem per_nonneg (W : Tape ι) (P : Setoid ι) (m : ℕ) : 0 ≤ per W P m :=
  div_nonneg (cost_nonneg _ _) (by positivity)

/-- The sum of information losses per letter is paid for by a single letter.
No stationarity approximation is involved. -/
theorem telescope (W : Tape ι) (Z : ℕ → Setoid ι) (J : ℕ → ℕ) (g : ℕ → ℝ) (n : ℕ)
    (hp : ∀ j ≤ n, Predicts W (Z j)) (hj : ∀ j ≤ n, 0 < J j)
    (hd : ∀ j < n, J j ∣ J (j+1))
    (hg : ∀ j < n, g j ≤ per W (Z j) (J j) - per W (Z (j+1)) (J j)) :
    ∑ j ∈ range n, g j ≤ cost ⊤ (W.word 1) := by
  have hv (r : ℕ) (hr : r ≤ n) :
      ∑ j ∈ range r, g j + per W (Z r) (J r) ≤ per W (Z 0) (J 0) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]
      have h₁ := hg r hr
      have h₂ := (hp (r+1) hr).decrease (hj r (by omega)) (hj (r+1) hr) (hd r hr)
      linarith [ih (by omega)]
  have h₁ := (hp 0 (by omega)).decrease (by decide : 0 < 1) (hj 0 (by omega)) (one_dvd _)
  have h₂ := condition (show Z 0 ≤ ⊤ from le_top) (W.word 1)
  have h₃ : per W (Z 0) 1 = cost (Z 0) (W.word 1) := by simp [per]
  linarith [hv n le_rfl,per_nonneg W (Z n) (J n)]

/-- Normalize a band by its word length. -/
theorem band {κ : Type} (s : Finset κ) (u : κ → ι → α) (pay : κ → ℝ)
    (P Q : Setoid ι) (hq : Q = P ⊓ joint s u) (W : Tape ι) (J : ℕ) (hj : 0 < J)
    (e : τ → Equiv.Perm ι) (R : τ → Setoid ι)
    (ht : ∀ p ∈ s, Test T (fun t => R t ⊓ (W.word J).comap (e t)) (u p) rate (pay p))
    (hr : 0 ≤ rate) (hs : ∀ t ∈ T, Travels (e t) (R t) P ∧ Travels (e t) (R t) Q)
    (a : ℝ) (ha : ∀ t ∈ T, cost ⊤ (R t) ≤ a)
    (g : ℝ) (hb : 0 < #T * rate)
    (hl : (∑ p ∈ s, pay p) + (g * J + 2*a) * (#T * rate) ≤ volume P - volume Q) :
    g ≤ per W P J - per W Q J := by
  have hu := transported_bound s u pay P Q (W.word J) hq e R ht hr hs a ha
  have hle := le_of_mul_le_mul_right (le_of_add_le_add_left (hl.trans hu)) hb
  unfold per
  rw [← sub_div,le_div_iff₀ (by positivity)]
  exact le_of_add_le_add_right hle

theorem cost_of_atom_bound {P : Setoid ι} (A B : ℝ) (hA : 0 < A)
    (hB : 0 < B)
    (good : Finset ι) (hgood : ∀ i : ι, (#{j ∈ good | P i j} : ℝ) ≤ B)
    (hsmall : A ≤ Fintype.card ι) :
    (#good : ℝ) * Real.log (A / B) - Fintype.card ι ≤ cost ⊤ P := by
  have hf (i : ι) : size ⊤ i = Fintype.card ι := by
    simp [size, fiber, show (⊤ : Setoid ι) i = (fun _ => True) from rfl]
  have hk : ∑ i ∈ good, size P i ≤ Fintype.card ι * B := by
    have he : ∑ i ∈ good, size P i = ∑ i, ∑ j ∈ fiber P i, if j ∈ good then (1:ℝ) else 0 := by
      rw [swap P (fun _ j => if j ∈ good then (1:ℝ) else 0)]
      simp only [sum_const,nsmul_eq_mul,mul_ite,mul_one,mul_zero,← sum_filter,
        filter_mem_eq_inter, univ_inter, size]
    rw [he,← card_univ,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ (fun i _ => ?_)
    rw [sum_boole]
    have eq : {j ∈ fiber P i | j ∈ good} = {j ∈ good | P i j} := by
      ext
      simp [and_comm]
    rw [eq]
    exact hgood _
  have hx (i : ι) : Real.log (A / B) - size P i / B ≤
      Real.log (size ⊤ i / size (⊤ ⊓ P) i) := by
    rw [top_inf_eq, hf, Real.log_div hA.ne' hB.ne',
      Real.log_div (hA.trans_le hsmall).ne' (size_pos _ _).ne']
    have hh := Real.log_le_sub_one_of_pos (div_pos (size_pos P i) hB)
    rw [Real.log_div (size_pos _ _).ne' hB.ne'] at hh
    linarith [Real.log_le_log hA hsmall]
  rw [cost_eq]
  calc
    _ ≤ ∑ i ∈ good, (Real.log (A / B) - size P i / B) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div]
      exact sub_le_sub_left ((div_le_iff₀ hB).mpr hk) _
    _ ≤ ∑ i ∈ good, Real.log (size ⊤ i / size (⊤ ⊓ P) i) := sum_le_sum fun i _ => hx i
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ _
      exact Real.log_nonneg ((one_le_div (size_pos _ _)).mpr (size_mono inf_le_left i))

theorem cost_pair (P : Setoid ι) {β : Type} (x : ι → α) (y : ι → β) :
    cost P (Setoid.ker (fun i => (x i, y i))) ≤
      cost P (Setoid.ker x) + cost P (Setoid.ker y) := by
  have h : Setoid.ker (fun i => (x i, y i)) = Setoid.ker x ⊓ Setoid.ker y := by
    apply Setoid.ext
    intro i j
    change ((x i, y i) = (x j, y j)) ↔ (x i = x j ∧ y i = y j)
    rw [Prod.mk.injEq]
  rw [h,cost_chain]
  exact add_le_add le_rfl (condition inf_le_left _)

/-- The elementary maximum-entropy estimate for nonnegative integers. -/
theorem cost_nat (P : Setoid ι) (x : ι → ℕ) (M : ℝ) (hm : 0 < M)
    (hx : (∑ i, (x i : ℝ)) ≤ Fintype.card ι * M) :
    cost P (Setoid.ker x) ≤ Fintype.card ι * (Real.log (M+1) + 1) := by
  let r := M / (M+1)
  have hr : 0 < r := div_pos hm (by positivity)
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < M+1)).mpr (by linarith)
  let w : ℕ → ℝ := fun d => r^d * (1-r)
  have hs (m : ℕ) : ∑ d ∈ range m, w d ≤ 1 := by
    have h := geom_sum_mul r m
    unfold w
    rw [← sum_mul]
    nlinarith [pow_nonneg hr.le m]
  obtain ⟨m,hm'⟩ := (Set.finite_range x).bddAbove
  have hz : 1-r = (M+1)⁻¹ := by
    unfold r
    field_simp
    ring
  have hl : -Real.log r ≤ 1/M := by
    rw [← Real.log_inv, show r⁻¹ = 1 + 1/M by unfold r; field_simp]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/M)]
  have ht : cost P (Setoid.ker x) ≤
      ∑ i, avg P i (fun j => Real.log (M+1) + (x j : ℝ) / M) := by
    apply priced P x (fun _ j => Real.log (M+1) + (x j : ℝ) / M)
    intro i
    refine ⟨range (m+1),w,?_,?_,hs _,?_⟩
    · intro j _
      exact mem_range.mpr (Nat.lt_succ_of_le (hm' (Set.mem_range_self j)))
    · intro a _
      exact mul_pos (pow_pos hr _) (sub_pos.mpr hr')
    · intro j _
      unfold w
      rw [Real.log_mul (pow_pos hr _).ne' (sub_pos.mpr hr').ne',Real.log_pow,hz,Real.log_inv]
      have hz' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (x j))
      rw [← mul_div_assoc, mul_one] at hz'
      linarith
  rw [sum_avg,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_div] at ht
  rw [mul_add,mul_one]
  exact ht.trans (add_le_add le_rfl ((div_le_iff₀ hm).mpr hx))

end

end Info
end Bounty

/-!
# The prime sequence on a finite cycle

We mark the one edge where the interval starts over. All conditional
information inequalities then apply to exact permutations of the sample.
The gap and value records account for the wrap by two fixed translations.
The count of equal gaps feeds the entropy lower bound via the Chinese
remainder theorem.
-/

namespace Bounty

open Finset Info ConvexPrimes
namespace Cycle

noncomputable section
open Classical

variable {n : ℕ} [NeZero n] {q : ℕ → ℕ}

/-- The central n origins, sampled cyclically. -/
def shift (n : ℕ) [NeZero n] (t : ℕ) : Equiv.Perm (Fin n) := Equiv.addRight (Fin.ofNat n t)

theorem shift_val (t : ℕ) (i : Fin n) : (shift n t i).val = (i.val+t)%n := by
  change (i + (Fin.ofNat n t)).val = _
  rw [Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]

@[simp] theorem shift_zero (i : Fin n) : shift n 0 i = i := by
  apply Fin.ext
  rw [shift_val,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]

theorem shift_add (m t : ℕ) (i : Fin n) : shift n (m+t) i = shift n t (shift n m i) := by
  apply Fin.ext
  rw [shift_val,shift_val,shift_val,Nat.mod_add_mod,Nat.add_assoc]

def index (i : Fin n) := n + i.val
def v (q : ℕ → ℕ) (i : Fin n) := gap q (index i)
def y (q : ℕ → ℕ) (i : Fin n) := q (index i)
def curv (q : ℕ → ℕ) (i : Fin n) := gap q (index i + 1) - gap q (index i)
def wrap (i : Fin n) := if i.val+1 = n then 1 else 0
def letter (q : ℕ → ℕ) (i : Fin n) := (curv q i, wrap i)

def word (q : ℕ → ℕ) (n : ℕ) [NeZero n] (m : ℕ) : Setoid (Fin n) :=
  joint (range m) (fun t i => letter q (shift n t i))

theorem word_iff {m : ℕ} {i j : Fin n} :
    word q n m i j ↔ ∀ t < m, letter q (shift n t i) = letter q (shift n t j) := by
  rw [word,joint_iff]
  simp only [mem_range]

def tape (q : ℕ → ℕ) (n : ℕ) [NeZero n] : Tape (Fin n) where
  move := shift n
  word := word q n
  empty := by simp [word,joint]
  append := by
    intro m k
    apply Setoid.ext
    intro i j
    change word q n (m+k) i j ↔ word q n m i j ∧ word q n k (shift n m i) (shift n m j)
    rw [word_iff,word_iff,word_iff]
    constructor
    · intro h
      exact ⟨fun t ht => h t (by omega),fun t ht => by
        simpa only [shift_add m] using h (m+t) (by omega)⟩
    · rintro ⟨hl,hr⟩ t ht
      by_cases h : t < m
      · exact hl t h
      · rw [show t = m + (t-m) by omega,shift_add,shift_add]
        exact hr _ (by omega)

theorem tape_one (q : ℕ → ℕ) (n : ℕ) [NeZero n] :
    (tape q n).word 1 = Setoid.ker (letter q) := by
  apply Setoid.ext
  intro i j
  change word q n 1 i j ↔ letter q i = letter q j
  rw [word_iff]
  simp

theorem evolves (h : Valid q) (i : Fin n) :
    (v q (shift n 1 i) : ℤ) = v q i + (curv q i : ℤ) -
      (wrap i : ℤ) * ((gap q (n+n) : ℤ) - gap q n) ∧
    (y q (shift n 1 i) : ℤ) = y q i + (v q i : ℤ) -
      (wrap i : ℤ) * ((q (n+n) : ℤ) - q n) := by
  have ha : (gap q (index i) : ℤ) + curv q i = gap q (index i+1) := by
    unfold curv
    rw [Int.natCast_sub (h.2 _).2]
    ring
  have hb : (q (index i) : ℤ) + gap q (index i) = q (index i+1) := by
    rw [h.step, Nat.cast_add]
  unfold y v
  rw [ha,hb]
  unfold index wrap
  rw [shift_val, Nat.add_assoc n i.val 1]
  split
  · next he => rw [he,Nat.mod_self]; simp
  · next he => rw [Nat.mod_eq_of_lt (by omega : i.val+1 < n)]; simp

def acc (f : Fin n → ℕ) (t : ℕ) (i : Fin n) := ∑ r ∈ range t, f (shift n r i)
def twice (f : Fin n → ℕ) (t : ℕ) (i : Fin n) := ∑ r ∈ range t, acc f r i
def recd (q : ℕ → ℕ) (t : ℕ) (i : Fin n) :=
  ((acc (curv q) t i,acc wrap t i),(twice (curv q) t i,twice wrap t i))

@[instance_reducible] def record (q : ℕ → ℕ) (n : ℕ) [NeZero n] (t : ℕ) := Setoid.ker (recd q t (n := n))

theorem word_record (q : ℕ → ℕ) (n : ℕ) [NeZero n] (t : ℕ) :
    (tape q n).word t ≤ record q n t := by
  apply Setoid.le_def.mpr
  intro i j h
  have hw := word_iff.mp h
  have hacc (m : ℕ) (hm : m ≤ t) :
      acc (curv q) m i = acc (curv q) m j ∧ acc wrap m i = acc wrap m j := by
    constructor
    · exact sum_congr rfl fun k hk => congrArg Prod.fst (hw k ((mem_range.mp hk).trans_le hm))
    · exact sum_congr rfl fun k hk => congrArg Prod.snd (hw k ((mem_range.mp hk).trans_le hm))
  change recd q t i = recd q t j
  refine Prod.ext (Prod.ext (hacc t le_rfl).1 (hacc t le_rfl).2) (Prod.ext ?_ ?_)
  · exact sum_congr rfl fun k hk => (hacc k (mem_range.mp hk).le).1
  · exact sum_congr rfl fun k hk => (hacc k (mem_range.mp hk).le).2

def jumpV (q : ℕ → ℕ) (n : ℕ) := (gap q (n+n) : ℤ) - gap q n
def jumpY (q : ℕ → ℕ) (n : ℕ) := (q (n+n) : ℤ) - q n

theorem affine (h : Valid q) (t : ℕ) (i : Fin n) :
    (v q (shift n t i) : ℤ) = v q i + (acc (curv q) t i : ℤ) -
      (acc wrap t i : ℤ) * jumpV q n ∧
    (y q (shift n t i) : ℤ) = y q i + (t : ℤ)*v q i + twice (curv q) t i -
      (acc wrap t i : ℤ) * jumpY q n - (twice wrap t i : ℤ)*jumpV q n := by
  induction t with
  | zero => simp [acc,twice]
  | succ t ih =>
    rw [shift_add, (evolves h _).1,(evolves h _).2,ih.2,ih.1]
    have hu (f : Fin n → ℕ) : acc f (t+1) i = acc f t i + f (shift n t i) :=
      sum_range_succ _ _
    have hv (f : Fin n → ℕ) : twice f (t+1) i = twice f t i + acc f t i :=
      sum_range_succ _ _
    rw [hu,hu,hv,hv]
    unfold jumpV jumpY
    push_cast
    constructor <;> ring

theorem difference (h : Valid q) (p t : ℕ) {i j : Fin n} (hr : record q n t i j) :
    (v q (shift n t j) : ZMod p) - v q (shift n t i) = (v q j : ZMod p) - v q i ∧
    (y q (shift n t j) : ZMod p) - y q (shift n t i) =
      (y q j : ZMod p) - y q i + (t : ZMod p) * ((v q j : ZMod p) - v q i) := by
  change recd q t i = recd q t j at hr
  simp only [recd,Prod.mk.injEq] at hr
  have hs : (v q (shift n t j) : ℤ) - v q (shift n t i) = (v q j : ℤ) - v q i := by
    rw [(affine h t i).1,(affine h t j).1,hr.1.1,hr.1.2]
    ring
  have hu : (y q (shift n t j) : ℤ) - y q (shift n t i) =
      (y q j : ℤ) - y q i + (t : ℤ) * ((v q j : ℤ) - v q i) := by
    rw [(affine h t i).2,(affine h t j).2,hr.2.1,hr.1.2,hr.2.2]
    ring
  constructor
  · simpa using congrArg (fun z : ℤ => (z : ZMod p)) hs
  · simpa using congrArg (fun z : ℤ => (z : ZMod p)) hu

def state (q : ℕ → ℕ) (p : ℕ) (i : Fin n) := (v q i % p, y q i % p)

def states (q : ℕ → ℕ) (n : ℕ) [NeZero n] (s : Finset ℕ) : Setoid (Fin n) :=
  joint s (state q)

omit [NeZero n] in
theorem state_iff {p : ℕ} {i j : Fin n} :
    state q p i = state q p j ↔
      (v q i : ZMod p) = v q j ∧ (y q i : ZMod p) = y q j := by
  simp only [state,Prod.mk.injEq,ZMod.natCast_eq_natCast_iff]
  exact Iff.rfl

theorem shifted_state (h : Valid q) (p t : ℕ) {i j : Fin n} (hr : record q n t i j) :
    state q p i = state q p j ↔ state q p (shift n t i) = state q p (shift n t j) := by
  rw [state_iff,state_iff]
  have hd := difference h p t hr
  constructor
  · rintro ⟨hv,hy⟩
    rw [hv,hy,sub_self,sub_self,mul_zero,add_zero] at hd
    exact ⟨(sub_eq_zero.mp hd.1).symm,(sub_eq_zero.mp hd.2).symm⟩
  · rintro ⟨hv,hy⟩
    rw [hv,hy,sub_self,sub_self] at hd
    have he := sub_eq_zero.mp hd.1.symm
    rw [he,sub_self,mul_zero,add_zero] at hd
    exact ⟨he.symm,(sub_eq_zero.mp hd.2.symm).symm⟩

theorem travels (h : Valid q) (s : Finset ℕ) (t : ℕ) :
    Travels (shift n t) (record q n t) (states q n s) := by
  apply Setoid.ext
  intro i j
  change (states q n s i j ∧ record q n t i j) ↔
    (states q n s (shift n t i) (shift n t j) ∧ record q n t i j)
  unfold states
  rw [joint_iff,joint_iff]
  exact and_congr_left fun hr => forall_congr' fun p => forall_congr' fun _ =>
    shifted_state h p t hr

theorem predicts (h : Valid q) (s : Finset ℕ) :
    Predicts (tape q n) (states q n s) := by
  intro m
  have tr := travels (n := n) h s m
  exact le_trans (inf_le_inf_left _ (word_record q n m)) (tr.trans_le inf_le_left)

theorem join_states (q : ℕ → ℕ) (n : ℕ) [NeZero n] (s r : Finset ℕ) :
    states q n (s ∪ r) = states q n s ⊓ joint r (state q) := by
  unfold states joint
  rw [inf_union]

def observation (q : ℕ → ℕ) (n : ℕ) [NeZero n] (J t : ℕ) : Setoid (Fin n) :=
  record q n t ⊓ ((tape q n).word J).comap (shift n t)

/-- Counterfactual translation of the ordinate after a candidate changes
both the starting gap and the starting value. -/
def Reject (q : ℕ → ℕ) (p J t : ℕ) (i : Fin n) (z : ℕ × ℕ) : Prop :=
  ∃ a < J, (y q (shift n (t+a) i) : ZMod p) +
    ((z.2 : ZMod p) - y q i) + ((t+a : ℕ) : ZMod p) * ((z.1 : ZMod p) - v q i) = 0

def hit (q : ℕ → ℕ) (p J t : ℕ) (i j : Fin n) : ℝ :=
  if Reject q p J t i (state q p j) then 1 else 0

theorem excluded (h : Valid q) {p : ℕ} (hp : p.Prime) (hpn : p < n) (J t : ℕ) :
    Excludes (observation q n J t) (Setoid.ker (state q p)) (hit q p J t) := by
  intro i j
  unfold hit
  split
  case isFalse =>
    exact ⟨zero_le_one, fun _ _ _ => le_rfl⟩
  case isTrue hbad =>
    refine ⟨le_rfl, fun k hk hkj => False.elim ?_⟩
    obtain ⟨a,ha,hz⟩ := hbad
    change state q p k = state q p j at hkj
    rw [← hkj] at hz
    simp only [state,ZMod.natCast_mod] at hz
    have ht := difference h p t (i := i) (j := k) hk.1
    have hw : word q n J (shift n t i) (shift n t k) := hk.2
    have hs : word q n a (shift n t i) (shift n t k) :=
      word_iff.mpr fun r hr => word_iff.mp hw r (hr.trans ha)
    have hu := (difference h p a (Setoid.le_def.mp (word_record q n a) hs)).2
    rw [ht.2,ht.1,← shift_add,← shift_add] at hu
    have hzero : (y q (shift n (t+a) k) : ZMod p) = 0 := by
      push_cast at hz
      linear_combination hu + hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have he := (Nat.prime_dvd_prime_iff_eq hp (h.2 (index (shift n (t+a) k))).1).mp hd
    have hi : n ≤ index (shift n (t+a) k) := Nat.le_add_right _ _
    have hl : index (shift n (t+a) k) ≤ q (index (shift n (t+a) k)) := h.1.id_le _
    omega

omit [NeZero n] in
theorem curv_cost (h : Valid q) {C : ℕ} (hd : gap q (n+n) ≤ C*n) :
    ∑ i : Fin n, curv q i ≤ n*C := by
  have hm : Monotone (fun k => gap q (n+k)) :=
    h.gap_mono.comp (fun _ _ h' => Nat.add_le_add_left h' _)
  have he := Fin.sum_univ_eq_sum_range (fun i => gap q (n+i+1) - gap q (n+i)) n
  simp only [Nat.add_assoc] at he
  unfold curv index
  simp only [Nat.add_assoc]
  rw [he, sum_range_tsub hm]
  rw [Nat.mul_comm]
  exact (Nat.sub_le _ _).trans hd

theorem wrap_cost (n : ℕ) {C : ℕ} (hc : 0 < C) :
    ∑ i : Fin n, wrap i ≤ n*C := by
  calc
    _ ≤ ∑ _ : Fin n, C := by
      apply sum_le_sum
      intro i _
      unfold wrap
      split <;> omega
    _ = _ := by simp

omit [NeZero n] in
theorem cast_cost (f : Fin n → ℕ) (M : ℕ) (hm : 0 < M) (hf : ∑ i, f i ≤ n*M) :
    cost ⊤ (Setoid.ker f) ≤ (n : ℝ) * (Real.log (M+1 : ℝ) + 1) := by
  have h := cost_nat ⊤ f M (by positivity) (by
    rw [Fintype.card_fin]
    exact_mod_cast hf)
  rwa [Fintype.card_fin] at h

theorem letter_cost (h : Valid q) {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) :
    cost ⊤ ((tape q n).word 1) ≤ (n : ℝ) * (2*(Real.log (C+1 : ℝ)+1)) := by
  rw [tape_one]
  refine (cost_pair ⊤ (curv q) wrap).trans ?_
  have h₁ := cast_cost _ C hc (curv_cost h hd)
  have h₂ := cast_cost _ C hc (wrap_cost n hc)
  linarith

theorem accum_total (f : Fin n → ℕ) (t : ℕ) :
    ∑ i, acc f t i = t * ∑ i, f i := by
  unfold acc
  rw [sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_range, smul_eq_mul]

theorem records_one (f : Fin n → ℕ) {B C t : ℕ} (ht : t < B) (hc : 0 < C)
    (hf : ∑ i, f i ≤ n*C) :
    cost ⊤ (Setoid.ker (acc f t)) ≤ (n : ℝ) * (Real.log ((B:ℝ)^2*C+1)+1) ∧
    cost ⊤ (Setoid.ker (twice f t)) ≤ (n : ℝ) * (Real.log ((B:ℝ)^2*C+1)+1) := by
  have hb : 0 < B := by omega
  have hu (m : ℕ) (hm : m ≤ B) : ∑ i, acc f m i ≤ B * (n*C) := by
    rw [accum_total]
    exact Nat.mul_le_mul hm hf
  have he : B * (B * (n*C)) = n * (B^2 * C) := by ring
  have hl : ∑ i, acc f t i ≤ n * (B^2*C) := by
    rw [← he]
    exact (hu t ht.le).trans (Nat.le_mul_of_pos_left _ hb)
  have hh : ∑ i, twice f t i ≤ n * (B^2*C) := by
    unfold twice
    rw [sum_comm,← he]
    refine (sum_le_card_nsmul (range t) _ (B * (n*C))
      (fun m hm => hu m ((mem_range.mp hm).trans ht).le)).trans ?_
    rw [card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ht.le
  have hM : 0 < B^2*C := by positivity
  have h₁ := cast_cost _ _ hM hl
  have h₂ := cast_cost _ _ hM hh
  push_cast at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem record_cost (h : Valid q) {B C t : ℕ} (ht : t < B) (hc : 0 < C)
    (hd : gap q (n+n) ≤ C*n) :
    cost ⊤ (record q n t) ≤ (n : ℝ) * (4*(Real.log ((B:ℝ)^2*C+1)+1)) := by
  have h₁ := records_one _ ht hc (curv_cost h hd)
  have h₂ := records_one _ ht hc (wrap_cost n hc)
  let u := fun i : Fin n => (acc (curv q) t i,acc wrap t i)
  let w := fun i : Fin n => (twice (curv q) t i,twice wrap t i)
  refine (cost_pair ⊤ u w).trans ?_
  have ha : cost ⊤ (Setoid.ker u) ≤ _ := (cost_pair ⊤ (acc (curv q) t) (acc wrap t)).trans
    (add_le_add h₁.1 h₂.1)
  have hb : cost ⊤ (Setoid.ker w) ≤ _ := (cost_pair ⊤ (twice (curv q) t) (twice wrap t)).trans
    (add_le_add h₁.2 h₂.2)
  linarith

def modulus (s : Finset ℕ) := ∏ p ∈ s, p

def primes (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p

theorem mod_pos {s : Finset ℕ} (hs : primes s) : 0 < modulus s :=
  prod_pos (fun p hp => (hs p hp).pos)

theorem crt {a b : ℕ} (s : Finset ℕ) (hs : primes s) :
    a ≡ b [MOD modulus s] ↔ ∀ p ∈ s, a ≡ b [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp [modulus,Nat.ModEq,Nat.mod_one]
  | @insert p t hp ih =>
    have ht : primes t := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : Nat.Coprime p (modulus t) :=
      Nat.Coprime.prod_right (fun r hr => (Nat.coprime_primes
        (hs p (mem_insert_self _ _)) (ht r hr)).mpr (by rintro rfl; contradiction))
    rw [show modulus (insert p t) = p * modulus t from prod_insert hp,
      ← Nat.modEq_and_modEq_iff_modEq_mul hcop,ih ht,forall_mem_insert]

theorem state_mod (s : Finset ℕ) (hs : primes s) {i j : Fin n} :
    states q n s i j ↔ v q i ≡ v q j [MOD modulus s] ∧
      y q i ≡ y q j [MOD modulus s] := by
  rw [states,joint_iff,crt _ hs,crt _ hs]
  simp only [state, Prod.mk.injEq,Nat.ModEq,forall_and]

theorem states_cost (s : Finset ℕ) (hs : primes s) :
    cost ⊤ (states q n s) ≤ (n : ℝ) * (2 * Real.log (modulus s)) := by
  have heq : states q n s = Setoid.ker (state q (modulus s)) := by
    apply Setoid.ext
    intro i j
    rw [state_mod s hs]
    change _ ↔ state q (modulus s) i = state q (modulus s) j
    simp only [state,Prod.mk.injEq,Nat.ModEq]
  rw [heq]
  let t := range (modulus s) ×ˢ range (modulus s)
  have hm := mod_pos hs
  have ha (i : Fin n) : state q (modulus s) i ∈ t := by
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hm)⟩
  have hb : (#t : ℝ) ≤ (modulus s : ℝ)^2 := by simp [t,sq]
  have hh := card_cost ⊤ _ t ha _ (by positivity : (0:ℝ) < (modulus s : ℝ)^2) hb
  rw [Fintype.card_fin,Real.log_pow,Nat.cast_ofNat] at hh
  exact hh

omit [NeZero n] in
theorem card_steps (I : Finset (Fin n)) (q : ℕ → ℕ) (d : ℕ) :
    #{i ∈ I | v q i = d} ≤ reps q (n+n) d := by
  refine card_le_card_of_injOn index ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left i.isLt n),(mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact Fin.ext (Nat.add_left_cancel hij)

def kept (q : ℕ → ℕ) (n K : ℕ) : Finset (Fin n) := {i : Fin n | reps q (n+n) (v q i) ≤ 16*K}

omit [NeZero n] in
theorem kept_card (h : Valid q) {K : ℕ} (hk : 0 < K) :
    n ≤ #(kept q n K) + (gap q (n+n) / K)*16 := by
  let s := steps q (n+n)
  let I : Finset (Fin n) := {i : Fin n | ¬ reps q (n+n) (v q i) ≤ 16*K}
  have hmap (i : Fin n) (_hi : i ∈ I) : v q i ∈ s :=
    mem_image.mpr ⟨index i,mem_range.mpr (Nat.add_lt_add_left i.isLt n),rfl⟩
  have heq : ∑ d ∈ s, #{i ∈ I | v q i = d} = #I := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hmap]
  have hl (d : ℕ) (_hd : d ∈ s) :
      #{i ∈ I | v q i = d} + 2 * min (reps q (n+n) d) (8*K) ≤ 2 * reps q (n+n) d := by
    by_cases hd : reps q (n+n) d ≤ 16*K
    · have he : {i ∈ I | v q i = d} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hm,hi⟩ := mem_filter.mp hi
        exact (mem_filter.mp hm).2 (by rwa [hi])
      rw [he,card_empty]
      omega
    · have := card_steps I q d
      omega
  have hu := sum_le_sum hl
  rw [sum_add_distrib, heq, ← mul_sum, ← mul_sum, show s = steps q (n+n) from rfl,
    reps_sum] at hu
  change #I + 2*capped q (n+n) K ≤ _ at hu
  have hc : #(kept q n K) + #I = n := by
    simpa only [Fintype.card_fin,card_univ,kept,I] using
      (card_filter_add_card_filter_not (s := univ) (fun i : Fin n =>
        reps q (n+n) (v q i) ≤ 16*K))
  have ht := h.cap_tail (n+n) hk
  omega

theorem kept_fiber (q : ℕ → ℕ) (n K d : ℕ) :
    #{i ∈ kept q n K | v q i = d} ≤ 16*K := by
  by_cases h : {i ∈ kept q n K | v q i = d}.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hm,hi⟩ := mem_filter.mp hi
    exact (card_steps _ _ _).trans (by rw [← hi]; exact (mem_filter.mp hm).2)
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem kept_atom (h : Valid q) (s : Finset ℕ) (hs : primes s)
    (K C : ℕ) (hd : gap q (n+n) ≤ C*n) (i : Fin n) :
    #{j ∈ kept q n K | states q n s i j} ≤ (C*n/modulus s+1) * (16*K) := by
  let I : Finset (Fin n) := {j ∈ kept q n K | states q n s i j}
  let r := C*n/modulus s+1
  let x := fun j : Fin n => v q j / modulus s
  have hmap (j : Fin n) (_hj : j ∈ I) : x j ∈ range r := by
    have hv : v q j ≤ C*n :=
      (h.gap_mono (Nat.add_le_add_left j.isLt.le n)).trans hd
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hv))
  have he : ∑ a ∈ range r, #{j ∈ I | x j = a} = #I := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hmap]
  have hb (a : ℕ) (_ha : a ∈ range r) : #{j ∈ I | x j = a} ≤ 16*K := by
    refine le_trans (card_le_card ?_) (kept_fiber q n K (v q i % modulus s + modulus s * a))
    intro j hj
    obtain ⟨hij,hj⟩ := mem_filter.mp hj
    obtain ⟨hj',hr⟩ := mem_filter.mp hij
    have hm : v q i % modulus s = v q j % modulus s := ((state_mod s hs).mp hr).1
    exact mem_filter.mpr ⟨hj',by rw [hm,← hj]; exact (Nat.mod_add_div _ _).symm⟩
  rw [show {j ∈ kept q n K | states q n s i j} = I from rfl,← he]
  simpa only [card_range,smul_eq_mul] using sum_le_card_nsmul (range r) _ _ hb

def loss (C : ℕ) : ℝ := Real.log (((C:ℝ)+1)*(16*(1600*C))) + 1

theorem low_cost (h : Valid q) (s : Finset ℕ) (hs : primes s)
    {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) (hm : modulus s ≤ n) :
    (n:ℝ) * (99/100 * Real.log (modulus s) - loss C) ≤ cost ⊤ (states q n s) := by
  let K := 1600*C
  let g := kept q n K
  have hp : 0 < n := NeZero.pos n
  have hk : 0 < K := by unfold K; omega
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hP : 0 < (modulus s : ℝ) := by exact_mod_cast mod_pos hs
  have hgc : (99/100:ℝ) * n ≤ #g := by
    have h₁ : n ≤ #g + gap q (n+n) / K * 16 := kept_card h hk
    have h₂ := (Nat.div_mul_le_self (gap q (n+n)) K).trans hd
    have h₃ : gap q (n+n) / K * 1600 ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ hc
      rw [Nat.mul_assoc, Nat.mul_comm n]
      exact h₂
    have h₄ : 99*n ≤ 100 * #g := by omega
    have h₅ : (99:ℝ)*n ≤ 100*#g := by exact_mod_cast h₄
    linarith
  let L := ((C:ℝ)+1)*(16*K)
  let A := (n : ℝ)*L / (modulus s)
  have hl : 0 < L := by unfold L; positivity
  have hl' : 1 ≤ L := by
    have hk₁ : (1:ℝ) ≤ K := by exact_mod_cast hk
    unfold L
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  have ha : 0 < A := by unfold A; positivity
  have hb (i : Fin n) : (#{j ∈ g | states q n s i j} : ℝ) ≤ A := by
    refine (Nat.cast_le.mpr (kept_atom h s hs K C hd i)).trans ?_
    push_cast
    have hh : (↑(C*n / modulus s) : ℝ) ≤ (C:ℝ)*n/modulus s := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := C*n) (n := modulus s))
    have h₁ : (1:ℝ) ≤ (n:ℝ) / modulus s := (one_le_div hP).mpr (by exact_mod_cast hm)
    refine (mul_le_mul_of_nonneg_right (add_le_add hh h₁) (by positivity : (0:ℝ) ≤ 16*K)).trans_eq ?_
    unfold A L
    ring
  have ht := cost_of_atom_bound (P := states q n s) n A (by positivity) ha g hb (by simp)
  rw [Fintype.card_fin] at ht
  have hz : Real.log ((n:ℝ)/A) = Real.log (modulus s) - Real.log L := by
    rw [Real.log_div (by positivity) ha.ne']
    unfold A
    rw [Real.log_div (by positivity) hP.ne',Real.log_mul (by positivity) hl.ne']
    ring
  rw [hz] at ht
  have hg : (#g:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using g.card_le_univ)
  have hloss : loss C = Real.log L + 1 := by unfold L K loss; push_cast; rfl
  rw [hloss]
  linarith [mul_le_mul_of_nonneg_right hgc (Real.log_natCast_nonneg (modulus s)),
    mul_le_mul_of_nonneg_right hg (Real.log_nonneg hl')]

theorem incremental (h : Valid q) (s r : Finset ℕ) (hs : primes s) (hr : primes r)
    {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) (hm : modulus r ≤ n) :
    (n:ℝ) * (99/100 * Real.log (modulus r) - loss C - 2 * Real.log (modulus s)) ≤
      volume (states q n s) - volume (states q n (s ∪ r)) := by
  have h₁ := low_cost h r hr hc hd hm
  have h₂ := states_cost (q := q) (n := n) s hs
  have hv : volume (states q n (s ∪ r)) ≤ volume (states q n r) := by
    rw [join_states]
    exact volume_mono inf_le_right
  unfold cost at h₁ h₂
  rw [top_inf_eq] at h₁ h₂
  linarith

end

end Cycle
end Bounty

/-!
# Counting misses in a prime band

The central sample is cyclic for the information calculation. The predicate
`BlockHit` is stated on the ordinary path, and the price charges every
boundary index in full. A single arithmetic bound on the number of
exceptional prime-index pairs suffices for the entropy argument.
-/

namespace Bounty

open Finset Info ConvexPrimes Bounty.Cycle
namespace Bands

noncomputable section
open Classical

variable {n : ℕ} [NeZero n] {q : ℕ → ℕ}

/-- Tests using ordinary, unwrapped indices. A hit is a zero of the
affine translate of the integer path. -/
def BlockHit (q : ℕ → ℕ) (p J i t : ℕ) (z : ℕ × ℕ) : Prop :=
  ∃ a < J, (q (i+(t+a)) : ZMod p) + ((z.2 : ZMod p) - q i) +
    ((t+a : ℕ) : ZMod p) * ((z.1 : ZMod p) - gap q i) = 0

def trials (q : ℕ → ℕ) (p B J i : ℕ) (z : ℕ × ℕ) :=
  #{t ∈ range B | BlockHit q p J i t z}

def pool (p : ℕ) := range p ×ˢ range p

def poor (q : ℕ → ℕ) (p B J : ℕ) (i : Fin n) :=
  {z ∈ pool p | ¬ (i.val+B+J ≤ n ∧ B*J ≤ 2*p*trials q p B J (index i) z)}

def price (q : ℕ → ℕ) (n B J p : ℕ) :=
  ∑ i : Fin n, Real.log (2 * (1 + (#(poor q p B J i) : ℝ)))

def fee (Y B J : ℕ) := 4 * (Y:ℝ) * Real.log Y / (B * (J:ℝ))

theorem hit_eq {p B J : ℕ} (i j : Fin n) (hi : i.val+B+J ≤ n) :
    (∑ t ∈ range B, hit q p J t i j) = (trials q p B J (index i) (state q p j) : ℝ) := by
  unfold trials
  rw [← sum_boole]
  refine sum_congr rfl fun t ht => ?_
  have hlt := mem_range.mp ht
  have he (a : ℕ) (ha : a < J) : y q (shift n (t+a) i) = q (index i + (t+a)) := by
    unfold y index
    rw [shift_val,Nat.mod_eq_of_lt (by omega : i.val+(t+a) < n),Nat.add_assoc]
  have iff : Reject q p J t i (state q p j) ↔ BlockHit q p J (index i) t (state q p j) := by
    unfold Reject BlockHit
    exact exists_congr fun a => and_congr_right fun ha => by rw [he a ha]; rfl
  unfold hit
  simp only [iff]

theorem fee_nonneg {Y B J : ℕ} : 0 ≤ fee Y B J :=
  div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (by positivity)

theorem pass_fee {p B J Y r : ℕ} (hp : p.Prime) (hpy : p ≤ Y)
    (hb : 0 < B) (hj : 0 < J) (hr : B*J ≤ 2*p*r) :
    Real.log ((Y:ℝ)^2) ≤ r * fee Y B J := by
  have hx : (B:ℝ)*J ≤ 2*Y*(r:ℝ) := by
    exact_mod_cast hr.trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hpy))
  have hy := (show 0 < Y from hp.pos.trans_le hpy)
  rw [fee,Real.log_pow,Nat.cast_ofNat,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hx (Real.log_natCast_nonneg Y)]

theorem prime_test (h : Valid q) {p B J Y : ℕ} (hp : p.Prime) (hy : p ≤ Y)
    (hpn : p < n) (hb : 0 < B) (hj : 0 < J) :
    Test (range B) (observation q n J) (state q p) (fee Y B J) (price q n B J p) := by
  refine ⟨pool p, (Y:ℝ)^2, poor q p B J, (fun i => 1 + (#(poor q p B J i) : ℝ)),
    hit q p J, ?_,?_,?_,?_,?_,le_rfl,?_,?_,?_⟩
  · intro i
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
  · have := hp.pos.trans_le hy
    positivity
  · rw [pool,card_product,card_range,Nat.cast_mul,sq]
    exact_mod_cast Nat.mul_le_mul hy hy
  · intro i
    exact le_add_of_nonneg_right (by positivity)
  · intro i
    exact le_add_of_nonneg_left (by norm_num)
  · exact fun t _ => excluded h hp hpn J t
  · intro t ht i j
    unfold hit
    split <;> norm_num
  · intro i j hout
    have hw : state q p j ∈ pool p :=
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
    have he := not_not.mp (fun hn => hout (mem_filter.mpr ⟨hw,hn⟩))
    rw [hit_eq (p := p) (J := J) i j he.1]
    exact pass_fee hp hy hb hj he.2

def gain (n Y : ℕ) : ℝ := (n:ℝ) / (1000 * Real.log Y)
def overhead (B C : ℕ) : ℝ := Real.log ((B:ℝ)^2*C+1)+1

omit [NeZero n] in
theorem price_arithmetic {B J Y C : ℕ} (hb : 0 < B) (hj : 0 < J) (hy : 1 < Y)
    (ho : 32000 * overhead B C * Real.log Y ≤ J) :
    (gain n Y * (J:ℝ) + 2*((n:ℝ)*(4*overhead B C))) *
      ((#(range B):ℝ)*fee Y B J) ≤ n * (Y:ℝ) / 200 := by
  have hlog : 0 < Real.log Y := Real.log_pos (by exact_mod_cast hy)
  have hx : 0 < (Y:ℝ) := by positivity
  rw [card_range,fee,gain]
  have hh : (n:ℝ)/(1000*Real.log Y)*J * ((B:ℝ)*(4*Y*Real.log Y/(B*(J:ℝ)))) =
      (n:ℝ)*Y/250 := by
    field_simp
    ring
  rw [add_mul,hh]
  have h₀ : 2*((n:ℝ)*(4*overhead B C)) * (B*(4*Y*Real.log Y/(B*(J:ℝ)))) ≤
      (n:ℝ)*Y/1000 := by
    rw [← mul_div_assoc,← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left ho
      (show (0:ℝ) ≤ n * (Y:ℝ) * B by positivity)]
  linarith

/-- The local statement in the units used in the information argument. -/
def Quota (q : ℕ → ℕ) (n B J : ℕ) (s : Finset ℕ) : Prop :=
  (∑ p ∈ s, price q n B J p) ≤ (n:ℝ) * (95/100 * Real.log (modulus s))

structure Scale (n C : ℕ) (past s : Finset ℕ) (Y B J : ℕ) : Prop where
  old : primes past
  new : primes s
  within : ∀ p ∈ s, p ≤ Y
  lower : 1 < Y
  upper : Y < n
  bpos : 0 < B
  jpos : 0 < J
  modulus_le : modulus s ≤ n
  mass : (Y:ℝ)/4 ≤ Real.log (modulus s)
  previous : loss C + 2 * Real.log (modulus past) ≤ (1/100:ℝ) * Real.log (modulus s)
  small : 32000 * overhead B C * Real.log Y ≤ J

theorem band_gain (h : Valid q) {C Y B J : ℕ} {past s : Finset ℕ}
    (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (sc : Scale n C past s Y B J) (hlocal : Quota q n B J s) :
    gain n Y ≤ per (tape q n) (states q n past) J -
      per (tape q n) (states q n (past ∪ s)) J := by
  refine Info.band (T := range B) (rate := fee Y B J) s (state q) (price q n B J)
    _ _ (join_states q n past s) _ _ sc.jpos (shift n) (record q n)
    (fun p hp => prime_test h (sc.new p hp) (sc.within p hp)
      ((sc.within p hp).trans_lt sc.upper) sc.bpos sc.jpos)
    fee_nonneg (fun t _ => ⟨travels h _ t,travels h _ t⟩) ((n:ℝ)*(4*overhead B C))
    (fun t ht => record_cost h (mem_range.mp ht) hc hd) _ ?_ ?_
  · rw [fee,card_range]
    have hh : 0 < Real.log Y := Real.log_pos (by exact_mod_cast sc.lower)
    have h₁ := sc.bpos
    have h₂ := sc.jpos
    have h₃ := sc.lower
    positivity
  · have h₁ := incremental h past s sc.old sc.new hc hd sc.modulus_le
    have h₂ := price_arithmetic (n := n) sc.bpos sc.jpos sc.lower sc.small
    unfold Quota at hlocal
    have h₃ := mul_le_mul_of_nonneg_left sc.previous (Nat.cast_nonneg (α := ℝ) n)
    have h₄ := mul_le_mul_of_nonneg_left sc.mass (Nat.cast_nonneg (α := ℝ) n)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) Y)]

def earlier (S : ℕ → Finset ℕ) (j : ℕ) := (range j).biUnion S
def allowance (C : ℕ) : ℝ := 2 * (Real.log (C+1 : ℝ)+1)

theorem earlier_succ (S : ℕ → Finset ℕ) (j : ℕ) :
    earlier S (j+1) = earlier S j ∪ S j := by
  simp only [earlier,range_add_one,biUnion_insert,union_comm]

theorem bound (h : Valid q) {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (S : ℕ → Finset ℕ) (Y B J : ℕ → ℕ) (r : ℕ)
    (hJ : ∀ j ≤ r, 0 < J j) (hdiv : ∀ j < r, J j ∣ J (j+1))
    (sc : ∀ j < r, Scale n C (earlier S j) (S j) (Y j) (B j) (J j))
    (hl : ∀ j < r, Quota q n (B j) (J j) (S j)) :
    (∑ j ∈ range r, 1 / (1000 * Real.log (Y j))) ≤ allowance C := by
  have hz := telescope (tape q n) (fun j => states q n (earlier S j)) J
    (fun j => gain n (Y j)) r (fun _ _ => predicts h _) hJ hdiv (by
      intro j hj
      rw [earlier_succ]
      exact band_gain h hc hd (sc j hj) (hl j hj))
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  simp only [← mul_div_assoc, mul_one]
  exact hz.trans (letter_cost h hc hd)

/- A purely arithmetical sufficient condition for the quota. -/
def Few (q : ℕ → ℕ) (B J p : ℕ) (i : Fin n) : Prop :=
  (1 : ℝ) + #(poor q p B J i) ≤ (p : ℝ) ^ (92/100 : ℝ)

def failures (q : ℕ → ℕ) (n B J p : ℕ) :=
  #{i ∈ (univ : Finset (Fin n)) | ¬ Few q B J p i}

omit [NeZero n] in
theorem poor_le (q : ℕ → ℕ) (B J p : ℕ) (i : Fin n) : #(poor q p B J i) ≤ p^2 := by
  apply (card_filter_le _ _).trans
  simp [pool,sq]

omit [NeZero n] in
theorem price_le (q : ℕ → ℕ) (B J p : ℕ) (hp : p.Prime)
    (hbig : 100 * Real.log 2 ≤ Real.log p) :
    price q n B J p ≤ (n:ℝ)*(93/100*Real.log p) +
      failures q n B J p * (2*Real.log p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlo := Real.log_natCast_nonneg p
  have hi (i : Fin n) : Real.log (2 * (1 + (#(poor q p B J i) : ℝ))) ≤
      93/100 * Real.log p + if ¬Few q B J p i then 2*Real.log p else 0 := by
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
    split
    · have hle : (1:ℝ) + #(poor q p B J i) ≤ 2*(p:ℝ)^2 := by
        have h₁ : (#(poor q p B J i):ℝ) ≤ (p:ℝ)^2 := by exact_mod_cast poor_le q B J p i
        have h₂ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
        nlinarith
      have hh := Real.log_le_log (by positivity) hle
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at hh
      linarith
    · next hf =>
        have he : (1:ℝ) + #(poor q p B J i) ≤ (p:ℝ) ^ (92/100 : ℝ) := not_not.mp hf
        have hh := Real.log_le_log (by positivity) he
        rw [Real.log_rpow hp'] at hh
        linarith
  refine (sum_le_sum (s := univ) fun i _ => hi i).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul]
  exact le_rfl

omit [NeZero n] in
theorem quota_of_counts (q : ℕ → ℕ) (B J Y : ℕ) (s : Finset ℕ)
    (hs : primes s) (hh : ∀ p ∈ s, 100 * Real.log 2 ≤ Real.log p)
    (hl : ∀ p ∈ s, Real.log Y ≤ 2 * Real.log p)
    (hu : ∀ p ∈ s, p ≤ Y)
    (hf : 200 * (∑ p ∈ s, failures q n B J p) ≤ n * #s) :
    Quota q n B J s := by
  have hpos : ∀ p ∈ s, (p:ℝ) ≠ 0 := fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero
  have he : Real.log (modulus s) = ∑ p ∈ s, Real.log p := by
    rw [modulus,Nat.cast_prod,Real.log_prod hpos]
  have hfail : 200 * (∑ p ∈ s, (failures q n B J p : ℝ)) ≤ (n:ℝ) * #s := by
    exact_mod_cast hf
  have h₁ : (#s:ℝ) * Real.log Y ≤ 2 * Real.log (modulus s) := by
    rw [he,mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hl
  have he' : (∑ p ∈ s, (failures q n B J p : ℝ) * (2*Real.log p)) ≤
      (∑ p ∈ s, (failures q n B J p : ℝ)) * (2 * Real.log Y) := by
    rw [sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (by norm_num)) (by positivity)
    · exact_mod_cast (hs p hp).pos
    · exact_mod_cast hu p hp
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_right hfail (Real.log_natCast_nonneg Y)
  unfold Quota
  refine (sum_le_sum (s := s) fun p hp => price_le (n := n) q B J p (hs p hp) (hh p hp)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← he]
  linarith

end

end Bands
end Bounty

/-!
# Scheduling the prime tests

Chebyshev's estimates suffice on a fixed family of geometric intervals.
The terminal result is `target_of_count`. Its sole additional premise
`CountEstimate` is a local estimate for numbers of exceptional
prime-origin pairs.
-/

namespace Bounty

open Finset Filter Info ConvexPrimes Bounty.Cycle Bands
namespace Scales

noncomputable section
open Classical

def Y (j : ℕ) := 2^(100*j)
def D (j : ℕ) := 2^(10*j)
def B (j : ℕ) := 2^(D j)
def J (j : ℕ) := 2^(11*j)
def S (j : ℕ) := Nat.primesLE (Y j) \ Nat.primesLE (Y j/64)
def start (j : ℕ) := 2^((Y j)^2)

theorem Y_mono : Monotone Y := fun _ _ h =>
  Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.mul_le_mul_left _ h)

theorem Y_large (j : ℕ) (hj : 0 < j) : 65536 * j ≤ Y j := by
  have he : 16+j ≤ 100*j := by omega
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) he
  rw [pow_add] at hl
  exact (Nat.mul_le_mul_left (2^16) Nat.lt_two_pow_self.le).trans hl

theorem Y_log (j : ℕ) : Real.log (Y j) = 100*(j:ℝ)*Real.log 2 := by
  unfold Y
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  rfl

theorem Y_log_le (j : ℕ) : Real.log (Y j) ≤ 100*(j:ℝ) := by
  rw [Y_log]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem Y_pos (j : ℕ) (hj : 0 < j) : 1 < Y j := by
  have := Y_large j hj
  omega

theorem start_mono : Monotone start := fun _ _ h => Nat.pow_le_pow_right
  (by decide : 0 < 2) (Nat.pow_le_pow_left (Y_mono h) _)

theorem lt_start (j : ℕ) : Y j < start j :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt Nat.lt_two_pow_self

theorem J_pos (j : ℕ) : 0 < J j := by unfold J; positivity
theorem J_div (j : ℕ) : J j ∣ J (j+1) := pow_dvd_pow 2 (by omega : 11*j ≤ 11*(j+1))
theorem B_pos (j : ℕ) : 0 < B j := by unfold B; positivity

theorem S_iff (j p : ℕ) : p ∈ S j ↔ p.Prime ∧ p ≤ Y j ∧ Y j/64 < p := by
  rw [S,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  simp only [not_and_or,not_le]
  tauto

theorem new_primes (j : ℕ) : primes (S j) := fun _ hp => ((S_iff _ _).mp hp).1

theorem log_product {s : Finset ℕ} (hs : primes s) :
    Real.log (modulus s) = ∑ p ∈ s, Real.log p := by
  rw [modulus,Nat.cast_prod,Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero

theorem log_upper {s : Finset ℕ} {m : ℕ} (hs : s ⊆ Nat.primesLE m) :
    Real.log (modulus s) ≤ 2 * m := by
  have hp : primes s := fun p h => (Nat.mem_primesLE.mp (hs h)).2
  calc
    _ ≤ Chebyshev.theta m := by
      rw [log_product hp,Chebyshev.theta_eq_sum_primesLE_log]
      exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => Real.log_natCast_nonneg p
    _ ≤ Real.log 4 * m := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      have hl : Real.log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem theta_lower (j : ℕ) (hj : 0 < j) :
    (Y j:ℝ)/2 ≤ Chebyshev.theta (Y j) := by
  let X : ℕ := 2^(50*j)
  have hx : 4000*j ≤ X := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12+j ≤ 50*j)
    rw [pow_add] at he
    exact (Nat.mul_le_mul (by norm_num : 4000 ≤ 2^12) Nat.lt_two_pow_self.le).trans he
  have hx' : 4000*(j:ℝ) ≤ X := by exact_mod_cast hx
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hs : (Y j : ℝ) = (X:ℝ)^2 := by
    unfold X Y
    rw [show 100*j = 50*j*2 by omega, pow_mul, Nat.cast_pow]
  have he : Real.sqrt (Y j : ℝ) = X := by rw [hs,Real.sqrt_sq (by positivity)]
  have hy' : (1:ℝ) ≤ Y j := by exact_mod_cast (Y_pos j hj).le
  have hn : Real.log ((Y j:ℝ)+1) ≤ Real.log (Y j) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog := Y_log_le j
  have hu : Real.log (Y j) ≤ (X:ℝ) / 40 := by linarith
  refine le_trans ?_ (Chebyshev.theta_ge (Y j))
  rw [he]
  have hsmall : Real.log 2 ≤ (X:ℝ)/40 := by
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith [Real.log_two_lt_d9]
  have hx₂ : (X:ℝ) ≤ Y j := by rw [hs]; nlinarith
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) X),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (Y j))]

theorem subset_primes (j : ℕ) : S j ⊆ Nat.primesLE (Y j) :=
  sdiff_subset

theorem mass (j : ℕ) (hj : 0 < j) :
    (Y j:ℝ)/4 ≤ Real.log (modulus (S j)) := by
  have hsub := Nat.primesLE_mono (Nat.div_le_self (Y j) 64)
  have hu := log_upper (show (Y j / 64).primesLE ⊆ (Y j / 64).primesLE from Subset.rfl)
  rw [log_product (show primes (Nat.primesLE (Y j/64)) from
    fun _ hp => (Nat.mem_primesLE.mp hp).2),← Chebyshev.theta_eq_sum_primesLE_log] at hu
  rw [log_product (new_primes j), S, sum_sdiff_eq_sub hsub,← Chebyshev.theta_eq_sum_primesLE_log,
    ← Chebyshev.theta_eq_sum_primesLE_log]
  have hh : (↑(Y j / 64):ℝ) ≤ (Y j:ℝ) / 64 := by simpa using
    (Nat.cast_div_le (α := ℝ) (m := Y j) (n := 64))
  linarith [theta_lower j hj,Nat.cast_nonneg (α := ℝ) (Y j)]

theorem product_le (j : ℕ) (hj : 0 < j) : modulus (S j) ≤ start j := by
  have hu := log_upper (subset_primes j)
  have hl : (4:ℝ) ≤ Y j := by exact_mod_cast (by have := Y_large j hj; omega : 4 ≤ Y j)
  have hp : 0 < (modulus (S j):ℝ) := by exact_mod_cast mod_pos (new_primes j)
  have hn : 0 < (start j:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (lt_start j)
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (Real.log_le_log_iff hp hn).mp
  unfold start
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  have ha : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (Y j : ℝ))]

theorem close (j : ℕ) (hj : 2 ≤ j) (p : ℕ) (hp : p ∈ S j) :
    100 * Real.log 2 ≤ Real.log p ∧ Real.log (Y j) ≤ 2 * Real.log p := by
  obtain ⟨hprime,_,hlo⟩ := (S_iff _ _).mp hp
  have hl : (Y j:ℝ) ≤ (p:ℝ)*2^6 := by
    exact_mod_cast (by norm_num; omega : Y j ≤ p * 2^6)
  have ha := Real.log_le_log (by exact_mod_cast (Y_pos j (by omega)).bot_lt) hl
  rw [Y_log,Real.log_mul (by exact_mod_cast hprime.ne_zero) (by norm_num),
    Real.log_pow,Nat.cast_ofNat] at ha
  have hh : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have hz := mul_le_mul_of_nonneg_right hh (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [Y_log]
  constructor <;> linarith [Real.log_two_gt_d9]

theorem previous_upper {k j : ℕ} (hk : 0 < k) :
    Real.log (modulus (earlier (fun i => S (k+i)) j)) ≤ Y (k+j) / (10000:ℝ) := by
  have hsub : earlier (fun i => S (k+i)) j ⊆ Nat.primesLE (Y (k+j-1)) := by
    intro p hp
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
    have hlt := mem_range.mp hi
    exact Nat.primesLE_mono (Y_mono (show k+i ≤ k+j-1 by omega)) (subset_primes _ hpi)
  have hy : 20000 * Y (k+j-1) ≤ Y (k+j) := by
    have ht : 15 + 100*(k+j-1) ≤ 100*(k+j) := by omega
    have he := Nat.pow_le_pow_right (by norm_num : 0 < 2) ht
    rw [pow_add] at he
    exact (Nat.mul_le_mul_right _ (by norm_num : 20000 ≤ 2^15)).trans he
  have hc : 20000*(Y (k+j-1):ℝ) ≤ Y (k+j) := by exact_mod_cast hy
  linarith [log_upper hsub]

theorem previous_primes (k j : ℕ) :
    primes (earlier (fun i => S (k+i)) j) := by
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact new_primes (k+i) _ hi

theorem j_dom {j : ℕ} (hj : 60 ≤ j) : 16000000 * j ≤ 2 ^ j := by
  induction j,hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

theorem j_small {j C : ℕ} (hj : 60 ≤ j) (hc : C ≤ j) :
    32000 * overhead (B j) C * Real.log (Y j) ≤ J j := by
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
  have herr : (16000000:ℝ)*j ≤ 2^j := by exact_mod_cast j_dom hj
  have hJ : (J j:ℝ) = (D j:ℝ) * 2^j := by
    rw [J,D, show 11*j = 10*j+j by omega,pow_add]
    push_cast
    rfl
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 32000))
    (Y_log_le j) (Real.log_natCast_nonneg _) (by positivity)
  rw [hJ]
  linarith [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) (D j))]

theorem valid_scale {k j n C : ℕ} (hk : 60 ≤ k) (hc : C ≤ k) (hL : loss C ≤ k)
    (hn : start (k+j) ≤ n) :
    Scale n C (earlier (fun i => S (k+i)) j) (S (k+j)) (Y (k+j)) (B (k+j)) (J (k+j)) := by
  have hj : 0 < k+j := by omega
  refine ⟨previous_primes k j,new_primes _,fun p hp => ((S_iff _ p).mp hp).2.1,Y_pos _ hj,
    (lt_start _).trans_le hn,B_pos _,J_pos _,(product_le _ hj).trans hn,mass _ hj,?_,
    j_small (by omega) (by omega)⟩
  have hy : 65536 * (k:ℝ) ≤ Y (k+j) := by
    exact_mod_cast (by have := Y_large _ hj; omega : 65536*k ≤ Y (k+j))
  linarith [previous_upper (j := j) (show 0 < k by omega),mass _ hj,
    Nat.cast_nonneg (α := ℝ) (Y (k+j))]

def weight (i : ℕ) := 1 / (1000 * Real.log (Y i))

theorem doubling (k m : ℕ) (hk : 0 < k) (hm : k ≤ m) :
    (1:ℝ)/140000 ≤ ∑ j ∈ range m, weight (k+(m-k+j)) := by
  have hm' := hk.trans_le hm
  have h₁ : (1:ℝ)/140000 = ∑ _ ∈ range m, 1/(140000*(m:ℝ)) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    have hx : (0:ℝ) < m := by positivity
    field_simp
  rw [h₁]
  refine sum_le_sum fun j hj => ?_
  have hlt := mem_range.mp hj
  let i := k+(m-k+j)
  have hpos : 0 < Real.log (Y i) :=
    Real.log_pos (by exact_mod_cast Y_pos i (by unfold i; omega))
  have hi : (i:ℝ) ≤ 2*m := by exact_mod_cast (by unfold i; omega : i ≤ 2*m)
  apply one_div_le_one_div_of_le (show 0 < 1000 * Real.log (Y i) by positivity)
  rw [Y_log]
  have hl := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) i)
  linarith

theorem many (k H : ℕ) (hk : 0 < k) :
    (H:ℝ)/140000 ≤ ∑ j ∈ range (2^H*k-k), weight (k+j) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hm : k ≤ 2^H*k := Nat.le_mul_of_pos_left _ (by positivity)
    have he : 2^(H+1)*k-k = (2^H*k-k) + 2^H*k := by
      rw [pow_succ,mul_comm _ 2,mul_assoc]
      omega
    rw [he,sum_range_add,Nat.cast_succ,add_div]
    exact add_le_add ih (doubling k _ hk hm)

theorem window (H k₀ n : ℕ) (hk₀ : 0 < k₀) (hn : start (2^H*k₀) ≤ n) :
    ∃ k ≥ k₀, ∀ j < 2^H*k-k,
       start (k+j) ≤ n ∧ n ≤ 2^(Y (k+j)^(4*2^H)) := by
  have hu : ∃ i, n < start (2^H*i) := by
    refine ⟨n+1,?_⟩
    have he : n+1 ≤ 2^H*(n+1) := Nat.le_mul_of_pos_left _ (by positivity)
    have hy := Y_large (2^H*(n+1)) (by omega)
    have hs := lt_start (2^H*(n+1))
    omega
  have hlt : k₀ < Nat.find hu := by
    by_contra! he
    exact (Nat.find_spec hu).not_ge
      ((start_mono (Nat.mul_le_mul_left (2^H) he)).trans hn)
  let k := Nat.find hu - 1
  have hk : k₀ ≤ k := by unfold k; omega
  have hlow : start (2^H*k) ≤ n := le_of_not_gt (Nat.find_min hu (show k < Nat.find hu by
    unfold k; omega))
  have he : Nat.find hu = k+1 := by unfold k; omega
  have hhi := Nat.find_spec hu
  rw [he] at hhi
  refine ⟨k,hk,fun j hj => ⟨(start_mono (by omega)).trans hlow, hhi.le.trans ?_⟩⟩
  unfold start Y
  apply Nat.pow_le_pow_right (by norm_num)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  have hj' : k+1 ≤ (k+j)*2 := by omega
  have hb := Nat.mul_le_mul_left (2^H) hj'
  linarith

/-- The remaining finite estimate. For each scale, exceptions are counted
jointly over all central origins and primes, including the end strip. -/
def CountEstimate : Prop :=
  ∀ C K : ℕ, 0 < C → 0 < K →
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, start j ≤ n → n ≤ 2^((Y j)^K) →
      ∀ q : ℕ → ℕ, Valid q → q 0 ≤ n → gap q (n+n) ≤ C*n →
      200 * (∑ p ∈ S j, failures q n (B j) (J j) p) ≤ n * #(S j)

theorem eventually_large (hl : CountEstimate) {q : ℕ → ℕ} (h : Valid q)
    (C : ℕ) (hc : 0 < C) : ∀ᶠ n : ℕ in atTop, C*n < gap q (n+n) := by
  obtain ⟨H,hH⟩ := exists_nat_gt (140000 * allowance C)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp (hl C (4*2^H) hc (by positivity))
  obtain ⟨L,hL⟩ := exists_nat_ge (loss C)
  let k₀ := 60+C+j₀+L
  filter_upwards [eventually_ge_atTop (start (2^H*k₀)),eventually_ge_atTop (q 0),
    eventually_gt_atTop (0 : ℕ)] with n hn hq0 hpos
  let _ : NeZero n := ⟨hpos.ne'⟩
  obtain ⟨k,hk,hwin⟩ := window H k₀ n (by unfold k₀; omega) hn
  have h60 : 60 ≤ k := by unfold k₀ at hk; omega
  have hC : C ≤ k := by unfold k₀ at hk; omega
  have hj : j₀ ≤ k := by unfold k₀ at hk; omega
  have hL' : loss C ≤ k := hL.trans (Nat.cast_le.mpr (by unfold k₀ at hk; omega))
  by_contra! hd
  have hbudget := bound h hc hd (fun j => S (k+j)) (fun j => Y (k+j)) (fun j => B (k+j))
    (fun j => J (k+j)) (2^H*k-k) (fun j _ => J_pos _) (fun j _ => J_div _)
    (fun j hj' => valid_scale h60 hC hL' (hwin j hj').1)
    (by
      intro j hj'
      have hlo := hj₀ (k+j) (by omega) n (hwin j hj').1 (hwin j hj').2 q h hq0 hd
      have hz := close (k+j) (by omega)
      exact quota_of_counts q _ _ (Y (k+j)) _ (new_primes _) (fun p hp => (hz p hp).1)
        (fun p hp => (hz p hp).2) (fun p hp => ((S_iff _ p).mp hp).2.1) hlo)
  have hle := (many k H (by omega)).trans hbudget
  linarith

theorem target_of_count (hl : CountEstimate) : Bounty.Statement := by
  refine ⟨fun _ q hq hc => ?_,fun _ => trivial⟩
  have h : Valid q := ⟨hq,hc⟩
  refine limit_iff_quadratic.mpr (h.quadratic_iff_gap.mpr ?_)
  intro k
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_large hl h (3*k+1) (by omega))
  filter_upwards [eventually_ge_atTop (2*N+2)] with m hm
  let n := m/2
  have hn : N ≤ n := by unfold n; omega
  have hz := hN n hn
  calc
    k*m ≤ k*(3*n) := Nat.mul_le_mul_left k (by unfold n; omega)
    _ ≤ (3*k+1)*n := by nlinarith
    _ ≤ gap q (n+n) := hz.le
    _ ≤ gap q m := h.gap_mono (by unfold n; omega)

end

end Scales
end Bounty

/-!
# Shears and lines over a finite field

A finite covering lemma for the shears with many matches and a second
moment bound for incidences, including points with multiplicities.
-/

namespace Bounty

open Finset
namespace Geometry

noncomputable section
open Classical

abbrev Pt (F : Type) := F × F
abbrev Shear (F : Type) := F × Pt F

variable {F : Type} [Field F] [Fintype F]

def act (g : Shear F) (x : Pt F) : Pt F :=
  (x.1+g.1,x.2+g.2.1*x.1+g.2.2)

def possible (U E : Finset (Pt F)) (s : F) :=
  {a ∈ U ×ˢ E | a.1.1+s = a.2.1}

def matched (U E : Finset (Pt F)) (g : Shear F) :=
  {a ∈ U ×ˢ E | act g a.1 = a.2}

def votes (U E : Finset (Pt F)) (g : Shear F) :=
  {a ∈ matched U E g ×ˢ matched U E g | a.1.1.1 ≠ a.2.1.1}

def popular (U E : Finset (Pt F)) (r : ℕ) (s : F) : Finset (Pt F) :=
  {a | r ≤ #(matched U E (s,a))}

omit [Fintype F] in
theorem act_inj (g : Shear F) : Function.Injective (act g) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [act, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨rfl,hb⟩ := h
  exact Prod.ext rfl (add_right_cancel hb)

omit [Fintype F] in
theorem recover {x y : Pt F} {a b : Pt F} {s : F}
    (hx : act (s,a) x = act (s,b) x) (hy : act (s,a) y = act (s,b) y)
    (hn : x.1 ≠ y.1) : a = b := by
  have hu := congrArg Prod.snd hx
  have hv := congrArg Prod.snd hy
  simp only [act] at hu hv
  have hz : (a.1-b.1)*(x.1-y.1) = 0 := by linear_combination hu - hv
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn))
  exact Prod.ext hh (by rw [hh] at hu; exact add_left_cancel hu)

theorem card_rows {α β : Type} (s : Finset α) (t : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    #{q ∈ s ×ˢ t | P q} = ∑ a ∈ s, #{b ∈ t | P (a,b)} := by
  simp only [Finset.card_filter,sum_product]

theorem disjoint_sum {α β : Type} (u : Finset α) (t : Finset β) (f : α → Finset β)
    (h : ∀ a ∈ u, f a ⊆ t)
    (hh : ∀ a ∈ u, ∀ b ∈ u, ∀ y, y ∈ f a → y ∈ f b → a = b) :
    ∑ a ∈ u, #(f a) ≤ #t := by
  have hd : (u : Set α).PairwiseDisjoint f := by
    intro a ha b hb hne
    exact disjoint_left.mpr (fun {y} hy hz => hne (hh _ ha _ hb y hy hz))
  rw [← card_biUnion hd]
  apply card_le_card
  exact biUnion_subset.mpr h

theorem sum_possible (U E : Finset (Pt F)) :
    ∑ s, #(possible U E s) ≤ #U * #E := by
  rw [← card_product]
  refine disjoint_sum _ _ _ (fun _ _ => filter_subset _ _) ?_
  intro a _ b _ x ha hb
  exact add_left_cancel ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

omit [Fintype F] in
theorem matched_possible (U E : Finset (Pt F)) (g : Shear F) :
    matched U E g ⊆ possible U E g.1 := by
  intro x hx
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,congrArg Prod.fst he⟩

omit [Fintype F] in
theorem multiplicity (U E : Finset (Pt F)) (g : Shear F) (v : F) :
    (#{a ∈ matched U E g | a.1.1 = v})^2 ≤ #(possible U E g.1) := by
  let A := {a ∈ matched U E g | a.1.1 = v}
  rw [sq,← card_product]
  refine card_le_card_of_injOn (fun q => (q.1.1,q.2.2)) ?_ ?_
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha',h₁⟩ := mem_filter.mp ha
    obtain ⟨hb',h₂⟩ := mem_filter.mp hb
    have hu := (mem_product.mp (mem_filter.mp ha').1).1
    have he := (mem_product.mp (mem_filter.mp hb').1).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hu,he⟩,?_⟩
    change a.1.1 + g.1 = b.2.1
    rw [h₁,← h₂]
    exact (mem_filter.mp (matched_possible _ _ _ hb')).2
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have hx : a.1 = c.1 := (Prod.mk.inj he).1
    have hy : b.2 = d.2 := (Prod.mk.inj he).2
    have hm (e : Pt F × Pt F) (h : e ∈ A) : act g e.1 = e.2 :=
      (mem_filter.mp (mem_filter.mp h).1).2
    have hu : a.2 = c.2 := by rw [← hm a ha,← hm c hc,hx]
    have hv : b.1 = d.1 := act_inj g (by rw [hm b hb,hm d hd,hy])
    exact Prod.ext (Prod.ext hx hu) (Prod.ext hv hy)

omit [Fintype F] in
theorem votes_many (U E : Finset (Pt F)) (g : Shear F) (r : ℕ)
    (hs : 4 * #(possible U E g.1) ≤ r^2) (hm : r ≤ #(matched U E g)) :
    r^2 ≤ 2 * #(votes U E g) := by
  let A := matched U E g
  have hx (a : Pt F × Pt F) :
      #A ≤ 2 * #{b ∈ A | (a,b).1.1.1 ≠ (a,b).2.1.1} := by
    have hb : (2*#{b ∈ A | b.1.1 = a.1.1})^2 ≤ r^2 := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left 4 (multiplicity U E g a.1.1)).trans hs
    have hl := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hb
    have he := card_filter_add_card_filter_not (s := A) (fun b => b.1.1 = a.1.1)
    change r ≤ #A at hm
    simp only [ne_eq,eq_comm (a := a.1.1)]
    omega
  unfold votes
  rw [card_rows,mul_sum]
  refine le_trans (Nat.pow_le_pow_left hm 2) ?_
  rw [sq,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun a _ => hx a

theorem popular_bound (U E : Finset (Pt F)) (s : F) (r : ℕ)
    (hs : 4*#(possible U E s) ≤ r^2) :
    #(popular U E r s)*r^2 ≤ 2*#(possible U E s)^2 := by
  let K := possible U E s
  let f := fun a : Pt F => votes U E (s,a)
  have hf : ∑ a ∈ popular U E r s, #(f a) ≤ #(K ×ˢ K) := by
    refine disjoint_sum _ _ _ ?_ ?_
    · intro a _ z hz
      obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨matched_possible _ _ _ h₁,matched_possible _ _ _ h₂⟩
    · intro a _ b _ z ha hb
      obtain ⟨ha',hn⟩ := mem_filter.mp ha
      obtain ⟨hb',_⟩ := mem_filter.mp hb
      obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha'
      obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb'
      exact recover ((mem_filter.mp ha₁).2.trans (mem_filter.mp hb₁).2.symm)
        ((mem_filter.mp ha₂).2.trans (mem_filter.mp hb₂).2.symm) hn
  rw [card_product] at hf
  rw [← smul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ a ∈ popular U E r s, 2*#(f a) :=
      sum_le_sum fun a ha => votes_many U E (s,a) r hs (mem_filter.mp ha).2
    _ ≤ _ := by rw [← mul_sum,sq (#(possible U E s))]; exact Nat.mul_le_mul_left 2 hf

/-- Popular shears project either onto very few gap shifts or onto very
few pairs of time and ordinate shifts. No assumption on slope multiplicity
is made. -/
theorem cover (U E : Finset (Pt F)) (r H : ℕ) (hr : 4*H ≤ r^2) :
    ∃ (D : Finset F) (G : Finset (Pt F)),
      #D*H ≤ #U*#E ∧ #G*r^2 ≤ 2*H*(#U*#E) ∧
      ∀ g : Shear F, r ≤ #(matched U E g) → g.1 ∈ D ∨ g.2 ∈ G := by
  let D := {s ∈ (univ : Finset F) | H < #(possible U E s)}
  let T := {s ∈ (univ : Finset F) | #(possible U E s) ≤ H}
  let G := T.biUnion (popular U E r)
  refine ⟨D,G,?_,?_,?_⟩
  · rw [← smul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ s ∈ D, #(possible U E s) :=
        sum_le_sum fun _ hs => (mem_filter.mp hs).2.le
      _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans (sum_possible _ _)
  · calc
      _ ≤ (∑ s ∈ T, #(popular U E r s))*r^2 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ 2*H*(∑ s ∈ T, #(possible U E s)) := by
        rw [sum_mul,mul_sum]
        refine sum_le_sum fun s hs => ?_
        have hh := (mem_filter.mp hs).2
        have hz := popular_bound U E s r ((Nat.mul_le_mul_left _ hh).trans hr)
        rw [sq (#(possible U E s)),← Nat.mul_assoc] at hz
        exact hz.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hh))
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans
        (sum_possible _ _))
  · intro g hg
    by_cases h : H < #(possible U E g.1)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨g.1,mem_filter.mpr ⟨mem_univ _,le_of_not_gt h⟩,
        mem_filter.mpr ⟨mem_univ _,hg⟩⟩)

/-- A point (time, height) lies on the affine line indexed by a
candidate (slope, intercept). -/
def On (x l : Pt F) := x.2 + x.1*l.1 + l.2 = 0

omit [Fintype F] in
theorem meet {x y l k : Pt F} (hx : On x l) (hy : On y l)
    (hx' : On x k) (hy' : On y k) (hne : l ≠ k) : x = y := by
  unfold On at *
  have hu : l.1 ≠ k.1 := by
    intro he
    apply hne
    exact Prod.ext he (by rw [he] at hx; exact add_left_cancel (hx.trans hx'.symm))
  have hv : (x.1-y.1)*(l.1-k.1) = 0 := by linear_combination hx - hy - hx' + hy'
  have hw := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr hu))
  exact Prod.ext hw (by rw [hw] at hx; exact add_right_cancel (add_right_cancel (hx.trans hy.symm)))

theorem pencil (x : Pt F) : #{l : Pt F | On x l} = Fintype.card F := by
  rw [← card_univ]
  refine card_bij (fun a _ => a.1) (fun _ _ => mem_univ _) ?_ ?_
  · intro a ha b hb he
    have hx := (mem_filter.mp ha).2
    have hy := (mem_filter.mp hb).2
    unfold On at hx hy
    change a.1 = b.1 at he
    rw [he] at hx
    exact Prod.ext he (add_left_cancel (hx.trans hy.symm))
  · intro v _
    refine ⟨(v,-(x.2+x.1*v)),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    simp [On]

theorem deleted_pencil (x : Pt F) (s : F) (T : Finset F) :
    #{l : Pt F | On x l ∧ l.1+s ∈ T} ≤ #T := by
  refine card_le_card_of_injOn (fun l => l.1+s) (fun _ hl => (mem_filter.mp hl).2.2) ?_
  intro a ha b hb he
  have hx := (mem_filter.mp ha).2.1
  have hy := (mem_filter.mp hb).2.1
  unfold On at hx hy
  have hv : a.1 = b.1 := add_right_cancel he
  rw [hv] at hx
  exact Prod.ext hv (add_left_cancel (hx.trans hy.symm))

theorem pair_pencil (x y : Pt F) (hne : x ≠ y) :
    #{l : Pt F | On x l ∧ On y l} ≤ 1 := by
  apply card_le_one.mpr
  intro l hl k hk
  obtain ⟨hx,hy⟩ := (mem_filter.mp hl).2
  obtain ⟨hx',hy'⟩ := (mem_filter.mp hk).2
  exact of_not_not (fun hd => hne (meet hx hy hx' hy' hd))

variable {α β : Type}

theorem exchange (I : Finset α) (L : Finset β) (R : α → β → Prop) :
    ∑ l ∈ L, #{i ∈ I | R i l} = ∑ i ∈ I, #{l ∈ L | R i l} := by
  simp only [card_filter]
  rw [sum_comm]

theorem square_hits (I : Finset α) (L : Finset β) (R : α → β → Prop) :
    ∑ l ∈ L, (#{i ∈ I | R i l})^2 = ∑ i ∈ I, ∑ j ∈ I, #{l ∈ L | R i l ∧ R j l} := by
  simp only [card_filter,sq,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  by_cases hi : R i l <;> by_cases hj : R j l <;> simp [hi,hj]

def count (I : Finset α) (z : α → Pt F) (l : Pt F) := #{i ∈ I | On (z i) l}

theorem count_first (I : Finset α) (z : α → Pt F) :
    ∑ l, count I z l = #I * Fintype.card F := by
  rw [show count I z = (fun l => #{i ∈ I | On (z i) l}) from rfl,
    exchange I univ (fun i l => On (z i) l)]
  simp only [pencil,sum_const,smul_eq_mul]

def Trimmed (I : Finset α) (z : α → Pt F) (H : ℕ) := ∀ x, #{i ∈ I | z i = x} ≤ H

theorem count_second (I : Finset α) (z : α → Pt F) (H : ℕ) (hc : Trimmed I z H) :
    ∑ l, (count I z l)^2 ≤ #I * (#I + H * Fintype.card F) := by
  unfold count
  rw [square_hits I univ (fun i l => On (z i) l),← smul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ j ∈ I, (1 + if z j = z i then Fintype.card F else 0) := by
      refine sum_le_sum fun j _ => ?_
      split
      · next he =>
          rw [he]
          simpa only [and_self,pencil] using Nat.le_add_left (Fintype.card F) 1
      · next hn => simpa only [add_zero] using pair_pencil (z i) (z j) (Ne.symm hn)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hc _)) _

def low (I : Finset α) (z : α → Pt F) (b : ℕ) : Finset (Pt F) :=
  {l | 100*Fintype.card F*count I z l < 96*b}

theorem low_bound (I : Finset α) (z : α → Pt F) (b H : ℕ) (hc : Trimmed I z H)
    (hi : 99*b ≤ 100*#I) :
    #(low I z b)*b^2 ≤ 10000*(Fintype.card F)^3 * #I * H := by
  let p := Fintype.card F
  have hline (l : Pt F) :
      (if l ∈ low I z b then b^2 else 0) + 20000*p*#I*count I z l ≤
      10000*p^2*(count I z l)^2 + 10000*#I^2 := by
    split
    · next h =>
        have hlt : 100*p*count I z l < 96*b := (mem_filter.mp h).2
        have ha : b + 100*p*count I z l ≤ 100*#I := by omega
        zify at ha ⊢
        have hu := pow_le_pow_left₀ (Int.natCast_nonneg b) (le_sub_iff_add_le.mpr ha) 2
        linarith only [hu]
    · have hz := sq_nonneg ((p:ℤ)*count I z l - #I)
      zify
      nlinarith
  have hh := sum_le_sum (s := univ) (fun l _ => hline l)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,
    ← mul_sum,count_first,sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,
    Fintype.card_prod] at hh
  have hu := Nat.mul_le_mul_left (10000*p^2) (count_second I z H hc)
  change #(low I z b)*b^2 ≤ 10000*p^3 * #I * H
  dsimp only [p] at *
  linarith

end

end Geometry
end Bounty

/-!
# Projection estimates for marked samples

This file proves the finite incidence result `local_cover`. A short section
of a path has points with marks. The mark can exclude a small list of slopes
at each point. A bound on the multiplicity of each point is sufficient
to obtain both the projection bound and the control of overlaps.
-/

namespace Bounty

open Finset
namespace Geometry

noncomputable section
open Classical

variable {F : Type} [Field F] [Fintype F] {α β : Type}

def Safe (T : Finset F) (z : α → Pt F) (s : α → F) (i : α) (l : Pt F) :=
  On (z i) l ∧ l.1 + s i ∉ T

def saves (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (l : Pt F) :=
  #{i ∈ I | Safe T z s i l}

def lost (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (l : Pt F) :=
  #{i ∈ I | On (z i) l ∧ l.1 + s i ∈ T}

def damaged (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (b : ℕ) :
    Finset (Pt F) := {l | b < 100 * Fintype.card F * lost I z s T l}

def exceptional (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (b : ℕ) :=
  low I z b ∪ damaged I z s T b

omit [Fintype F] in
theorem saves_lost (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F) (l : Pt F) :
    saves I z s T l + lost I z s T l = count I z l := by
  have hh := card_filter_add_card_filter_not (s := {i ∈ I | On (z i) l})
    (fun i => l.1+s i ∈ T)
  rw [add_comm]
  refine Eq.trans ?_ hh
  apply congrArg₂ (· + ·)
  · apply congrArg card
    ext
    simp [and_assoc]
  · apply congrArg card
    ext
    rw [mem_filter,mem_filter,mem_filter,Safe,and_assoc]

theorem outside {I : Finset α} {z : α → Pt F} {s : α → F} {T : Finset F} {b : ℕ}
    {l : Pt F} (hl : l ∉ exceptional I z s T b) :
    95*b ≤ 100*Fintype.card F*saves I z s T l := by
  unfold exceptional at hl
  have h₁ : 96*b ≤ 100*Fintype.card F*count I z l :=
    le_of_not_gt (fun h => hl (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  have h₂ : 100*Fintype.card F*lost I z s T l ≤ b :=
    le_of_not_gt (fun h => hl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [← saves_lost I z s T l,mul_add] at h₁
  omega

theorem damaged_bound (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (b : ℕ) (hb : 0 < b) (hi : #I ≤ b) :
    #(damaged I z s T b) ≤ 100*Fintype.card F*#T := by
  let U := damaged I z s T b
  have hd : ∑ l, lost I z s T l ≤ b*#T := by
    unfold lost
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    exact le_trans (sum_le_sum (g := fun _ => #T) fun i _ => deleted_pencil (z i) (s i) T)
      (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hi)
  apply Nat.le_of_mul_le_mul_right _ hb
  calc
    #U * b ≤ ∑ l ∈ U, 100*Fintype.card F*lost I z s T l := by
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun l hl => (mem_filter.mp hl).2.le
    _ ≤ 100*Fintype.card F * (b*#T) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans hd)
    _ = _ := by ring

theorem exceptional_bound (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (b H A : ℕ) (hb : 0 < b) (hi : #I ≤ b) (hm : 99*b ≤ 100*#I)
    (hc : Trimmed I z H) (hA : (Fintype.card F)^2*H ≤ b*A) :
    #(exceptional I z s T b) ≤ Fintype.card F * (10000*A + 100*#T) := by
  have hl : #(low I z b) ≤ Fintype.card F * (10000*A) := by
    let p := Fintype.card F
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < b^2)
    calc
      _ ≤ _ := low_bound I z b H hc hm
      _ = 10000*p*#I*(p^2*H) := by unfold p; ring
      _ ≤ 10000*p*b*(b*A) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hA
      _ = _ := by unfold p; ring
  rw [mul_add,← mul_assoc (Fintype.card F) 100,mul_comm (Fintype.card F) 100]
  exact (card_union_le _ _).trans (Nat.add_le_add hl (damaged_bound I z s T b hb hi))

def touched (I : Finset α) (L : Finset β) (R : α → β → Prop) :=
  #{i ∈ I | ∃ l ∈ L, R i l}

theorem union_lower (I : Finset α) (L : Finset β) (R : α → β → Prop) (H : ℕ)
    (hp : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → #{i ∈ I | R i l ∧ R i k} ≤ H) :
    ∑ l ∈ L, #{i ∈ I | R i l} ≤ touched I L R + (#L)^2 * H := by
  let d := fun i => #{l ∈ L | R i l}
  let c := fun l => #{i ∈ I | R i l}
  have hz (i : α) : 2*d i ≤ (d i)^2 + if ∃ l ∈ L, R i l then 1 else 0 := by
    split
    · nlinarith [Nat.zero_le (d i)]
    · next h =>
        have he : {l ∈ L | R i l} = ∅ := eq_empty_iff_forall_notMem.mpr fun l hl =>
          h ⟨l,mem_filter.mp hl⟩
        simp [d,he]
  have h1 (l : β) (hl : l ∈ L) :
      (∑ k ∈ L, #{i ∈ I | R i l ∧ R i k}) ≤ c l + #L * H := by
    calc
      _ ≤ ∑ k ∈ L, ((if k = l then c l else 0) + H) := by
        refine sum_le_sum fun k hk => ?_
        by_cases he : k = l
        · subst k
          simp [c]
        · rw [ite_eq_right he,zero_add]
          exact hp l hl k hk (Ne.symm he)
      _ = _ := by rw [sum_add_distrib,sum_ite_eq',ite_eq_left hl,sum_const,smul_eq_mul]
  have h2 : ∑ i ∈ I, (d i)^2 ≤ (∑ l ∈ L, c l) + (#L)^2*H := by
    have ha := square_hits L I (fun l i => R i l)
    refine ha.le.trans ?_
    have he := sum_le_sum h1
    rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_assoc,← sq] at he
    exact he
  have h3 : 2 * (∑ i ∈ I, d i) ≤ (∑ i ∈ I, (d i)^2) + touched I L R := by
    have he := sum_le_sum (s := I) (fun i _ => hz i)
    rw [← mul_sum,sum_add_distrib,← card_filter] at he
    exact he
  have he : (∑ l ∈ L, c l) = ∑ i ∈ I, d i := exchange I L R
  change (∑ l ∈ L, c l) ≤ _
  omega

omit [Fintype F] in
theorem safe_intersections (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    {H : ℕ} (hc : Trimmed I z H) (l k : Pt F) (hne : l ≠ k) :
    #{i ∈ I | Safe T z s i l ∧ Safe T z s i k} ≤ H := by
  by_cases he : ∃ i ∈ I, Safe T z s i l ∧ Safe T z s i k
  · obtain ⟨i,_,h₁,h₂⟩ := he
    refine le_trans (card_le_card ?_) (hc (z i))
    intro j hj
    obtain ⟨hj,h₃,h₄⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,meet h₃.1 h₁.1 h₄.1 h₂.1 hne⟩
  · have hz : {i ∈ I | Safe T z s i l ∧ Safe T z s i k} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => he ⟨i,mem_filter.mp hi⟩
    simp [hz]

def support (I : Finset α) (U : Finset (Pt F)) (g : Shear F)
    (z : α → Pt F) (s : α → F) (T : Finset F) :=
  touched I U (fun i l => Safe T z s i (act g l))

omit [Fintype F] in
theorem matched_count (U E : Finset (Pt F)) (g : Shear F) :
    #{l ∈ U | act g l ∈ E} ≤ #(matched U E g) := by
  apply card_le_card_of_injOn (fun l => (l,act g l))
  · intro l hl
    exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hl),rfl⟩
  · intro l _ k _ he
    exact (Prod.mk.inj he).1

theorem support_lower (I : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (U : Finset (Pt F)) (g : Shear F) {H b r : ℕ} (hc : Trimmed I z H)
    (hu : #U = 100*r) (hH : 100*#U*Fintype.card F*H ≤ b)
    (hg : #(matched U (exceptional I z s T b) g) < r) :
    90*b*#U ≤ 100*Fintype.card F*support I U g z s T := by
  let p := Fintype.card F
  let E := exceptional I z s T b
  let G := {l ∈ U | act g l ∉ E}
  have hcard : 99*#U ≤ 100*#G := by
    have he : #{l ∈ U | act g l ∈ E} < r := (matched_count U E g).trans_lt hg
    have hh : #{l ∈ U | act g l ∈ E} + #G = #U :=
      card_filter_add_card_filter_not (fun l => act g l ∈ E)
    omega
  have hp : 95*b*#G ≤ 100*p * (∑ l ∈ U, saves I z s T (act g l)) := by
    rw [mul_comm _ (#G),← smul_eq_mul,← sum_const,mul_sum]
    exact le_trans (sum_le_sum fun l hl => outside (mem_filter.mp hl).2)
      (sum_le_sum_of_subset (filter_subset _ _))
  have hmeet : ∑ l ∈ U, saves I z s T (act g l) ≤ support I U g z s T + (#U)^2*H := by
    apply union_lower I U (fun i l => Safe T z s i (act g l))
    exact fun a _ d _ ha => safe_intersections I z s T hc _ _ ((act_inj g).ne ha)
  have hh := Nat.mul_le_mul_left (100*p) hmeet
  have haux := Nat.mul_le_mul_left (#U) hH
  have hbound := Nat.mul_le_mul_left b hcard
  unfold p at *
  linarith [Nat.zero_le (b*#U)]

/-- The passing shears lie in two small projections. The test is performed
on all the retained sample points, but the proof may use a trimmed subset. -/
theorem local_cover (I A : Finset α) (z : α → Pt F) (s : α → F) (T : Finset F)
    (U : Finset (Pt F)) (b H W r R : ℕ)
    (hb : 0 < b) (hi : #I ≤ b) (hm : 99*b ≤ 100*#I) (hIA : I ⊆ A)
    (hc : Trimmed I z H) (hW : (Fintype.card F)^2*H ≤ b*W)
    (hu : #U = 100*r) (hH : 100*#U*Fintype.card F*H ≤ b) (hR : 4*R ≤ r^2) :
    ∃ (D : Finset F) (G : Finset (Pt F)),
      #D*R ≤ #U*(Fintype.card F*(10000*W+100*#T)) ∧
      #G*r^2 ≤ 2*R*(#U*(Fintype.card F*(10000*W+100*#T))) ∧
      ∀ g : Shear F, 100*Fintype.card F*support A U g z s T < 90*b*#U →
        g.1 ∈ D ∨ g.2 ∈ G := by
  have he := exceptional_bound I z s T b H W hb hi hm hc hW
  obtain ⟨D,G,hD,hG,hg⟩ := cover U (exceptional I z s T b) r R hR
  refine ⟨D,G,hD.trans (Nat.mul_le_mul_left _ he),
    hG.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)),?_⟩
  intro g hbad
  apply hg
  by_contra! hlow
  have hsub : support I U g z s T ≤ support A U g z s T :=
    card_le_card (filter_subset_filter _ hIA)
  exact (not_le_of_gt hbad) ((support_lower I z s T U g hc hu hH hlow).trans
    (Nat.mul_le_mul_left _ hsub))

end

end Geometry
end Bounty

/-!
# Deterministic selection by finite averaging

We sum weights over every ordered sample with replacement. A binary test
of sufficient density must pass a weaker threshold on the selected sample.
All tests share one sample, whose auxiliary cost is controlled.
-/

namespace Bounty

open Finset
namespace Samples

noncomputable section
open Classical

variable {b K p Y m : ℕ}
abbrev Draw (b K : ℕ) := Fin K → Fin b
def total (f : Fin b → ℕ) (x : Draw b K) := ∑ j, f (x j)
def Binary (f : Fin b → ℕ) := ∀ i, f i ≤ 1

theorem total_sum (f : Fin b → ℕ) (K : ℕ) :
    b * (∑ x : Draw b K, total f x) = b^K * K * ∑ i, f i := by
  have marginal (a : Fin K) :
      b * (∑ x : Draw b K, f (x a)) = b^K * ∑ i, f i := by
    let g := fun (j : Fin K) (r : Fin b) => if j = a then f r else 1
    have hx (x : Draw b K) : (∏ j, g j (x j)) = f (x a) := by simp [g]
    have hz (j : Fin K) : (∑ r, g j r) = if j = a then ∑ i, f i else b := by
      by_cases hj : j = a <;> simp [g,hj]
    have hu := Fintype.prod_sum (κ := fun _ : Fin K => Fin b) g
    simp only [hx,hz] at hu
    rw [← hu,← mul_prod_erase _ _ (mem_univ a),ite_eq_left rfl]
    have he : (∏ j ∈ univ.erase a, if j = a then ∑ i, f i else b) =
        ∏ _ ∈ univ.erase a, b := by
      refine prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    rw [he, mul_left_comm, mul_comm (∑ i, f i),mul_prod_erase _ (fun _ => b)
      (mem_univ a),prod_const,card_univ,Fintype.card_fin]
  unfold total
  rw [sum_comm,mul_sum]
  simp only [marginal,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  ring

def stake (m p : ℕ) (a : ℕ) :=
  Real.exp ((9:ℝ)*m/(20*p) - a*Real.log 2)

theorem stake_avg (hp : 0 < p) (f : Fin b → ℕ) (hf : Binary f)
    (hs : 90*b*m ≤ 100*p*∑ i, f i) :
    ∑ i, stake m p (f i) ≤ b := by
  let d := (9:ℝ)*m/(20*p)
  have he (i : Fin b) : stake m p (f i) = Real.exp d * (1 - (f i:ℝ)/2) := by
    unfold stake
    rw [Real.exp_sub]
    change Real.exp d / _ = _
    have hi := hf i
    rcases (show f i = 0 ∨ f i = 1 by omega) with h | h
    · simp [h]
    · rw [h,Nat.cast_one,one_mul,Real.exp_log (by norm_num)]
      ring
  have hd : (b:ℝ)*d ≤ (∑ i, (f i:ℝ))/2 := by
    have hr : 90*(b:ℝ)*m ≤ 100*p*∑ i, (f i:ℝ) := by exact_mod_cast hs
    unfold d
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  simp only [he,← mul_sum,sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  calc
    _ ≤ Real.exp d * ((b:ℝ) * Real.exp (-d)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos d).le
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d))
        (Nat.cast_nonneg (α := ℝ) b)]
    _ = _ := by rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem stake_high (hp : 0 < p) (hy : p ≤ Y) (f : Fin b → ℕ) (x : Draw b K)
    (hx : 10*p*total f x < 6*K*m) :
    Real.exp (K*(m:ℝ)/(40*Y)) ≤ ∏ j, stake m p (f (x j)) := by
  unfold stake
  rw [← Real.exp_sum,Real.exp_le_exp,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,← sum_mul,← Nat.cast_sum]
  have ht : 10*(p:ℝ)*total f x < 6*K*(m:ℝ) := by exact_mod_cast hx
  have hz : 0 < (Y:ℝ) := by exact_mod_cast hp.trans_le hy
  have hlo : (p:ℝ) ≤ Y := by exact_mod_cast hy
  change _ ≤ _ - (total f x:ℝ)*Real.log 2
  have hh := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (total f x))
  calc
    _ ≤ (K:ℝ)*m/(40*p) := by gcongr
    _ ≤ _ := by
      rw [le_sub_iff_add_le,← mul_div_assoc]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) p),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) m)]

def risk (K m p : ℕ) (f : Fin b → ℕ) : Finset (Draw b K) :=
  {x | 10*p*total f x < 6*K*m}

theorem risk_bound (f : Fin b → ℕ) (hf : Binary f) (hp : 0 < p) (hy : p ≤ Y)
    (hs : 90*b*m ≤ 100*p*∑ i, f i) :
    (#(risk K m p f):ℝ) * Real.exp (K*(m:ℝ)/(40*Y)) ≤ (b:ℝ)^K := by
  have hu : ∑ x : Draw b K, ∏ j, stake m p (f (x j)) =
      (∑ i, stake m p (f i))^K := by
    have h := Fintype.prod_sum (κ := fun _ : Fin K => Fin b)
      (fun _ i => stake m p (f i))
    rw [prod_const,card_univ,Fintype.card_fin] at h
    exact h.symm
  have hn (i : Fin b) : 0 ≤ stake m p (f i) := (Real.exp_pos _).le
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ x ∈ risk K m p f, ∏ j, stake m p (f (x j)) :=
      sum_le_sum fun x h => stake_high hp hy f x (mem_filter.mp h).2
    _ ≤ ∑ x : Draw b K, ∏ j, stake m p (f (x j)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prod_nonneg (fun _ _ => hn _))
    _ ≤ _ := by
      rw [hu]
      exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => hn _)) (stake_avg hp f hf hs) K

theorem pick (B : Finset (Draw b K)) (g : Fin b → ℕ) (hb : 0 < b)
    (hB : 100*#B ≤ b^K) :
    ∃ x : Draw b K, x ∉ B ∧ 99*b*total g x ≤ 100*K*∑ i, g i := by
  let T := (univ : Finset (Draw b K)) \ B
  have ht : #T + #B = b^K := by
    rw [show T = univ \ B from rfl,card_sdiff_add_card_eq_card (subset_univ _),card_univ,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have hpow : 0 < b^K := by positivity
  have hne : T.Nonempty := card_pos.mp (by omega)
  have he : ∑ x ∈ T, 99*b*total g x ≤ ∑ _ ∈ T, 100*K*∑ i, g i := by
    rw [← mul_sum,sum_const,smul_eq_mul]
    calc
      _ ≤ 99*b*(∑ x : Draw b K, total g x) :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
      _ = (99*b^K)*(K*∑ i,g i) := by
        rw [mul_assoc 99,total_sum]
        ring
      _ ≤ _ := by
        have ht' : 99*b^K ≤ #T*100 := by omega
        exact (Nat.mul_le_mul_right _ ht').trans_eq (by ring)
  obtain ⟨x,hx,h⟩ := exists_le_of_sum_le hne he
  exact ⟨x,(mem_sdiff.mp hx).2,h⟩

/-- Choose the same sample for every test and charge only a factor 100/99
on a separate nonnegative cost. -/
theorem sample {ι : Type} (I : Finset ι) (f : ι → Fin b → ℕ) (P : ι → ℕ)
    (m Y K : ℕ) (g : Fin b → ℕ) (hb : 0 < b) (hp : ∀ i ∈ I, 0 < P i ∧ P i ≤ Y)
    (hf : ∀ i ∈ I, Binary (f i))
    (hs : 100*(#I : ℝ) ≤ Real.exp (K*(m:ℝ)/(40*Y))) :
    ∃ x : Draw b K, 99*b*total g x ≤ 100*K*∑ j, g j ∧
      ∀ i ∈ I, 90*b*m ≤ 100*P i*∑ j, f i j → 6*K*m ≤ 10*P i*total (f i) x := by
  let R := {i ∈ I | 90*b*m ≤ 100*P i*∑ j, f i j}
  let bad := R.biUnion (fun i => risk K m (P i) (f i))
  let M := Real.exp (K*(m:ℝ)/(40*Y))
  have h1 : (#bad : ℝ)*M ≤ (#I : ℝ)*(b:ℝ)^K := by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show #bad ≤ ∑ i ∈ R, #(risk K m (P i) (f i)) from card_biUnion_le))
      (Real.exp_pos _).le) ?_
    rw [Nat.cast_sum,sum_mul]
    calc
      _ ≤ ∑ _ ∈ R, (b:ℝ)^K := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨hi,hr⟩ := mem_filter.mp hi
        exact risk_bound _ (hf i hi) (hp _ hi).1 (hp _ hi).2 hr
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _))
          (by positivity)
  have h2 : 100*#bad ≤ b^K := by
    have h₂ := mul_le_mul_of_nonneg_right hs (show 0 ≤ (b:ℝ)^K by positivity)
    have hh : 100*(#bad : ℝ) ≤ (b:ℝ)^K := by
      apply le_of_mul_le_mul_right _ (show 0 < M from Real.exp_pos _)
      change 100*(#I:ℝ)*(b:ℝ)^K ≤ M*(b:ℝ)^K at h₂
      linarith only [h1,h₂]
    exact_mod_cast hh
  obtain ⟨x,hx,hg⟩ := pick bad g hb h2
  refine ⟨x,hg,fun i hi hr => le_of_not_gt fun h => hx ?_⟩
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hr⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩

end

end Samples
end Bounty

/-!
# Two scales of sampling

A separate sample may be chosen at each origin, provided the recorded
data include enough information to evaluate all the empirical tests.
Each large record class uses one representative per prime to cover all
passing shears in that class. No intersections of exceptional sets occur.
-/

namespace Bounty

open Finset Samples Bounty.Geometry
namespace Encoding

noncomputable section
open Classical

abbrev Move (p : ℕ) := Shear (ZMod p)
abbrev Action := ∀ p : ℕ, ℕ → Move p
abbrev Rule := ℕ → ∀ p : ℕ, Move p → Prop

def pairs (U F : Finset ℕ) (h : ℕ → ℕ → Prop) : ℕ :=
  ∑ u ∈ U, ∑ p ∈ F, if h u p then 1 else 0

theorem pairs_le (U F : Finset ℕ) (h : ℕ → ℕ → Prop) :
    pairs U F h ≤ #U * #F := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => by rw [← card_filter]; exact card_filter_le _ _

theorem pairs_sub {U F S : Finset ℕ} {h k : ℕ → ℕ → Prop}
    (hs : F ⊆ S) (hk : ∀ u ∈ U, ∀ p ∈ F, h u p → k u p) :
    pairs U F h ≤ pairs U S k := by
  refine sum_le_sum fun u hu => ?_
  rw [← card_filter,← card_filter]
  refine card_le_card fun p hp => ?_
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hs hp,hk _ hu _ hp hf⟩

theorem pairs_flip (U F : Finset ℕ) (h : ℕ → ℕ → Prop) :
    pairs U F h = ∑ p ∈ F, #{u ∈ U | h u p} := by
  unfold pairs
  rw [sum_comm]
  simp only [card_filter]

theorem pairs_rows (U F : Finset ℕ) (h : ℕ → ℕ → Prop) :
    pairs U F h = ∑ u ∈ U, #{p ∈ F | h u p} := by simp only [pairs,card_filter]

def SmallLists (p d e : ℕ) (test : Move p → Prop) : Prop :=
  ∃ (D : Finset (ZMod p)) (G : Finset (Pt (ZMod p))),
    #D ≤ d ∧ #G ≤ e ∧ ∀ g, test g → g.1 ∈ D ∨ g.2 ∈ G

/-- Dispersal over every sufficiently large subset of the long interval.
The slack in the number of records is represented by L. -/
def Spread (U S : Finset ℕ) (actual : Action) (B L d e : ℕ) : Prop :=
  ∀ X ⊆ U, B ≤ L * #X →
    ∀ (D : ∀ p : ℕ, Finset (ZMod p)) (G : ∀ p : ℕ, Finset (Pt (ZMod p))),
      (∀ p ∈ S, #(D p) ≤ d ∧ #(G p) ≤ e) →
      1000000 * pairs X S (fun u p => (actual p u).1 ∈ D p ∨ (actual p u).2 ∈ G p) ≤
        #X * #S

variable {U S F : Finset ℕ} {actual : Action} {B L d e : ℕ}

theorem one_class (spread : Spread U S actual B L d e) (hs : F ⊆ S)
    (X : Finset ℕ) (hx : X ⊆ U) (hlarge : B ≤ L*#X)
    (reg : ℕ → ℕ → Prop) (test : Rule)
    (hcover : ∀ u ∈ U, ∀ p ∈ F, reg u p → SmallLists p d e (test u p))
    (same : ∀ u ∈ X, ∀ v ∈ X, ∀ p ∈ F, ∀ g, test u p g → test v p g) :
    1000000 * pairs X F (fun u p => reg u p ∧ test u p (actual p u)) ≤ #X*#S := by
  have hex (p : ℕ) : ∃ (D : Finset (ZMod p)) (G : Finset (Pt (ZMod p))),
      #D ≤ d ∧ #G ≤ e ∧ (p ∈ F → ∀ u ∈ X, reg u p → test u p (actual p u) →
        (actual p u).1 ∈ D ∨ (actual p u).2 ∈ G) := by
    by_cases h : p ∈ F ∧ ∃ v ∈ X, reg v p
    · obtain ⟨hp,v,hv,hreg⟩ := h
      obtain ⟨D,G,hD,hG,hk⟩ := hcover v (hx hv) p hp hreg
      exact ⟨D,G,hD,hG,fun _ u hu _ ht => hk _ (same u hu v hv p hp _ ht)⟩
    · refine ⟨∅,∅,by simp,by simp,fun hp u hu hr _ => ?_⟩
      exact False.elim (h ⟨hp,u,hu,hr⟩)
  choose D G hD hG hk using hex
  have ht := spread X hx hlarge D G (fun p _ => ⟨hD p,hG p⟩)
  refine (Nat.mul_le_mul_left _ (pairs_sub hs ?_)).trans ht
  exact fun u hu p hp hh => hk p hp u hu hh.1 hh.2

theorem recorded {ρ : Type} [DecidableEq ρ] (spread : Spread U S actual B L d e) (hs : F ⊆ S)
    (hu : #U ≤ B) (hl : 0 < L)
    (reg : ℕ → ℕ → Prop) (test : Rule)
    (hcover : ∀ u ∈ U, ∀ p ∈ F, reg u p → SmallLists p d e (test u p))
    (code : ℕ → ρ) (hc : 1000000 * #(U.image code) ≤ L)
    (same : ∀ u ∈ U, ∀ v ∈ U, code u = code v → ∀ p ∈ F, ∀ g, test u p g → test v p g) :
    1000000 * pairs U F (fun u p => reg u p ∧ test u p (actual p u)) ≤ 2*B*#S := by
  let X := fun a => {u ∈ U | code u = a}
  let good := fun u p => reg u p ∧ test u p (actual p u)
  have hpart (a : ρ) :
      L*(1000000 * pairs (X a) F good) ≤ L*(#(X a)*#S) + 1000000*(B*#S) := by
    have hx : X a ⊆ U := filter_subset _ _
    by_cases ha : B ≤ L*#(X a)
    · have he := one_class spread hs (X a) hx ha reg test hcover (by
        intro u hu' v hv
        exact same u (hx hu') v (hx hv) ((mem_filter.mp hu').2.trans (mem_filter.mp hv).2.symm))
      exact (Nat.mul_le_mul_left L he).trans (Nat.le_add_right _ _)
    · have hp : pairs (X a) F good ≤ #(X a)*#S :=
        (pairs_le _ _ _).trans (Nat.mul_le_mul_left _ (card_le_card hs))
      have hm : L*pairs (X a) F good ≤ B*#S := by
        exact (Nat.mul_le_mul_left _ hp).trans (by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (le_of_not_ge ha))
      linarith only [hm,Nat.zero_le (L*(#(X a)*#S))]
  have hsum := sum_le_sum (s := U.image code) fun a _ => hpart a
  have hpx : ∑ a ∈ U.image code, pairs (X a) F good = pairs U F good :=
    sum_fiberwise_of_maps_to (g := code) (fun _ hi => mem_image_of_mem _ hi) _
  have hcx : ∑ a ∈ U.image code, #(X a) = #U := by
    have he := sum_fiberwise_of_maps_to (g := code) (s := U) (t := U.image code)
      (fun _ hi => mem_image_of_mem _ hi) (fun _ => (1 : ℕ))
    simpa [X] using he
  rw [← mul_sum,← mul_sum,hpx,sum_add_distrib,← mul_sum,← sum_mul,hcx,
    sum_const,smul_eq_mul] at hsum
  change 1000000*pairs U F good ≤ _
  apply Nat.le_of_mul_le_mul_left _ hl
  have hm := Nat.mul_le_mul_right (B*#S) hc
  have he := Nat.mul_le_mul_right (L*#S) hu
  linarith

/-- If every missed large test is recorded, summing the empirical costs
forces many records to pass. -/
theorem packing (hbig : 99*B ≤ 100*#U) (hB : 0 < B)
    (hs : F ⊆ S) (reg : ℕ → ℕ → Prop) (ok : ℕ → ℕ → Prop)
    (hreg : 1000000 * pairs U S (fun u p => ¬reg u p) ≤ B*#S)
    (hok : 1000000 * pairs U F (fun u p => reg u p ∧ ok u p) ≤ 2*B*#S)
    (hcost : 594 * pairs U F (fun u p => ¬ok u p) ≤ 500*B*#F) :
    1000*#F ≤ #S := by
  have hu : #U*#F ≤ pairs U F (fun u p => ¬ok u p) +
      pairs U F (fun u p => reg u p ∧ ok u p) + pairs U S (fun u p => ¬reg u p) := by
    have hm := pairs_sub (U := U) (h := fun u p => ¬reg u p) (k := fun u p => ¬reg u p)
      hs (fun _ _ _ _ h => h)
    refine le_trans ?_ (Nat.add_le_add_left hm _)
    unfold pairs
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [show #F = ∑ _ ∈ F, 1 by simp,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases ha : ok u p <;> by_cases hb : reg u p <;> simp [ha,hb]
  have hz := Nat.mul_le_mul_right (#F) hbig
  apply Nat.le_of_mul_le_mul_left _ hB
  linarith [Nat.zero_le (B*#F),Nat.zero_le (B*#S)]

variable {b K Y m : ℕ}

abbrev Quiz (b : ℕ) := ℕ → ∀ p : ℕ, Move p → Fin b → ℕ

def charge (F : Finset ℕ) (f : Quiz b) (actual : Action) (u : ℕ) (i : Fin b) :=
  ∑ p ∈ F, p * f u p (actual p u) i

def full (f : Quiz b) (m : ℕ) : Rule :=
  fun u p g => 100*p*(∑ i, f u p g i) < 90*b*m

def short (x : ℕ → Draw b K) (f : Quiz b) (m : ℕ) : Rule :=
  fun u p g => 10*p*total (f u p g) (x u) < 6*K*m

def options (p : ℕ) : Finset (Move p) :=
  if _h : p = 0 then ∅ else
    let _ : NeZero p := ⟨_h⟩
    univ

theorem all_options (p : ℕ) (hp : 0 < p) (g : Move p) : g ∈ options p := by
  simp [options,hp.ne']

theorem option_count (p : ℕ) (hp : 0 < p) : #(options p) = p^3 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  rw [options,dite_eq_right hp.ne']
  simp only [card_univ, Move, Shear, Pt, Fintype.card_prod,ZMod.card]
  ring

theorem drawn (F : Finset ℕ) (f : Quiz b) (actual : Action) (K m Y : ℕ)
    (hb : 0 < b) (hp : ∀ p ∈ F, 0 < p ∧ p ≤ Y)
    (hf : ∀ u, ∀ p ∈ F, ∀ g, Binary (f u p g))
    (hs : 100*(Y:ℝ)^4 ≤ Real.exp (K*(m:ℝ)/(40*Y))) :
    ∃ x : ℕ → Draw b K, (∀ u, 99*b*total (charge F f actual u) (x u) ≤
      100*K*∑ i, charge F f actual u i) ∧
      ∀ u, ∀ p ∈ F, ∀ g, short x f m u p g → full f m u p g := by
  let I := F.sigma options
  have hsize : #I ≤ Y^4 := by
    have hF : #F ≤ Y := by
      have hz : F ⊆ Ioc 0 Y := fun p h => mem_Ioc.mpr (hp p h)
      simpa using card_le_card hz
    rw [show I = F.sigma options from rfl,card_sigma]
    calc
      _ ≤ ∑ _ ∈ F, Y^3 := by
        refine sum_le_sum fun p h => ?_
        rw [option_count _ (hp p h).1]
        exact Nat.pow_le_pow_left (hp p h).2 _
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact (Nat.mul_le_mul_right _ hF).trans_eq (by ring)
  have hpc (i : Sigma Move) (hi : i ∈ I) : 0 < i.1 ∧ i.1 ≤ Y :=
    hp _ (mem_sigma.mp hi).1
  have hfc (u : ℕ) (i : Sigma Move) (hi : i ∈ I) :
      Binary (f u i.1 i.2) := hf u _ (mem_sigma.mp hi).1 _
  have hc : 100 * (#I:ℝ) ≤ Real.exp (K*(m:ℝ)/(40*Y)) := by
    apply le_trans _ hs
    exact_mod_cast Nat.mul_le_mul_left 100 hsize
  choose x hx ha using fun u =>
    sample I (fun i => f u i.1 i.2) Sigma.fst m Y K (charge F f actual u) hb hpc (hfc u) hc
  refine ⟨x,hx,fun u p h g hz => ?_⟩
  exact lt_of_not_ge fun he => not_le_of_gt hz
    (ha u ⟨p,g⟩ (mem_sigma.mpr ⟨h,all_options p (hp p h).1 g⟩) he)

theorem empirical_cost (x : ℕ → Draw b K) (f : Quiz b)
    (hb : 0 < b) (hk : 0 < K) (hm : 0 < m)
    (hg : 2*(∑ u ∈ U, ∑ i, charge F f actual u i) ≤ B*b*m*#F)
    (hx : ∀ u, 99*b*total (charge F f actual u) (x u) ≤ 100*K*∑ i, charge F f actual u i) :
    594 * pairs U F (fun u p => ¬short x f m u p (actual p u)) ≤ 500*B*#F := by
  have hle (u : ℕ) : 6*K*m * (∑ p ∈ F, if ¬short x f m u p (actual p u) then 1 else 0) ≤
      10 * total (charge F f actual u) (x u) := by
    unfold total charge
    rw [sum_comm (s := univ) (t := F),mul_sum,mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [← mul_sum,← mul_assoc]
    split
    · next h => rw [mul_one]; exact le_of_not_gt h
    · rw [mul_zero]; exact Nat.zero_le _
  have h₁ := sum_le_sum (s := U) (fun u _ => hle u)
  rw [← mul_sum,← mul_sum] at h₁
  have h₂ := sum_le_sum (s := U) (fun u _ => hx u)
  rw [← mul_sum,← mul_sum] at h₂
  unfold pairs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b*K*m by positivity)
  linarith only [Nat.mul_le_mul_left (99*b) h₁,h₂,Nat.mul_le_mul_left (500*K) hg]

/-- A record must determine every short test, but the sample itself is
allowed to depend on the origin. -/
def Encodable (U F : Finset ℕ) (f : Quiz b) (m K L : ℕ) : Prop :=
  ∀ x : ℕ → Draw b K, ∃ code : ℕ → ℕ,
    1000000 * #(U.image code) ≤ L ∧
    ∀ u ∈ U, ∀ v ∈ U, code u = code v → ∀ p ∈ F, ∀ g,
      short x f m u p g → short x f m v p g

/-- Combining the two scales. The short result bounds the projections
of every family of passing shears. The long result rules out concentration
on these projections in each large record class. -/
theorem two_scales (f : Quiz b) (reg : ℕ → ℕ → Prop)
    (hs : F ⊆ S) (hu : #U ≤ B) (hbig : 99*B ≤ 100*#U) (hB : 0 < B)
    (hb : 0 < b) (hk : 0 < K) (hm : 0 < m) (hl : 0 < L)
    (hp : ∀ p ∈ F, 0 < p ∧ p ≤ Y) (hf : ∀ u, ∀ p ∈ F, ∀ g, Binary (f u p g))
    (hsample : 100*(Y:ℝ)^4 ≤ Real.exp (K*(m:ℝ)/(40*Y)))
    (hg : 2*(∑ u ∈ U, ∑ i, charge F f actual u i) ≤ B*b*m*#F)
    (hreg : 1000000 * pairs U S (fun u p => ¬reg u p) ≤ B*#S)
    (hcover : ∀ u ∈ U, ∀ p ∈ F, reg u p → SmallLists p d e (full f m u p))
    (spread : Spread U S actual B L d e)
    (enc : Encodable U F f m K L) :
    1000*#F ≤ #S := by
  obtain ⟨x,hx,ht⟩ := drawn F f actual K m Y hb hp hf hsample
  have hsmall (u : ℕ) (hu' : u ∈ U) (p : ℕ) (hp' : p ∈ F) (hr : reg u p) :
      SmallLists p d e (short x f m u p) := by
    obtain ⟨D,G,hD,hG,hh⟩ := hcover _ hu' _ hp' hr
    exact ⟨D,G,hD,hG,fun g hg' => hh _ (ht _ p hp' g hg')⟩
  obtain ⟨code,hc,hc'⟩ := enc x
  have he := recorded spread hs hu hl reg _ hsmall code hc hc'
  exact packing hbig hB hs reg (fun u p => short x f m u p (actual p u)) hreg he
    (empirical_cost x f hb hk hm hg hx)

theorem encodable_of_table {ρ : Type} (tab : Finset ρ)
    (row : ℕ → Fin b → ρ) (f : Quiz b)
    (hr : ∀ u ∈ U, ∀ i, row u i ∈ tab)
    (he : ∀ u ∈ U, ∀ v ∈ U, ∀ i j, row u i = row v j →
      ∀ p ∈ F, ∀ g, f u p g i = f v p g j)
    (hc : 1000000 * (#tab)^K ≤ L) : Encodable U F f m K L := by
  intro x
  let W := Fintype.piFinset (fun _ : Fin K => tab)
  let data := fun u (j : Fin K) => row u (x u j)
  let code := fun u => if h : data u ∈ W then (W.equivFin ⟨data u,h⟩).val else 0
  have hmem (u : ℕ) (hu : u ∈ U) : data u ∈ W :=
    Fintype.mem_piFinset.mpr (fun _ => hr u hu _)
  have hbound : U.image code ⊆ range (#W) := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    rw [mem_range]
    unfold code
    rw [dite_eq_left (hmem u hu)]
    exact Fin.isLt _
  have hw : #W = (#tab)^K := by
    rw [show W = Fintype.piFinset (fun _ : Fin K => tab) from rfl,
      Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  refine ⟨code,?_,?_⟩
  · have hn := card_le_card hbound
    rw [card_range,hw] at hn
    exact (Nat.mul_le_mul_left _ hn).trans hc
  · intro u hu v hv hh p hp g hg
    unfold code at hh
    rw [dite_eq_left (hmem u hu),dite_eq_left (hmem v hv)] at hh
    have heq : data u = data v := congrArg Subtype.val (W.equivFin.injective (Fin.ext hh))
    have htot : total (f u p g) (x u) = total (f v p g) (x v) :=
      sum_congr rfl fun j _ => he u hu v hv _ _ (congrFun heq j) p hp g
    unfold short at *
    rwa [← htot]

end

end Encoding
end Bounty

/-!
# From residue dispersion to the counting estimate

The forbidden slopes give disjoint hits. The short record stores four
entries for every sampled time, including the time itself. The theorem
`local_count` bounds the fraction of exceptional primes for one origin
from the precise local hypotheses `Dispersed` and `Ready`.
-/

namespace Bounty

open Finset ConvexPrimes Bands Bounty.Geometry Encoding Samples
namespace Paths

noncomputable section
open Classical

variable {q : ℕ → ℕ} {p J b i t H B : ℕ}

def Slope (q : ℕ → ℕ) (i t : ℕ) := gap q (i+t) - gap q i
def Height (q : ℕ → ℕ) (i t : ℕ) := q (i+t) - (q i + t*gap q i)

def point (q : ℕ → ℕ) (i p t : ℕ) : Pt (ZMod p) := (t,Height q i t)
def move (q : ℕ → ℕ) (i : ℕ) : Encoding.Action :=
  fun p t => (Slope q i t,point q i p t)

def residue (p : ℕ) (z : ℕ × ℕ) : Pt (ZMod p) := (z.1,z.2)

theorem inj_pool : Set.InjOn (residue p) ↑(pool p) := by
  intro a ha b hb he
  obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_product.mp hb
  have hx : (a.1:ZMod p) = b.1 := (Prod.mk.inj he).1
  have hy : (a.2:ZMod p) = b.2 := (Prod.mk.inj he).2
  rw [ZMod.natCast_eq_natCast_iff] at hx hy
  exact Prod.ext (hx.eq_of_lt_of_lt (mem_range.mp ha₁) (mem_range.mp hb₁))
    (hy.eq_of_lt_of_lt (mem_range.mp ha₂) (mem_range.mp hb₂))

theorem slope_formula (h : Valid q) (i t : ℕ) :
    gap q (i+t) = gap q i + Slope q i t :=
  (Nat.add_sub_of_le (h.gap_mono (Nat.le_add_right _ _))).symm

theorem height_formula (h : Valid q) (i t : ℕ) :
    q (i+t) = q i + t*gap q i + Height q i t :=
  (Nat.add_sub_of_le (h.secant i t).1).symm

theorem height_le (h : Valid q) (i t : ℕ) : Height q i t ≤ t * Slope q i t := by
  have hu := (h.secant i t).2
  rw [slope_formula h i t,mul_add] at hu
  unfold Height
  omega

theorem slope_add (h : Valid q) (i t a : ℕ) :
    Slope q i (t+a) = Slope q i t + Slope q (i+t) a := by
  have he := slope_formula h (i+t) a
  rw [add_assoc,slope_formula h i (t+a),slope_formula h i t] at he
  omega

theorem height_add (h : Valid q) (i t a : ℕ) :
    Height q i (t+a) = Height q i t + a * Slope q i t + Height q (i+t) a := by
  have he := height_formula h (i+t) a
  rw [add_assoc,height_formula h i (t+a),height_formula h i t,slope_formula h i t] at he
  linarith

theorem shifted_hit (h : Valid q) (i u r p : ℕ) [Fact p.Prime] (l : Pt (ZMod p)) :
    On (point q i p (u+r)) l ↔ On (point q (i+u) p r) (act (move q i p u) l) := by
  unfold On point act move
  simp only [point,height_add h, Nat.cast_add,Nat.cast_mul]
  constructor <;> intro hq <;> linear_combination hq

theorem on_block [Fact p.Prime] (h : Valid q) {z : ℕ × ℕ} (t a : ℕ) (ha : a < J)
    (ht : On (point q i p (t+a)) (residue p z)) : BlockHit q p J i t z := by
  refine ⟨a,ha,?_⟩
  change (Height q i (t+a):ZMod p) + ((t+a:ℕ):ZMod p)*z.1 + z.2 = 0 at ht
  rw [height_formula h i (t+a)]
  push_cast at *
  linear_combination ht

def forbidden (p J H : ℕ) : Finset (ZMod p) :=
  (Icc 1 J ×ˢ range (H*J^2+1)).image (fun a => -(a.2:ZMod p)*(a.1:ZMod p)⁻¹)

theorem forbidden_card : #(forbidden p J H) ≤ J*(H*J^2+1) := by
  refine card_image_le.trans ?_
  rw [card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel]

/-- The increments satisfy a one-sided bound out to the required radius. -/
def Calm (q : ℕ → ℕ) (i H W : ℕ) := ∀ a ≤ W, Slope q i a ≤ H*a

def Protected (q : ℕ → ℕ) (i p J H : ℕ) [Fact p.Prime] (M : ℕ → Prop) (l : Pt (ZMod p)) (t : ℕ) :=
  M t ∧ Safe (forbidden p J H) (point q i p) (fun u => (Slope q i u : ZMod p)) t l

theorem no_repeat [Fact p.Prime] (h : Valid q) (hj : J < p)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    {l : Pt (ZMod p)} (ht : Protected q i p J H M l t)
    {a : ℕ} (ha : 0 < a) (haj : a ≤ J) :
    ¬ On (point q i p (t+a)) l := by
  intro hon
  have he := (shifted_hit h i t a p l).mp hon
  have ht' := ht.2.1
  have hn : (a:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp
    (Nat.not_dvd_of_pos_of_lt ha (haj.trans_lt hj))
  have hx : Height q (i+t) a ≤ H*J^2 := by
    calc
      _ ≤ _ := height_le h _ _
      _ ≤ J*(H*J) := Nat.mul_le_mul haj ((hm t ht.1 a haj).trans (Nat.mul_le_mul_left _ haj))
      _ = _ := by ring
  have hh : l.1 + Slope q i t = -(Height q (i+t) a:ZMod p)*(a:ZMod p)⁻¹ := by
    rw [← div_eq_mul_inv,eq_div_iff hn]
    simp only [On,act,move,point] at he ht'
    linear_combination he - ht'
  apply ht.2.2
  rw [hh]
  exact mem_image.mpr ⟨(a,Height q (i+t) a),mem_product.mpr
    ⟨mem_Icc.mpr ⟨ha,haj⟩,mem_range.mpr (Nat.lt_succ_of_le hx)⟩,rfl⟩

theorem protected_count [Fact p.Prime] (h : Valid q) (hj : J < p)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    {z : ℕ × ℕ} (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    #{u ∈ U | Protected q i p J H M (residue p z) (u+r.val)} * J ≤ trials q p B J i z := by
  let L := {u ∈ U | Protected q i p J H M (residue p z) (u+r.val)}
  have spaced {u v : ℕ} (hu' : u ∈ L) (hv' : v ∈ L) (hlt : u < v) : u+J < v := by
    by_contra! hle
    have hh := no_repeat h hj hm (mem_filter.mp hu').2 (by omega : 0 < v-u) (by omega)
    rw [show u+r.val+(v-u) = v+r.val by omega] at hh
    exact hh (mem_filter.mp hv').2.2.1
  have hcard : #(L ×ˢ range J) = #L * J := by rw [card_product,card_range]
  rw [← hcard]
  refine card_le_card_of_injOn (fun x => x.1 + r.val - x.2) ?_ ?_
  · rintro ⟨u,a⟩ hx
    obtain ⟨hl,ha⟩ := mem_product.mp hx
    have hU := hu u (mem_filter.mp hl).1
    have ha' := mem_range.mp ha
    change (u+r.val-a) ∈ _
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),on_block h _ a ha' ?_⟩
    rw [Nat.sub_add_cancel (by omega : a ≤ u+r.val)]
    exact (mem_filter.mp hl).2.2.1
  · rintro ⟨u,a⟩ hx ⟨v,c⟩ hy he
    obtain ⟨hu',ha⟩ := mem_product.mp hx
    obtain ⟨hv',hc⟩ := mem_product.mp hy
    have hu₁ := hu u (mem_filter.mp hu').1
    have hv₁ := hu v (mem_filter.mp hv').1
    have ha' := mem_range.mp ha
    have hc' := mem_range.mp hc
    change u+r.val-a = v+r.val-c at he
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have := spaced hu' hv' huv
      omega
    · have : a = c := by omega
      rw [this]
    · have := spaced hv' hu' hvu
      omega

def segment (q : ℕ → ℕ) (i b : ℕ) (p : ℕ) (r : Fin b) := point q i p r.val
def mark (q : ℕ → ℕ) (i b : ℕ) (p : ℕ) (r : Fin b) := (Slope q i r.val : ZMod p)
def allowed (b : ℕ) (M : ℕ → Prop) (u : ℕ) : Finset (Fin b) := {r | M (u+r.val)}

abbrev Family := ∀ p : ℕ, Finset (Pt (ZMod p))

def query (q : ℕ → ℕ) (i b J H : ℕ) (M : ℕ → Prop) (A : Family) : Quiz b :=
  fun u p g r =>
    if hp : p.Prime then
      let _ : Fact p.Prime := ⟨hp⟩
      if M (u+r.val) ∧ ∃ l ∈ A p, Safe (forbidden p J H) (segment q (i+u) b p)
        (mark q (i+u) b p) r (act g l) then 1 else 0
    else 0

theorem query_binary (q : ℕ → ℕ) (i b J H : ℕ) (M : ℕ → Prop) (A : Family)
    (u p : ℕ) (g : Move p) : Binary (query q i b J H M A u p g) := by
  intro r
  unfold query
  split
  · dsimp only
    split <;> decide
  · decide

theorem query_sum [Fact p.Prime] (q : ℕ → ℕ) (i b J H : ℕ) (M : ℕ → Prop)
    (A : Family) (u : ℕ) (g : Move p) :
    (∑ r, query q i b J H M A u p g r) =
    support (allowed b M u) (A p) g (segment q (i+u) b p) (mark q (i+u) b p)
      (forbidden p J H) := by
  unfold query support touched
  simp only [dite_eq_left (Fact.out : p.Prime),← card_filter]
  apply congrArg card
  ext r
  simp only [allowed,mem_filter,mem_univ,true_and]

theorem query_on [Fact p.Prime] (h : Valid q) (M : ℕ → Prop) (A : Family)
    (u : ℕ) (r : Fin b) :
    query q i b J H M A u p (move q i p u) r ≤
      ∑ l ∈ A p, if Protected q i p J H M l (u+r.val) then 1 else 0 := by
  unfold query
  rw [dite_eq_left (Fact.out : p.Prime)]
  dsimp only
  split
  · next he =>
      obtain ⟨hm,l,hl,hon,hs⟩ := he
      have hz : Protected q i p J H M l (u+r.val) := by
        refine ⟨hm,(shifted_hit h i u r.val p l).mpr hon,?_⟩
        dsimp only
        rw [slope_add h,Nat.cast_add,← add_assoc]
        exact hs
      rw [← card_filter]
      exact card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hz⟩⟩
  · exact Nat.zero_le _

def Missed (q : ℕ → ℕ) (i B J p : ℕ) (l : Pt (ZMod p)) : Prop :=
  ∃ z ∈ pool p, residue p z = l ∧ 2*p*trials q p B J i z < B*J

theorem one_miss [Fact p.Prime] (h : Valid q) (hj : J < p) (hj' : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    {l : Pt (ZMod p)} (hd : Missed q i B J p l)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    2*p*(∑ u ∈ U, if Protected q i p J H M l (u+r.val) then 1 else 0) ≤ B := by
  obtain ⟨z,_,rfl,hz⟩ := hd
  rw [← card_filter]
  apply Nat.le_of_mul_le_mul_right _ hj'
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (protected_count h hj hm U hu r)).trans hz.le

theorem group_cost (h : Valid q) (hp : p.Prime) (hj : J < p) (hj' : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    (A : Family) (hd : ∀ l ∈ A p, Missed q i B J p l)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    2 * (∑ u ∈ U, p * query q i b J H M A u p (move q i p u) r) ≤ B * #(A p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← mul_sum,← mul_assoc]
  refine (Nat.mul_le_mul_left _ (sum_le_sum fun u (_hu : u ∈ U) => query_on h M A u r)).trans ?_
  rw [sum_comm,mul_sum,mul_comm B,← smul_eq_mul (#(A p)) B,← sum_const]
  exact sum_le_sum fun l hl => one_miss h hj hj' hm (hd l hl) U hu r

theorem total_cost (h : Valid q) {F : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ F, p.Prime ∧ J < p) (hj : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    (A : Family) (hd : ∀ p ∈ F, ∀ l ∈ A p, Missed q i B J p l) (ha : ∀ p ∈ F, #(A p) = m)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) :
    2*(∑ u ∈ U, ∑ r, charge F (query q i b J H M A) (move q i) u r) ≤ B*b*m*#F := by
  unfold charge
  rw [sum_comm,mul_sum]
  have hh (r : Fin b) :
      2*(∑ u ∈ U, ∑ p ∈ F, p * query q i b J H M A u p (move q i p u) r) ≤ #F*(B*m) := by
    rw [sum_comm,mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun p h' => ?_
    exact (group_cost h (hp p h').1 (hp p h').2 hj hm A (hd p h') U hu r).trans_eq
      (by rw [ha p h'])
  refine (sum_le_sum (fun r _ => hh r)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

/-- For a fixed origin and prime, retain 99 percent of the short
times with a cap on all plane atoms. -/
def Regular (q : ℕ → ℕ) (i b W : ℕ) (M : ℕ → Prop) (u p : ℕ) :=
  ∃ I ⊆ allowed b M u, 99*b ≤ 100*#I ∧
    ∀ x, p^2 * #{r ∈ I | segment q (i+u) b p r = x} ≤ b*W

theorem list_bound (p W r R d e : ℕ)
    (hp : p.Prime) (hb : 0 < b) (hr : 4*R ≤ r^2) (hw : 100*(100*r)*W ≤ p)
    (hD : 100*r*(p*(10000*W + 100*(J*(H*J^2+1)))) ≤ d*R)
    (hG : 2*R*(100*r*(p*(10000*W + 100*(J*(H*J^2+1))))) ≤ e*r^2)
    (hR : 0 < R) (hr' : 0 < r)
    (M : ℕ → Prop) (A : Family) (ha : #(A p) = 100*r) (u : ℕ)
    (hreg : Regular q i b W M u p) :
    SmallLists p d e (full (query q i b J H M A) (100*r) u p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨I,hi,hm,hc⟩ := hreg
  let cap := b*W / p^2
  have hpp := hp.pos
  have hc' : Trimmed I (segment q (i+u) b p) cap := by
    intro x
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < p^2)).mpr
    rw [mul_comm]
    refine le_trans (le_of_eq ?_) (hc x)
    congr 2
    exact filter_congr_decidable _ _ _
  have hcap : p^2 * cap ≤ b*W := Nat.mul_div_le _ _
  have hi' : #I ≤ b := by simpa using I.card_le_univ
  have hh : 100*#(A p)*p*cap ≤ b := by
    rw [ha]
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    calc
      _ = 100*(100*r)*(p^2*cap) := by ring
      _ ≤ 100*(100*r)*(b*W) := Nat.mul_le_mul_left _ hcap
      _ ≤ _ := by linarith only [Nat.mul_le_mul_left b hw]
  have hf := local_cover I (allowed b M u) (segment q (i+u) b p) (mark q (i+u) b p)
    (forbidden p J H) (A p) b cap W r R hb hi' hm hi hc'
    (by rw [ZMod.card]; exact hcap) ha (by rw [ZMod.card];exact hh) hr
  rw [ZMod.card,ha] at hf
  obtain ⟨D,G,h₁,h₂,hh'⟩ := hf
  have haux := Nat.mul_le_mul_left (100*r) (Nat.mul_le_mul_left p
    (Nat.add_le_add_left (Nat.mul_le_mul_left 100 (forbidden_card (p := p) (J := J) (H := H)))
      (10000*W)))
  refine ⟨D,G,Nat.le_of_mul_le_mul_right (h₁.trans (haux.trans hD)) hR,
    Nat.le_of_mul_le_mul_right (h₂.trans ((Nat.mul_le_mul_left _ haux).trans hG))
      (by positivity),?_⟩
  intro g ht
  unfold full at ht
  rw [query_sum] at ht
  exact hh' g ht

abbrev Item (b : ℕ) := Fin b × ℕ × ℕ × Bool

def item (q : ℕ → ℕ) (i b : ℕ) (M : ℕ → Prop) (u : ℕ) (r : Fin b) : Item b :=
  (r,Height q (i+u) r.val,Slope q (i+u) r.val,decide (M (u+r.val)))

def table (b H : ℕ) : Finset (Item b) :=
  univ ×ˢ (range (H*b^2+1) ×ˢ (range (H*b+1) ×ˢ univ))

def lengthBound (b H : ℕ) := b*((H*b^2+1)*((H*b+1)*2))

theorem item_mem (h : Valid q) (u : ℕ) (M : ℕ → Prop) (r : Fin b)
    (hu : Calm q (i+u) H b) : item q i b M u r ∈ table b H := by
  have hv : Slope q (i+u) r.val ≤ H*b :=
    (hu _ r.isLt.le).trans (Nat.mul_le_mul_left _ r.isLt.le)
  have hz : Height q (i+u) r.val ≤ H*b^2 :=
    (height_le h _ _).trans ((Nat.mul_le_mul r.isLt.le hv).trans_eq (by ring))
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv),mem_univ _⟩⟩⟩

theorem item_determines {u v : ℕ} {r t : Fin b} {M : ℕ → Prop}
    (he : item q i b M u r = item q i b M v t) (p J H : ℕ) (A : Family) (g : Move p) :
    query q i b J H M A u p g r = query q i b J H M A v p g t := by
  simp only [item,Prod.mk.injEq] at he
  obtain ⟨rfl,hh,hs,hc⟩ := he
  have hm : M (u+r.val) ↔ M (v+r.val) := by
    rw [← decide_eq_true_iff (p := M (u+r.val)),← decide_eq_true_iff (p := M (v+r.val)), hc]
  unfold query
  by_cases hp : p.Prime
  · simp only [dite_eq_left hp,Safe,segment,mark,point,hh,hs,hm]
    congr 1
  · simp [hp]

theorem query_encodable (h : Valid q) {U F : Finset ℕ} {K L m : ℕ}
    (M : ℕ → Prop) (A : Family) (hu : ∀ u ∈ U, Calm q (i+u) H b)
    (hl : 1000000*(lengthBound b H)^K ≤ L) :
    Encoding.Encodable U F (query q i b J H M A) m K L := by
  refine encodable_of_table (table b H) (item q i b M) _
    (fun u hh r => item_mem h u M r (hu u hh))
    (fun u _ v _ r t he p _ g => item_determines he p J H A g) ?_
  simpa only [table,card_product,card_univ,card_range,Fintype.card_fin,Fintype.card_bool,
    lengthBound] using hl

structure Plan where
  band : Finset ℕ
  Y : ℕ
  B : ℕ
  b : ℕ
  J : ℕ
  K : ℕ
  r : ℕ
  W : ℕ
  R : ℕ
  L : ℕ
  d : ℕ
  e : ℕ

structure Ready (P : Plan) (H : ℕ) : Prop where
  posB : 0 < P.B
  posb : 0 < P.b
  posJ : 0 < P.J
  posK : 0 < P.K
  posr : 0 < P.r
  posR : 0 < P.R
  posL : 0 < P.L
  numbers : ∀ p ∈ P.band, p.Prime ∧ P.J < p ∧ p ≤ P.Y
  many : 4*P.R ≤ P.r^2
  overlap : ∀ p ∈ P.band, 100*(100*P.r)*P.W ≤ p
  slopes : ∀ p ∈ P.band, 100*P.r*(p*(10000*P.W+100*(P.J*(H*P.J^2+1)))) ≤ P.d*P.R
  planes : ∀ p ∈ P.band,
    2*P.R*(100*P.r*(p*(10000*P.W+100*(P.J*(H*P.J^2+1))))) ≤ P.e*P.r^2
  light : ∀ p ∈ P.band, 1+(100*(P.r:ℝ)) ≤ (p:ℝ)^(92/100:ℝ)
  sample : 100*(P.Y:ℝ)^4 ≤ Real.exp (P.K*(100*P.r:ℝ)/(40*P.Y))
  coding : 1000000 * (lengthBound P.b H)^P.K ≤ P.L

def Dispersed (q : ℕ → ℕ) (i H : ℕ) (P : Plan) : Prop :=
  ∃ (U : Finset ℕ) (M : ℕ → Prop),
    #U ≤ P.B ∧ 99*P.B ≤ 100*#U ∧
    (∀ u ∈ U, P.J ≤ u ∧ u+P.b ≤ P.B) ∧
    (∀ u ∈ U, Calm q (i+u) H P.b) ∧
    (∀ t, M t → Calm q (i+t) H P.J) ∧
    1000000 * pairs U P.band (fun u p => ¬Regular q i P.b P.W M u p) ≤ P.B*#P.band ∧
    Spread U P.band (move q i) P.B P.L P.d P.e

theorem missed_few (h : Valid q) {P : Plan} (ok : Ready P H) (dis : Dispersed q i H P)
    {F : Finset ℕ} (hs : F ⊆ P.band) (A : Family)
    (ha : ∀ p ∈ F, #(A p) = 100*P.r) (hd : ∀ p ∈ F, ∀ l ∈ A p, Missed q i P.B P.J p l) :
    1000 * #F ≤ #P.band := by
  obtain ⟨U,M,hu,hbig,hU,hc,hm,hreg,hsp⟩ := dis
  have hp (p : ℕ) (h' : p ∈ F) := ok.numbers p (hs h')
  have hr : 0 < 100*P.r := Nat.mul_pos (by decide) ok.posr
  have hx : 100*(P.Y:ℝ)^4 ≤ Real.exp (P.K*((↑(100*P.r)):ℝ)/(40*P.Y)) := by
    push_cast
    exact ok.sample
  refine two_scales (query q i P.b P.J H M A) (Regular q i P.b P.W M)
    hs hu hbig ok.posB ok.posb ok.posK hr ok.posL
    (fun p hh => ⟨(hp p hh).1.pos,(hp p hh).2.2⟩)
    (fun u p _ g => query_binary _ _ _ _ _ _ _ u p g) hx
    (total_cost h (fun p hh => ⟨(hp p hh).1,(hp p hh).2.1⟩) ok.posJ hm A hd ha U hU)
    hreg ?_ hsp (query_encodable h M A hc ok.coding)
  intro u _ p hh
  exact list_bound p _ _ _ _ _ (hp _ hh).1 ok.posb ok.many (ok.overlap _ (hs hh))
    (ok.slopes _ (hs hh)) (ok.planes _ (hs hh)) ok.posR ok.posr M A (ha _ hh) u

theorem local_count (h : Valid q) {P : Plan} (ok : Ready P H) {n : ℕ} (i : Fin n)
    (hi : i.val+P.B+P.J ≤ n) (dis : Dispersed q (Bounty.Cycle.index i) H P) :
    1000 * #{p ∈ P.band | ¬ Few q P.B P.J p i} ≤ #P.band := by
  let F := {p ∈ P.band | ¬ Few q P.B P.J p i}
  let o := Bounty.Cycle.index i
  have hex (p : ℕ) (hp : p ∈ F) : ∃ a : Finset (Pt (ZMod p)),
      #a = 100*P.r ∧ ∀ l ∈ a, Missed q o P.B P.J p l := by
    · obtain ⟨hp',hf⟩ := mem_filter.mp hp
      have hne : 100*P.r ≤ #(poor q p P.B P.J i) := by
        by_contra! hlt
        apply hf
        unfold Few
        refine le_trans ?_ (ok.light p hp')
        exact add_le_add le_rfl (by exact_mod_cast hlt.le)
      obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hne
      have hs : T ⊆ pool p := hT.trans (filter_subset _ _)
      refine ⟨T.image (residue p),?_,?_⟩
      · rw [card_image_iff.mpr (inj_pool.mono (Finset.coe_subset.mpr hs))]
        exact ht
      · intro l hl
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
        have hno := (mem_filter.mp (hT hz)).2
        exact ⟨z,hs hz,rfl,lt_of_not_ge fun he => hno ⟨hi,he⟩⟩
  choose! A hA hB using hex
  exact missed_few h ok dis (filter_subset _ _) A hA hB

end

end Paths
end Bounty

/-!
# Controlling the origins on both intervals

We prove the one-sided maximal inequality, discard large drift and
boundary origins, and deduce the local dispersion conditions from two
estimates for residue lists. The short estimate is needed only on the
retained points.
-/

namespace Bounty

open Finset ConvexPrimes Bands Bounty.Cycle Paths
namespace Intervals

noncomputable section
open Classical

variable {q : ℕ → ℕ} {n C h B : ℕ}

/-- A one-sided sum of translated differences, cut off before the end. -/
theorem shift_sum (f : ℕ → ℕ) (hf : Monotone f) (n h : ℕ) :
    (∑ i ∈ range (n-h), (f (i+h) - f i)) ≤ h*f n := by
  by_cases hh : h ≤ n
  · have h₁ := sum_range_add f h (n-h)
    have h₂ := sum_range_add f (n-h) h
    rw [Nat.add_sub_of_le hh] at h₁
    rw [Nat.sub_add_cancel hh] at h₂
    have hs : ∑ i ∈ range (n-h), (f (i+h) - f i) + ∑ i ∈ range (n-h), f i =
        ∑ i ∈ range (n-h), f (h+i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.sub_add_cancel (hf (Nat.le_add_right _ _)),add_comm i h]
    have hu : ∑ i ∈ range h, f (n-h+i) ≤ h*f n := by
      apply le_trans (sum_le_sum (g := fun _ => f n) (fun i hi => hf (by
        have := mem_range.mp hi
        omega)))
      simp
    omega
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hh)]

theorem large_drift (h : Valid q) (hc : 0 < C) (hb : 0 < B) (hd : gap q (n+n) ≤ C*n) :
    1000 * #{i ∈ range (n-4*B) | 4000*C*B < Slope q (n+i) (4*B)} ≤ n := by
  let X := {i ∈ range (n-4*B) | 4000*C*B < Slope q (n+i) (4*B)}
  have hs : ∑ i ∈ range (n-4*B), Slope q (n+i) (4*B) ≤ (4*B)*(C*n) := by
    have hf : Monotone (fun i => gap q (n+i)) :=
      h.gap_mono.comp (fun _ _ h' => Nat.add_le_add_left h' _)
    have he := (shift_sum _ hf n (4*B)).trans (Nat.mul_le_mul_left _ hd)
    simpa only [Slope,add_assoc] using he
  have hr : #X * (4000*C*B) ≤ (4*B)*(C*n) := by
    rw [← smul_eq_mul,← sum_const]
    refine (sum_le_sum fun i hi => ((mem_filter.mp hi).2.le :
      4000*C*B ≤ Slope q (n+i) (4*B))).trans ?_
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans hs
  change 1000 * #X ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*C*B by positivity)
  linarith

def BadOrigin (q : ℕ → ℕ) (B C : ℕ) (a : Fin n) : Prop :=
  ¬(a.val+4*B < n ∧ Slope q (index a) (4*B) ≤ 4000*C*B)

theorem bad_origins (h : Valid q) (hc : 0 < C) (hb : 0 < B) (hd : gap q (n+n) ≤ C*n)
    (hn : 4000*B ≤ n) :
    1000 * #{a ∈ (univ : Finset (Fin n)) | BadOrigin q B C a} ≤ 2*n := by
  let X := {i ∈ range (n-4*B) | 4000*C*B < Slope q (n+i) (4*B)}
  let R := Ico (n-4*B) n
  have hb' : #{a ∈ (univ : Finset (Fin n)) | BadOrigin q B C a} ≤ #(X ∪ R) := by
    refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ he => Fin.ext he)
    intro a ha
    have hv := (mem_filter.mp ha).2
    unfold BadOrigin index at hv
    by_cases he : a.val+4*B < n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),lt_of_not_ge
        (fun hm => hv ⟨he,hm⟩)⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,a.isLt⟩)
  have hsum := hb'.trans (card_union_le _ _)
  have hr : #R ≤ 4*B := by unfold R; rw [Nat.card_Ico]; omega
  have hl : 1000*#X ≤ n := large_drift h hc hb hd
  omega

/-- There is no limiting argument here. This is a finite double count. -/
theorem count (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    {P : Plan} {H : ℕ} (ok : Ready P H) (hn : 4000*P.B ≤ n) (hj : P.J ≤ P.B)
    (local_statement : ∀ a : Fin n, a.val+4*P.B < n →
      Slope q (index a) (4*P.B) ≤ 4000*C*P.B → Dispersed q (index a) H P) :
    200 * (∑ p ∈ P.band, failures q n P.B P.J p) ≤ n * #P.band := by
  let f := fun a : Fin n => #{p ∈ P.band | ¬ Few q P.B P.J p a}
  have hs : ∑ p ∈ P.band, failures q n P.B P.J p = ∑ a, f a := by
    simp only [f,failures,card_filter]
    rw [sum_comm]
  have he (a : Fin n) :
      1000*f a ≤ #P.band + if BadOrigin q P.B C a then 1000*#P.band else 0 := by
    split
    · exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
    · next hx =>
        obtain ⟨ha,hm⟩ := not_not.mp hx
        rw [add_zero]
        exact local_count h ok a (by omega) (local_statement a ha hm)
  have hh := sum_le_sum (s := univ) fun a _ => he a
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul] at hh
  rw [hs]
  have hu := Nat.mul_le_mul_right (#P.band) (bad_origins h hc ok.posB hd hn)
  linarith [Nat.zero_le (n * #P.band)]

/-- A one-sided maximal inequality for monotone sequences. -/
theorem maximal (f : ℕ → ℕ) (hf : Monotone f) (bad : ℕ → Prop)
    (c W : ℕ) (hbad : ∀ t, bad t → ∃ h, 0 < h ∧ h ≤ W ∧ f t + c*h ≤ f (t+h))
    (N i : ℕ) :
    f i + (∑ k ∈ range N, if bad (i+k) then c else 0) ≤ f (i+N+W) := by
  induction N using Nat.strong_induction_on generalizing i with
  | h N ih =>
    by_cases hN : N = 0
    · subst N
      simpa using hf (Nat.le_add_right i W)
    have split_at (m : ℕ) (hm : 0 < m) (hm' : m ≤ N)
        (he : f i + (∑ k ∈ range m, if bad (i+k) then c else 0) ≤ f (i+m)) :
        f i + (∑ k ∈ range N, if bad (i+k) then c else 0) ≤ f (i+N+W) := by
      have hh := ih (N-m) (by omega) (i+m)
      rw [show i+m+(N-m)+W = i+N+W by omega] at hh
      have ha := sum_range_add (fun k => if bad (i+k) then c else 0) m (N-m)
      rw [Nat.add_sub_of_le hm'] at ha
      simp only [← Nat.add_assoc] at ha
      omega
    by_cases hi : bad i
    · obtain ⟨m,hm,hw,he⟩ := hbad i hi
      have part (r : ℕ) : (∑ k ∈ range r, if bad (i+k) then c else 0) ≤ c*r := by
        refine (sum_le_sum (g := fun _ => c) fun k _ => ?_).trans_eq ?_
        · split <;> omega
        · rw [sum_const,smul_eq_mul,card_range,mul_comm]
      by_cases hm' : m ≤ N
      · exact split_at m hm hm' ((Nat.add_le_add_left (part m) _).trans he)
      · have hs := hf (show i+m ≤ i+N+W by omega)
        have ha := (part N).trans (Nat.mul_le_mul_left c (le_of_not_ge hm'))
        omega
    · apply split_at 1 (by omega) (by omega)
      simpa [hi] using hf (Nat.le_succ i)

def limit (C : ℕ) := 10^12*(4000*C)
def mask (q : ℕ → ℕ) (o C B t : ℕ) := Calm q (o+t) (limit C) (2*B)
def discarded (q : ℕ → ℕ) (o C B : ℕ) :=
  {t ∈ range (2*B) | ¬mask q o C B t}

theorem mask_bound (h : Valid q) (hc : 0 < C) {o : ℕ}
    (hs : Slope q o (4*B) ≤ 4000*C*B) :
    10^12 * #(discarded q o C B) ≤ B := by
  let f := fun t => gap q (o+t)
  let bad := fun t => ¬mask q o C B t
  have hf : Monotone f := h.gap_mono.comp (fun _ _ h' => Nat.add_le_add_left h' _)
  have hb (t : ℕ) (ht : bad t) : ∃ r, 0 < r ∧ r ≤ 2*B ∧ f t + limit C*r ≤ f (t+r) := by
    unfold bad mask Calm at ht
    push Not at ht
    obtain ⟨r,hr,hbad⟩ := ht
    have hpos : 0 < r := by
      by_contra! ha
      have hz : r = 0 := by omega
      simp [hz,Slope] at hbad
    refine ⟨r,hpos,hr,?_⟩
    unfold f
    rw [← add_assoc,slope_formula h (o+t) r]
    exact Nat.add_le_add_left hbad.le _
  have hm := maximal f hf bad (limit C) (2*B) hb (2*B) 0
  simp only [zero_add] at hm
  have he : (∑ x ∈ range (2*B), if bad x then limit C else 0) = #(discarded q o C B)*limit C := by
    unfold discarded
    rw [card_filter,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    unfold bad
    split <;> simp only [one_mul,zero_mul]
  rw [he] at hm
  change gap q (o+0) + #(discarded q o C B) * limit C ≤ gap q (o+(2*B+2*B)) at hm
  rw [Nat.add_zero, show 2*B+2*B = 4*B by omega,slope_formula h o (4*B)] at hm
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4000*C by positivity)
  unfold limit at hm
  linarith

def centers (q : ℕ → ℕ) (o C : ℕ) (P : Plan) :=
  {u ∈ range P.B | P.J ≤ u ∧ u+P.b ≤ P.B ∧ mask q o C P.B u}

theorem centers_bounds {o : ℕ} {P : Plan} (hh : 1000 * (P.J+P.b) ≤ P.B)
    (hd : 10^12 * #(discarded q o C P.B) ≤ P.B) :
    #(centers q o C P) ≤ P.B ∧ 99*P.B ≤ 100*#(centers q o C P) := by
  constructor
  · exact (card_filter_le _ _).trans (card_range _).le
  · have hsub : range P.B ⊆ centers q o C P ∪ (range P.J ∪ Ico (P.B-P.b) P.B ∪
        discarded q o C P.B) := by
      intro u hu
      have hlt := mem_range.mp hu
      by_cases h₁ : u < P.J
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_range.mpr h₁)))
      by_cases h₂ : P.B < u+P.b
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,hlt⟩)))
      by_cases h₃ : mask q o C P.B u
      · exact mem_union_left _ (mem_filter.mpr ⟨hu,by omega,by omega,h₃⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_range.mpr (by omega),h₃⟩))
    have hl := (card_le_card hsub).trans (card_union_le _ _)
    have hh₁ := card_union_le (range P.J) (Ico (P.B-P.b) P.B)
    have hh₂ := card_union_le (range P.J ∪ Ico (P.B-P.b) P.B) (discarded q o C P.B)
    rw [card_range,Nat.card_Ico] at hh₁
    rw [card_range] at hl
    omega

theorem missing_sum {o : ℕ} {P : Plan} :
    ∑ u ∈ centers q o C P, #{r ∈ (univ : Finset (Fin P.b)) | ¬mask q o C P.B (u+r.val)}
      ≤ P.b * #(discarded q o C P.B) := by
  simp only [card_filter]
  rw [sum_comm]
  have he : P.b * #(discarded q o C P.B) = ∑ _ : Fin P.b, #(discarded q o C P.B) := by simp
  rw [he]
  refine sum_le_sum fun r _ => ?_
  rw [← card_filter]
  unfold discarded
  refine card_le_card_of_injOn (fun u => u + r.val) ?_ (fun _ _ _ _ he => Nat.add_right_cancel he)
  intro u hu
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
  have h₃ := mem_range.mp (mem_filter.mp h₁).1
  have h₄ := (mem_filter.mp h₁).2.2.1
  exact mem_filter.mpr ⟨mem_range.mpr (show u+r.val < 2*P.B by omega),h₂⟩

/-- Large atoms and the times lying above them. -/
def fiber (q : ℕ → ℕ) (o : ℕ) (P : Plan) (p u : ℕ) (z : Bounty.Geometry.Pt (ZMod p)) :=
  {r ∈ allowed P.b (mask q o C P.B) u | segment q (o+u) P.b p r = z}

def thick (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ) :=
  {z ∈ (allowed P.b (mask q o C P.B) u).image (segment q (o+u) P.b p) |
    P.b*P.W < p^2 * #(fiber (C := C) q o P p u z)}

def costAt (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ)
    (G : Finset (Bounty.Geometry.Pt (ZMod p))) :=
  #{r ∈ allowed P.b (mask q o C P.B) u | segment q (o+u) P.b p r ∈ G}

theorem thick_card (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ) (hb : 0 < P.b) :
    #(thick q o C P u p)*P.W ≤ p^2 := by
  let a := allowed P.b (mask q o C P.B) u
  let z := segment q (o+u) P.b p
  let T := thick q o C P u p
  have hl : #T * (P.b*P.W) ≤ p^2*P.b := by
    rw [← smul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ x ∈ T, p^2 * #{r ∈ a | z r = x} := by
        refine sum_le_sum fun x hx => ?_
        exact (mem_filter.mp hx).2.le
      _ ≤ _ := by
        rw [← mul_sum, sum_card_fiberwise_eq_card_filter]
        exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by simpa using a.card_le_univ))
  apply Nat.le_of_mul_le_mul_right _ hb
  change #T * P.W * P.b ≤ _
  linarith

def missing (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u : ℕ) :=
  #{r ∈ (univ : Finset (Fin P.b)) | ¬mask q o C P.B (u+r.val)}

theorem regular_at (q : ℕ → ℕ) (o C : ℕ) (P : Plan) (u p : ℕ)
    (hc : 100*(costAt q o C P u p (thick q o C P u p) + missing q o C P u) ≤ P.b) :
    Regular q o P.b P.W (mask q o C P.B) u p := by
  let a := allowed P.b (mask q o C P.B) u
  let z := segment q (o+u) P.b p
  let T := thick q o C P u p
  let I := {r ∈ a | z r ∉ T}
  have he : #a + missing q o C P u = P.b := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin P.b)))
      (fun r => mask q o C P.B (u+r.val))
    rw [card_univ,Fintype.card_fin] at h
    exact h
  have hI : costAt q o C P u p T + #I = #a :=
    card_filter_add_card_filter_not (s := a) (fun r => z r ∈ T)
  refine ⟨I,filter_subset _ _,by unfold T at hI; omega,fun x => ?_⟩
  by_cases hh : x ∈ T
  · have hz : {r ∈ I | z r = x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      exact (mem_filter.mp h₁).2 (by rwa [h₂])
    change p^2 * #{r ∈ I | z r = x} ≤ _
    simp [hz]
  · have hsub : {r ∈ I | z r = x} ⊆ fiber (C := C) q o P p u x := by
      intro r hr
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩
    refine (Nat.mul_le_mul_left _ (card_le_card hsub)).trans ?_
    by_contra! hbad
    have hn : 0 < #(fiber (C := C) q o P p u x) := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hbad
      omega
    obtain ⟨r,hr⟩ := card_pos.mp hn
    apply hh
    exact mem_filter.mpr ⟨mem_image.mpr ⟨r,mem_filter.mp hr⟩,hbad⟩

def Short (q : ℕ → ℕ) (o C : ℕ) (P : Plan) :=
  ∀ u ∈ centers q o C P, ∀ G : ∀ p : ℕ, Finset (Bounty.Geometry.Pt (ZMod p)),
    (∀ p ∈ P.band, #(G p)*P.W ≤ p^2) →
    10^9 * (∑ p ∈ P.band, costAt q o C P u p (G p)) ≤ P.b*#P.band

theorem regular_count (q : ℕ → ℕ) (o C : ℕ) (P : Plan)
    (hb : 0 < P.b) (hd : 10^12 * #(discarded q o C P.B) ≤ P.B)
    (hu : #(centers q o C P) ≤ P.B) (hshort : Short q o C P) :
    1000000 * Encoding.pairs (centers q o C P) P.band
      (fun u p => ¬Regular q o P.b P.W (mask q o C P.B) u p) ≤ P.B*#P.band := by
  let T := fun u p => costAt q o C P u p (thick q o C P u p)
  let U := centers q o C P
  have hc (u : ℕ) (p : ℕ) :
      P.b * (if ¬Regular q o P.b P.W (mask q o C P.B) u p then 1 else 0) ≤
      100*(T u p + missing q o C P u) := by
    split
    · next he => rw [mul_one]; exact (lt_of_not_ge (mt (regular_at q o C P u p) he)).le
    · simp
  have hsum := sum_le_sum (s := U) fun u _ =>
    sum_le_sum (s := P.band) fun p _ => hc u p
  simp only [← mul_sum, sum_add_distrib,sum_const,smul_eq_mul] at hsum
  have ht : 10^9 * (∑ u ∈ U, ∑ p ∈ P.band, T u p) ≤ P.B * (P.b*#P.band) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _ ∈ U, P.b*#P.band := sum_le_sum fun u hu' =>
        hshort u hu' (thick q o C P u) (fun _ _ => thick_card _ _ _ _ _ _ hb)
      _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hu
  have hm : 10^12 * (∑ u ∈ U, missing q o C P u) ≤ P.b*P.B := by
    refine (Nat.mul_le_mul_left _ (missing_sum (q := q) (o := o) (C := C) (P := P))).trans ?_
    linarith only [Nat.mul_le_mul_left P.b hd]
  apply Nat.le_of_mul_le_mul_left _ hb
  unfold Encoding.pairs
  unfold U at *
  linarith only [hsum,ht,Nat.mul_le_mul_left (#P.band) hm,Nat.zero_le (P.b*P.B*#P.band)]

def Long (q : ℕ → ℕ) (o C : ℕ) (P : Plan) :=
  Encoding.Spread (centers q o C P) P.band (move q o) P.B P.L P.d P.e

theorem from_bounds (h : Valid q) (hc : 0 < C) {o : ℕ} {P : Plan}
    (ok : Ready P (limit C)) (hh : 1000*(P.J+P.b) ≤ P.B)
    (hs : Slope q o (4*P.B) ≤ 4000*C*P.B)
    (hshort : Short q o C P) (hlong : Long q o C P) :
    Dispersed q o (limit C) P := by
  have hd := mask_bound h hc hs
  obtain ⟨hu,hbig⟩ := centers_bounds (P := P) hh hd
  refine ⟨centers q o C P,mask q o C P.B,hu,hbig,?_,?_,?_,
    regular_count q o C P ok.posb hd hu hshort,hlong⟩
  · intro u hx
    exact ⟨(mem_filter.mp hx).2.1,(mem_filter.mp hx).2.2.1⟩
  · intro u hx a ha
    exact (mem_filter.mp hx).2.2.2 a (by omega)
  · intro t ht a ha
    exact ht a (by omega)

end

end Intervals
end Bounty

/-!
# Choosing all sample, list and record sizes

Each requirement in Ready holds with the explicit natural numbers in
plan. The theorem target_of_lists now uses only the two list bounds
on an interior interval.
-/

namespace Bounty

open Finset Filter ConvexPrimes Bounty.Cycle Bands Scales Paths Intervals
namespace Sizes

noncomputable section
open Classical

def tiny (j : ℕ) := 2^(j/10)
def b (j : ℕ) := 2^tiny j
def trials (j : ℕ) := 2^(9*j+j/20)
def r (j : ℕ) := 2^(91*j)
def W (j : ℕ) := 2^(2*j)
def R (j : ℕ) := 2^(136*j)
def budget (j : ℕ) := 2^(9*j+j/4)
def L (j : ℕ) := 2^budget j
def d (j : ℕ) := 100*2^(89*j)
def e (j : ℕ) := 200*2^(179*j)

def plan (j : ℕ) : Plan :=
  ⟨S j,Y j,B j,b j,J j,trials j,r j,W j,R j,L j,d j,e j⟩

variable {j p C : ℕ}

theorem grows (hj : 1200 ≤ j) : 10000*j ≤ 2^(j/20) := by
  have := j_dom (show 60 ≤ j/20 by omega)
  omega

theorem tiny_large (hj : 1200 ≤ j) : j ≤ tiny j := by
  have ht := (grows hj).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : j/20 ≤ j/10))
  unfold tiny
  omega

theorem sizes (hj : 1200 ≤ j) :
    1000*(J j+b j) ≤ B j ∧ 4000*B j ≤ start j := by
  have hD : 10000*j ≤ D j :=
    (grows hj).trans (Nat.pow_le_pow_right (by decide) (by omega : j/20 ≤ 10*j))
  have ht : 2*tiny j ≤ D j := by
    unfold tiny D
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2048*b j ≤ B j := by
    rw [show 2048 = 2^11 by norm_num,b,B,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 2048*J j ≤ B j := by
    rw [show 2048 = 2^11 by norm_num,J,B,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega,?_⟩
  have hh : 2*D j ≤ (Y j)^2 := by
    rw [Y,D,← pow_succ',← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^12*B j := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ _ := by
      rw [B,start,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ratio_large (hj : 1200 ≤ j) : 4*R j ≤ r j ^ 2 := by
  rw [R,r,show 4 = 2^2 by norm_num,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem overlap (hj : 1200 ≤ j) (hp : p ∈ S j) : 100*(100*r j)*W j ≤ p := by
  have hz := ((S_iff j p).mp hp).2.2
  have he : 2^20 * r j * W j ≤ Y j := by
    rw [r,W,Y,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 64*(100*(100*r j)*W j) ≤ Y j :=
    le_trans (by linarith [Nat.zero_le (r j*W j)]) he
  omega

theorem numbers (hj : 1200 ≤ j) (hp : p ∈ S j) :
    p.Prime ∧ J j < p ∧ p ≤ Y j := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := (S_iff _ _).mp hp
  have h₁ : J j ≤ r j := Nat.pow_le_pow_right (by decide) (by omega : 11*j ≤ 91*j)
  have hu : 100*(100*r j) ≤ p :=
    (Nat.le_mul_of_pos_right _ (by unfold W; positivity)).trans (overlap hj hp)
  have h₀ := J_pos j
  exact ⟨hp₁,by omega,hp₂⟩

theorem volume (hj : 1200 ≤ j) (hC : limit C ≤ j) :
    10000*W j+100*(J j*(limit C*J j^2+1)) ≤ 2^(34*j) := by
  have hd := j_dom (by omega : 60 ≤ j)
  have hw : W j ≤ 2^(33*j) := Nat.pow_le_pow_right (by decide) (by omega : 2*j ≤ 33*j)
  have ht : J j ^ 3 = 2^(33*j) := by rw [J,← pow_mul]; congr 1; omega
  have hs : J j ≤ 2^(33*j) := ht ▸ Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hpos : 0 < 2^(33*j) := by positivity
  calc
    _ ≤ (10000+100*(j+1))*2^(33*j) := by
      have h := Nat.mul_le_mul_right (J j ^ 3) hC
      rw [ht] at h
      linarith only [h,ht,hs,hw,congrArg (fun x => limit C * x) ht]
    _ ≤ 2^j*2^(33*j) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_add];congr 1;omega

theorem slots (hj : 1200 ≤ j) (hC : limit C ≤ j) (hp : p ∈ S j) :
    100*r j*(p*(10000*W j+100*(J j*(limit C*J j^2+1)))) ≤ d j*R j ∧
    2*R j*(100*r j*(p*(10000*W j+100*(J j*(limit C*J j^2+1))))) ≤ e j*(r j)^2 := by
  have hs := Nat.mul_le_mul_left (100*r j)
    (Nat.mul_le_mul (numbers hj hp).2.2 (volume hj hC))
  have hh : 100*r j*(Y j * 2^(34*j)) = 100*2^(225*j) := by
    rw [r,Y,Nat.mul_assoc,← pow_add,← pow_add]
    congr 2
    omega
  rw [hh] at hs
  constructor
  · refine hs.trans ?_
    rw [d,R,Nat.mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [e,r,R,mul_mul_mul_comm,← pow_add,← pow_mul,Nat.mul_assoc 200,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem root_bound (hj : 1200 ≤ j) (hp : p ∈ S j) :
    1+(100*(r j:ℝ)) ≤ (p:ℝ)^(92/100:ℝ) := by
  have hh : 2^(100*j-6) ≤ p := by
    have he : 64 * 2^(100*j-6) = Y j := by
      rw [show (64:ℕ) = 2^6 by norm_num,← pow_add,Y]
      congr 1
      omega
    have := ((S_iff _ _).mp hp).2.2
    omega
  have hu : 1 + 100*r j ≤ 2^(91*j+7) := by
    have h₁ : 0 < r j := by unfold r; positivity
    rw [pow_add,← r]
    omega
  calc
    _ ≤ (2:ℝ)^(91*j+7) := by exact_mod_cast hu
    _ ≤ ((2:ℝ)^(100*j-6))^(92/100:ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub (by omega : 6 ≤ 100*j)]
      push_cast
      have hj' : (1200:ℝ) ≤ j := by exact_mod_cast hj
      linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh) (by norm_num)

theorem samples (hj : 1200 ≤ j) :
    100*(Y j:ℝ)^4 ≤ Real.exp ((trials j:ℝ)*(100*r j)/(40*Y j)) := by
  have hy := Y_pos j (by omega)
  have hh : trials j * r j = 2^(j/20)*Y j := by
    rw [trials,r,Y,← pow_add,← pow_add]
    congr 1
    omega
  have hlo : 10000*(j:ℝ)*(Y j:ℝ) ≤ trials j * (r j:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (Y j) (grows hj)).trans_eq hh.symm
  have hY : (0:ℝ) < Y j := by exact_mod_cast (by omega : 0 < Y j)
  have hj' : (1200:ℝ) ≤ j := by exact_mod_cast hj
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  norm_num
  apply le_trans (b := 500*(j:ℝ))
  · linarith [Y_log_le j,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hY.le]

theorem table_bound {H t : ℕ} (ht : 2 ≤ t) (hh : H ≤ t) :
    lengthBound t H ≤ t^10 := by
  have h₁ : H*t^2+1 ≤ t^4 := by
    have ha := Nat.mul_le_mul_right (t^2) hh
    have hb := Nat.mul_le_mul_right (t^3) ht
    have hc : 0 < t ^ 3 := by positivity
    linarith
  have h₂ : H*t+1 ≤ t^3 := by
    have ha := Nat.mul_le_mul_right t hh
    have hb := Nat.mul_le_mul_right (t^2) ht
    have hc : 0 < t ^ 2 := by positivity
    linarith
  refine (Nat.mul_le_mul_left t (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ ht))).trans ?_
  rw [← pow_succ,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem code (hj : 1200 ≤ j) (hC : limit C ≤ j) :
    1000000 * (lengthBound (b j) (limit C))^(trials j) ≤ L j := by
  have hb : j ≤ b j := (tiny_large hj).trans Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul (show 1000000 ≤ 2^20 by norm_num)
    (Nat.pow_le_pow_left (table_bound (by omega) (hC.trans hb)) (trials j))).trans ?_
  have hm : 2^5*(tiny j*trials j) ≤ budget j := by
    rw [tiny,trials,budget,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 0 < tiny j*trials j := by unfold tiny trials;positivity
  rw [L,b,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith

theorem ready (hj : 1200 ≤ j) (hC : limit C ≤ j) : Ready (plan j) (limit C) :=
  ⟨B_pos j,by change 0 < b j; unfold b; positivity,J_pos j,
    by change 0 < trials j; unfold trials; positivity,
    by change 0 < r j; unfold r; positivity,
    by change 0 < R j; unfold R; positivity,
    by change 0 < L j; unfold L; positivity,
    fun _ hp => numbers hj hp,ratio_large hj,fun _ hp => overlap hj hp,
    fun _ hp => (slots hj hC hp).1,fun _ hp => (slots hj hC hp).2,
    fun _ hp => root_bound hj hp,samples hj,code hj hC⟩

/-- An interior interval with bounded change in slope. -/
structure Window (j K C n o : ℕ) (q : ℕ → ℕ) : Prop where
  low : start j ≤ n
  high : n ≤ 2^((Y j)^K)
  first : q 0 ≤ n^3
  last : gap q (n+n) ≤ C*n
  left : n ≤ o
  right : o+4*B j < n+n
  drift : Slope q o (4*B j) ≤ 4000*C*B j

def Lists : Prop :=
  ∀ C K : ℕ, 0 < C → 0 < K →
    ∀ᶠ j : ℕ in atTop, ∀ (n o : ℕ) (q : ℕ → ℕ), Valid q → Window j K C n o q →
      Short q o C (plan j) ∧ Long q o C (plan j)

theorem count_in_window {n K : ℕ} {q : ℕ → ℕ} (hc : 0 < C)
    (hn : start j ≤ n) (hu : n ≤ 2^((Y j)^K)) (h : Valid q)
    (hf : q 0 ≤ n^3) (hd : gap q (n+n) ≤ C*n) (ht : 1200 ≤ j) (hC : limit C ≤ j)
    (hj : ∀ o : ℕ, Window j K C n o q → Short q o C (plan j) ∧ Long q o C (plan j)) :
    200 * (∑ p ∈ S j, failures q n (B j) (J j) p) ≤ n * #(S j) := by
  have hb := (sizes ht).1
  have hlen := (sizes ht).2.trans hn
  change 200 * (∑ p ∈ (plan j).band, failures q n (plan j).B (plan j).J p) ≤ n * #(plan j).band
  refine Intervals.count h hc hd (ready ht hC) hlen (show J j ≤ B j by omega) ?_
  intro a ha hs
  change a.val+4*B j < n at ha
  have hw : Window j K C n (index a) q :=
    ⟨hn,hu,hf,hd,Nat.le_add_right _ _,by unfold index; omega,hs⟩
  obtain ⟨hshort,hlong⟩ := hj (index a) hw
  exact from_bounds h hc (ready ht hC) hb hs hshort hlong

theorem target_of_lists (hl : Lists) : Bounty.Statement := by
  apply target_of_count
  intro C K hc hk
  filter_upwards [hl C K hc hk,eventually_ge_atTop (1200 : ℕ),
    eventually_ge_atTop (limit C)] with j hj ht hC
  intro n hn hu q h hf hd
  exact count_in_window hc hn hu h (hf.trans (Nat.le_self_pow (by decide) _)) hd ht hC (fun o => hj n o q h)

end

end Sizes
end Bounty

/-!
# A collision bound for residues of the slopes

We use an integer large sieve argument. Unequal slopes coincide for
at most a bit length of primes. An equal-slope run forces a product
of small primes to divide the common gap. This proves the slope
component of the long list bound.
-/

namespace Bounty

open Finset ConvexPrimes Bounty.Cycle Scales Paths Intervals Sizes Encoding
namespace Collisions

noncomputable section
open Classical

variable {j K C n o p : ℕ} {q : ℕ → ℕ}

/-- A pair of distinct ordinates can collide modulo at most the bit
length of the larger one among any set of distinct primes. -/
theorem separate {F : Finset ℕ} {x y T : ℕ} (hf : primes F)
    (hx : x ≤ 2^T) (hy : y ≤ 2^T) (hne : x ≠ y) :
    #{p ∈ F | (x:ZMod p) = y} ≤ T := by
  let A := {p ∈ F | (x:ZMod p) = y}
  have ha : primes A := fun p hp => hf p (mem_filter.mp hp).1
  have hlow : 2^#A ≤ modulus A := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ hp => (ha _ hp).two_le)
  have hxy : x ≡ y [MOD modulus A] :=
    (crt A ha).mpr (fun _ hp => ZMod.natCast_eq_natCast_iff _ _ _ |>.mp (mem_filter.mp hp).2)
  by_contra! hh
  have hl := (Nat.pow_lt_pow_right (by decide : 1 < 2) hh).trans_le hlow
  exact hne (hxy.eq_of_lt_of_lt (hx.trans_lt hl) (hy.trans_lt hl))

theorem square {α : Type*} (a : Finset α) (f : α → ℕ) :
    (∑ x ∈ a, f x)^2 ≤ #a * ∑ x ∈ a, (f x)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq a (fun _ => 1) f

def energy (X : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) :=
  ∑ u ∈ X, #{v ∈ X | (f u:ZMod p) = f v}

theorem cost_bound (X : Finset ℕ) (f : ℕ → ℕ) (A : Finset (ZMod p)) :
    (#{u ∈ X | (f u:ZMod p) ∈ A})^2 ≤ #A * energy X f p := by
  let g := fun u => (f u:ZMod p)
  let s := fun z => #{u ∈ X | g u = z}
  have hleft : #{u ∈ X | g u ∈ A} = ∑ z ∈ A, s z :=
    (sum_card_fiberwise_eq_card_filter _ _ _).symm
  change (#{u ∈ X | g u ∈ A})^2 ≤ _
  rw [hleft]
  refine (square A s).trans (Nat.mul_le_mul_left _ ?_)
  have he : energy X f p = ∑ u ∈ X, s (g u) := by
    unfold energy s g
    simp only [eq_comm]
  rw [he]
  calc
    _ = ∑ z ∈ A, ∑ u ∈ X with g u = z, s (g u) := by
      apply sum_congr rfl
      intro z _
      rw [sum_congr rfl (g := fun _ => s z) (fun u hu => congrArg s (mem_filter.mp hu).2),
        sum_const,smul_eq_mul,sq]
    _ = ∑ u ∈ X with g u ∈ A, s (g u) := sum_fiberwise_eq_sum_filter X A g _
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem energy_bound {T Q : ℕ} {F X : Finset ℕ} {f : ℕ → ℕ}
    (hf : primes F) (hx : ∀ u ∈ X, f u ≤ 2^T)
    (hm : ∀ u ∈ X, #{v ∈ X | f v = f u} ≤ Q) :
    (∑ p ∈ F, energy X f p) ≤ #X * (#X*T + #F*Q) := by
  unfold energy
  simp only [card_filter]
  rw [sum_comm]
  refine le_trans (b := ∑ _u ∈ X, (#X*T + #F*Q)) (sum_le_sum ?_)
    (by rw [sum_const,smul_eq_mul])
  intro u hu
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ X, (T + #F*(if f v = f u then 1 else 0)) := by
      refine sum_le_sum fun v hv => ?_
      rw [← card_filter]
      split
      · rw [mul_one];exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
      · next h =>
        rw [mul_zero,add_zero]
        exact separate hf (hx _ hu) (hx _ hv) (Ne.symm h)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,← card_filter]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hm _ hu)) _

theorem linear_sieve {T Q d M : ℕ} {F X : Finset ℕ} {f : ℕ → ℕ}
    (hf : primes F) (hx : ∀ u ∈ X, f u ≤ 2^T)
    (hm : ∀ u ∈ X, #{v ∈ X | f v = f u} ≤ Q)
    (ht : 2*M^2*d*T ≤ #F) (hq : 2*M^2*d*Q ≤ #X)
    (A : ∀ p : ℕ, Finset (ZMod p)) (ha : ∀ p ∈ F, #(A p) ≤ d) :
    M*pairs X F (fun u p => (f u:ZMod p) ∈ A p) ≤ #X*#F := by
  have hc : (pairs X F (fun u p => (f u:ZMod p) ∈ A p))^2 ≤
      #F * (d * (#X * (#X*T + #F*Q))) := by
    rw [pairs_flip]
    refine (square F _).trans (Nat.mul_le_mul_left _ ?_)
    refine le_trans (b := ∑ p ∈ F, d * energy X f p) (sum_le_sum ?_) ?_
    · intro p hp
      convert (cost_bound X f (A p)).trans (Nat.mul_le_mul_right _ (ha p hp)) using 1
      congr 3
    · rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (energy_bound hf hx hm)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  linarith only [Nat.mul_le_mul_left (#X^2*#F) ht,Nat.mul_le_mul_left (#X*#F^2) hq]

theorem mass_card (hj : 0 < j) : Y j ≤ 400*j*#(S j) := by
  have hm := mass j hj
  rw [log_product (new_primes j)] at hm
  have hs : ∑ p ∈ S j, Real.log p ≤ ∑ _ ∈ S j, 100*(j:ℝ) := by
    refine sum_le_sum fun p hp => le_trans ?_ (Y_log_le j)
    exact Real.log_le_log (by exact_mod_cast (new_primes j p hp).pos)
      (Nat.cast_le.mpr ((S_iff _ _).mp hp).2.1)
  rw [sum_const,nsmul_eq_mul] at hs
  have hh : (Y j:ℝ) ≤ 400*(j:ℝ)*#(S j) := by linarith
  exact_mod_cast hh

def runSize (j K : ℕ) := 2*Y (j*(K+1))

theorem power_eq (j K : ℕ) : Y (j*K) = (Y j)^K := by
  rw [Y,Y,← pow_mul,mul_assoc]

theorem run_bound (h : Valid q) (hw : Window j K C n o q)
    (hj : 0 < j) (hk : 0 < K) (hc : C ≤ j) {a : ℕ} (ha : a < n+n) :
    reps q (n+n) (gap q a) ≤ runSize j K := by
  let v := gap q a
  let i := j*(K+1)
  have hv : 0 < v := h.gap_pos a
  have hy := Y_large j hj
  have hu : 16 ≤ Y j := by omega
  have hp : 0 < (Y j)^K := by positivity
  have hl : C ≤ 2^((Y j)^K) :=
    le_trans (by omega : C ≤ Y j) ((Nat.le_self_pow hk.ne' _).trans Nat.lt_two_pow_self.le)
  have hb : v ≤ (2^((Y j)^K))^2 := by
    rw [sq]
    exact ((h.gap_mono ha.le).trans hw.last).trans (Nat.mul_le_mul hl hw.high)
  by_contra! hh
  have hd : modulus (S i) ∣ v := by
    rw [← Nat.modEq_zero_iff_dvd,crt _ (new_primes i)]
    intro p hp'
    rw [Nat.modEq_zero_iff_dvd]
    apply h.dvd_of_run (n := n+n) (new_primes i _ hp')
    exact (Nat.mul_le_mul_left 2 ((S_iff _ _).mp hp').2.1).trans hh.le
  have he := (mass i (by unfold i; positivity)).trans
    (Real.log_le_log (by exact_mod_cast mod_pos (new_primes i))
      (Nat.cast_le.mpr ((Nat.le_of_dvd hv hd).trans hb)))
  unfold i at he
  rw [power_eq,pow_succ] at he
  push_cast at he
  rw [Real.log_pow,Real.log_pow] at he
  norm_num at he
  have h₁ : (16:ℝ) ≤ Y j := by exact_mod_cast hu
  have h₂ : (0:ℝ) < (Y j:ℝ)^K := by exact_mod_cast hp
  linarith [mul_le_mul_of_nonneg_left h₁ h₂.le,
    mul_lt_mul_of_pos_left Real.log_two_lt_d9 h₂]

theorem allowance_primes (hj : 1200 ≤ j) :
    2*(10^9)^2*d j*(2*D j) ≤ #(S j) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 400*j)
  refine le_trans ?_ (mass_card (by omega : 0 < j))
  have hg := grows hj
  calc
    _ ≤ 2^80*2^(j/20)*2^(89*j)*2^(10*j) := by
      unfold d D
      have hx : (400*(2*(10^9)^2*100*2):ℕ) ≤ 2^80 := by norm_num
      have hz := Nat.mul_le_mul_right (2^(89*j)*2^(10*j)) (Nat.mul_le_mul hx
        (show j ≤ 2^(j/20) by omega))
      linarith only [hz]
    _ ≤ _ := by
      rw [Y,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem space (hj : 1200 ≤ j) (hk : K ≤ j) :
    L j*(2*(10^9)^2*d j*runSize j K) ≤ B j := by
  have hg := grows hj
  have hh : 100*j*(K+1) ≤ 2^(2*j) := by
    have ht : 100*j ≤ 2^j :=
      le_trans (by omega : 100*j ≤ 2^(j/20)) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul ht (by omega)
  have hb : 2*budget j ≤ D j := by
    rw [budget,D,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : 4*2^(2*j) ≤ D j := by
    rw [D,show 4 = 2^2 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 10000*j ≤ 2^(2*j) := hg.trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ L j*(2^80 * 2^(89*j)*2^(100*j*(K+1))) := by
      apply Nat.mul_le_mul_left
      rw [d,runSize,Y,← mul_assoc 100 j]
      have hx : (2*(10^9)^2*100*2:ℕ) ≤ 2^80 := by norm_num
      linarith only [Nat.mul_le_mul_right (2^(89*j)*2^(100*j*(K+1))) hx]
    _ ≤ _ := by
      rw [L,B,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- No lists of d(j) slopes capture a significant fraction of the
prime-index pairs on a large subset of an interior window. -/
theorem slopes (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hk : 0 < K) (hk' : K ≤ j) (hc : C ≤ j)
    {X : Finset ℕ} (hx : ∀ u ∈ X, u < B j) (hlarge : B j ≤ L j * #X)
    (A : ∀ p : ℕ, Finset (ZMod p)) (ha : ∀ p ∈ S j, #(A p) ≤ d j) :
    10^9*pairs X (S j) (fun u p => (Slope q o u:ZMod p) ∈ A p) ≤ #X*#(S j) := by
  have hv : 4000*C ≤ B j := by
    have hh : 10000*j ≤ D j := (grows hj).trans
      (Nat.pow_le_pow_right (by decide) (by omega : j/20 ≤ 10*j))
    exact le_trans (by omega : 4000*C ≤ D j) Nat.lt_two_pow_self.le
  have hs : 2*(10^9)^2*d j*runSize j K ≤ #X :=
    Nat.le_of_mul_le_mul_left ((space hj hk').trans hlarge) (by unfold L; positivity)
  refine linear_sieve (f := Slope q o) (new_primes j) ?_ ?_ (allowance_primes hj) hs A ha
  · intro u hu
    have hu' := hx _ hu
    have hv' : Slope q o u ≤ Slope q o (4*B j) :=
      Nat.sub_le_sub_right (h.gap_mono (by omega)) _
    refine (hv'.trans hw.drift).trans ?_
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul_right _ hv
  · intro u hu
    have hr := hw.right
    have hu' := hx _ hu
    refine le_trans ?_ (run_bound h hw (by omega) hk hc (a := o+u) (by omega))
    unfold reps
    apply card_le_card_of_injOn (fun v => o+v)
    · intro v hv'
      obtain ⟨hv'',he⟩ := mem_filter.mp hv'
      have := hx v hv''
      refine mem_filter.mpr ⟨mem_range.mpr (by change o+v < n+n; omega),?_⟩
      rw [slope_formula h o v,slope_formula h o u,he]
    · intro a _ b _ hab
      exact Nat.add_left_cancel hab

end

end Collisions
end Bounty

/-!
# A deterministic determinant inequality over the integers

For each prime, each occupied cell contributes at most h² different
Taylor coefficients of order below h to a nonzero term of the
determinant. Summing the resulting divisibility over distinct primes
costs at most the bit length of the determinant.
-/

namespace Bounty

open Finset Matrix
namespace IntegralDet

noncomputable section
open Classical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {p h N : ℕ}

theorem filtered (M : Matrix ι ι ℤ) (c : ι → κ → ℤ)
    (R : ι → κ → ι → ℤ) (w : ι → κ → ℕ)
    (hrow : ∀ i, M i = ∑ a, c i a • R i a)
    (hval : ∀ i a, (p:ℤ)^(w i a) ∣ c i a)
    (hs : ∀ r : ι → κ, Function.Injective (fun i => R i (r i)) → N ≤ ∑ i, w i (r i)) :
    (p:ℤ)^N ∣ M.det := by
  let d := Matrix.detRowAlternating (n := ι) (R := ℤ)
  change (p:ℤ)^N ∣ d.toMultilinearMap (fun i => M i)
  rw [show (fun i => M i) = (fun i => ∑ a, c i a • R i a) from funext hrow]
  rw [MultilinearMap.map_sum (g := fun i a => c i a • R i a)]
  refine dvd_sum (fun r _ => ?_)
  change (p:ℤ)^N ∣ d (fun i => c i (r i) • R i (r i))
  rw [d.map_smul_univ (fun i => c i (r i)) (fun i => R i (r i)),smul_eq_mul]
  by_cases hh : Function.Injective (fun i => R i (r i))
  · apply dvd_mul_of_dvd_left
    refine (pow_dvd_pow (p:ℤ) (hs r hh)).trans ?_
    rw [← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => hval i _
  · rw [d.map_eq_zero_of_not_injective _ hh,mul_zero]
    exact dvd_zero _

abbrev Grid (m : ℕ) := Fin m × Fin m
abbrev Cell (p : ℕ) := ZMod p × ZMod p

def red (p x y : ℕ) : Cell p := (x,y)
def entry (x y a b : ℕ) : ℤ := (x:ℤ)^a * (y:ℤ)^b
def row (m x y : ℕ) (s : Grid m) : ℤ := entry x y s.1 s.2

def basisTerm (x a s : ℕ) : ℤ := (x:ℤ)^(s-a) * (s.choose a:ℤ)
def offset (p x a : ℕ) : ℤ := ((↑(p*(x/p))):ℤ)^a

theorem taylor (p x : ℕ) {m : ℕ} (s : Fin m) :
    (x:ℤ)^s.val = ∑ a : Fin m, offset p x a * basisTerm (x%p) a s := by
  let f := fun a => offset p x a * basisTerm (x%p) a s
  rw [Fin.sum_univ_eq_sum_range f]
  have hf : (∑ a ∈ range (s.val+1), f a) = ∑ a ∈ range m, f a := by
    refine sum_subset (range_mono s.isLt) ?_
    intro a _ ha
    have h : s.val < a := by rw [mem_range] at ha;omega
    simp [f,basisTerm,Nat.choose_eq_zero_of_lt h]
  rw [← hf]
  have he : (x:ℤ) = ↑(p*(x/p)) + (↑(x%p):ℤ) := by
    rw [add_comm,← Nat.cast_add,Nat.mod_add_div]
  nth_rw 1 [he]
  rw [add_pow]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable {m : ℕ}

def taylorRow (z : Cell p) (a s : Grid m) : ℤ :=
  basisTerm z.1.val a.1 s.1 * basisTerm z.2.val a.2 s.2

def factor (p x y : ℕ) (a : Grid m) : ℤ :=
  offset p x a.1 * offset p y a.2

def order (a : Grid m) : ℕ := a.1.val+a.2.val

theorem factor_dvd (p x y : ℕ) (a : Grid m) :
    (p:ℤ)^(order a) ∣ factor p x y a := by
  rw [factor,order,pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (by rw [Nat.cast_mul];exact dvd_mul_right _ _) _)
    (pow_dvd_pow_of_dvd (by rw [Nat.cast_mul];exact dvd_mul_right _ _) _)

theorem expand (p x y : ℕ) :
    row m x y = ∑ a : Grid m, factor p x y a • taylorRow (red p x y) a := by
  ext s
  rw [Finset.sum_apply,Fintype.sum_prod_type,row,entry,taylor p x s.1,taylor p y s.2,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,factor,taylorRow,red,ZMod.val_natCast]
  exact mul_mul_mul_comm _ _ _ _

def hits (z : Grid m → Cell p) (A : Finset (Cell p)) := {i ∈ (univ : Finset (Grid m)) | z i ∈ A}

theorem weight (z : Grid m → Cell p) (A : Finset (Cell p)) (h : ℕ) (r : Grid m → Grid m)
    (hi : Function.Injective (fun i => taylorRow (z i) (r i))) :
    h*(#(hits z A) - #A*h^2) ≤ ∑ i, order (r i) := by
  let T := hits z A
  let L := {i ∈ T | order (r i) < h}
  let f := fun i => (z i,((r i).1.val,(r i).2.val))
  have hb : #L ≤ #A*h^2 := by
    rw [sq,← card_range h,← card_product,← card_product]
    apply card_le_card_of_injOn f
    · intro i hh
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
      unfold order at h₂
      exact mem_product.mpr ⟨(mem_filter.mp h₁).2,
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h₂),
          mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h₂)⟩⟩
    · intro i _ j _ he
      have hz : z i = z j := congrArg Prod.fst he
      have hr : r i = r j := Prod.ext
        (Fin.ext (congrArg (fun x => x.2.1) he)) (Fin.ext (congrArg (fun x => x.2.2) he))
      apply hi
      simp only [hz,hr]
  have hc : #(T \ L) + #L = #T := card_sdiff_add_card_eq_card (filter_subset _ _)
  calc
    _ ≤ h*#(T \ L) := Nat.mul_le_mul_left _ (by change #T - _ ≤ _;omega)
    _ = ∑ _i ∈ T \ L, h := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ T \ L, order (r i) := by
      refine sum_le_sum fun i hh => ?_
      obtain ⟨ht,hl⟩ := mem_sdiff.mp hh
      exact le_of_not_gt (fun he => hl (mem_filter.mpr ⟨ht,he⟩))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def evaluation (x y : Grid m → ℕ) : Matrix (Grid m) (Grid m) ℤ :=
  Matrix.of (fun i => row m (x i) (y i))

theorem list_dvd (x y : Grid m → ℕ) (A : Finset (Cell p)) (h : ℕ) :
    p^(h*(#(hits (fun i => red p (x i) (y i)) A) - #A*h^2)) ∣
      (evaluation x y).det.natAbs := by
  have he := filtered (p := p) (evaluation x y) (fun i => factor p (x i) (y i))
    (fun i => taylorRow (red p (x i) (y i))) (fun _ => order) (fun _ => expand _ _ _)
    (fun _ => factor_dvd _ _ _) (weight _ A h)
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr he

theorem det_bound (M : Matrix ι ι ℤ) (b : ι → ℕ) (hb : ∀ i j, (M i j).natAbs ≤ b j) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * ∏ j, b j := by
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s : Equiv.Perm ι, ∏ j, b j := by
      refine sum_le_sum fun s _ => ?_
      rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul,← Int.natAbsHom_apply,map_prod]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => hb (s j) j)
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Fintype.card_perm]

theorem grid_card (m : ℕ) : Fintype.card (Grid m) = m^2 := by
  simp [Grid,sq]

theorem eval_bound {x y : Grid m → ℕ} {T : ℕ}
    (hx : ∀ i, x i ≤ 2^T) (hy : ∀ i, y i ≤ 2^T) :
    (evaluation x y).det.natAbs ≤ 2^((2+2*T)*m*m^2) := by
  have hh : ∀ i s, ((evaluation x y) i s).natAbs ≤ 2^(2*T*m) := by
    intro i s
    simp only [evaluation,of_apply,row,entry,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    calc
      _ ≤ (2^T)^s.1.val * (2^T)^s.2.val :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (hx _) _) (Nat.pow_le_pow_left (hy _) _)
      _ ≤ _ := by
        rw [← pow_add,← pow_mul,mul_comm 2 T,mul_assoc]
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.mul_le_mul_left _ (by omega)
  have ht := det_bound (evaluation x y) (fun _ => 2^(2*T*m)) hh
  rw [prod_const,card_univ,grid_card] at ht
  have hn : (m^2).factorial ≤ (2^(2*m))^(m^2) := by
    apply (Nat.factorial_le_pow _).trans
    apply Nat.pow_le_pow_left
    rw [mul_comm 2 m,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  refine ht.trans ((Nat.mul_le_mul_right _ hn).trans ?_)
  rw [← pow_mul,← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by ring))

theorem combine_primes {F : Finset ℕ} {f : ℕ → ℕ} (hp : ∀ p ∈ F, Nat.Prime p)
    (hd : ∀ p ∈ F, p^(f p) ∣ N) : (∏ p ∈ F, p^(f p)) ∣ N := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p A ha ih =>
    have h₁ := hp p (mem_insert_self _ _)
    have h₂ := fun a (h : a ∈ A) => hp a (mem_insert_of_mem h)
    have hc : Nat.Coprime (p^(f p)) (∏ a ∈ A, a^(f a)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro a h
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes h₁ (h₂ _ h)).mpr
        (fun he => ha (he ▸ h)))
    rw [prod_insert ha]
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih h₂ (fun a h => hd a (mem_insert_of_mem h)))

theorem combined_bound {F : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hp : ∀ p ∈ F, Nat.Prime p) (hd : ∀ p ∈ F, p^(f p) ∣ N)
    (hn : 0 < N) (hu : N ≤ 2^k) : (∑ p ∈ F, f p) ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum]
  have he : (∏ p ∈ F, 2^(f p)) ≤ ∏ p ∈ F, p^(f p) :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun p hh => Nat.pow_le_pow_left (hp p hh).two_le _)
  exact he.trans ((Nat.le_of_dvd hn (combine_primes hp hd)).trans hu)

/-- A deterministic sieve inequality for an integer evaluation matrix. -/
theorem list_bound {x y : Grid m → ℕ} {F : Finset ℕ} {T : ℕ}
    (hx : ∀ i, x i ≤ 2^T) (hy : ∀ i, y i ≤ 2^T)
    (hn : (evaluation x y).det ≠ 0) (hp : ∀ p ∈ F, Nat.Prime p)
    (A : ∀ p : ℕ, Finset (Cell p)) (h : ℕ) :
    h*(∑ p ∈ F, #(hits (fun i => red p (x i) (y i)) (A p))) ≤
      (2+2*T)*m*m^2 + h*(∑ p ∈ F, #(A p)*h^2) := by
  let n := fun p => #(hits (fun i => red p (x i) (y i)) (A p))
  have hc := combined_bound (f := fun p => h*(n p - #(A p)*h^2)) hp
    (fun p _ => list_dvd x y (A p) h) (Int.natAbs_pos.mpr hn) (eval_bound hx hy)
  refine le_trans (b := (∑ p ∈ F, h*(n p - #(A p)*h^2)) +
    h*(∑ p ∈ F, #(A p)*h^2)) ?_ (Nat.add_le_add_right hc _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  change n p ≤ n p - _ + _
  omega

end

end IntegralDet
end Bounty

/-!
# A deterministic selection of rows

A maximal set of usable rows yields either a nonsingular matrix or a
small nonzero integer linear form. This implies that the entire set
of points meeting too many residue lists lies on a single curve.
-/

namespace Bounty

open Finset Matrix IntegralDet
namespace RankTest

noncomputable section
open Classical

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem replace (M : Matrix ι ι ℤ) (i : ι) (v : ι → ℤ) :
    (M.updateRow i v).det = ∑ j, M.adjugate j i * v j := by
  rw [← det_transpose,← updateCol_transpose,← cramer_apply,cramer_eq_adjugate_mulVec,
    ← adjugate_transpose]
  rfl

/-- Fill the rows one at a time. When no further replacement works, the
corresponding column of the adjugate gives a small integer relation. -/
theorem fill (X : Finset α) (v : α → ι → ℤ) (b : ι → ℕ)
    (hb : ∀ j, 0 < b j) (hv : ∀ x ∈ X, ∀ j, (v x j).natAbs ≤ b j) (I : Finset ι) :
    (∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧ (∀ i j, (M i j).natAbs ≤ b j) ∧
      ∀ i ∈ I, ∃ x ∈ X, M i = v x) ∨
    (∃ c : ι → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ (Fintype.card ι).factorial * ∏ k, b k) ∧
      ∀ x ∈ X, ∑ j, c j * v x j = 0) := by
  induction I using Finset.induction_on with
  | empty =>
    left
    refine ⟨1, by rw [det_one];decide,?_,by simp⟩
    intro i j
    rw [one_apply]
    split
    · exact hb j
    · exact Nat.zero_le _
  | @insert i I hi ih =>
    rcases ih with ⟨M,hd,hm,hI⟩ | hs
    · by_cases he : ∃ x ∈ X, (M.updateRow i (v x)).det ≠ 0
      · obtain ⟨x,hx,hn⟩ := he
        left
        refine ⟨M.updateRow i (v x),hn,?_,?_⟩
        · intro a j
          rw [updateRow_apply]
          split
          · exact hv x hx j
          · exact hm a j
        · intro a ha
          rcases mem_insert.mp ha with rfl | ha'
          · exact ⟨x,hx,updateRow_self⟩
          · rw [updateRow_ne (show a ≠ i from fun h => hi (h ▸ ha'))]
            exact hI a ha'
      · right
        push Not at he
        refine ⟨fun j => M.adjugate j i,?_,?_,fun x hx => (replace M i (v x)).symm.trans
          (he x hx)⟩
        · intro hh
          apply hd
          have hs := replace M i (M i)
          rw [updateRow_eq_self] at hs
          rw [hs]
          exact sum_eq_zero fun j _ => by
            have h : M.adjugate j i = 0 := congrFun hh j
            rw [h,zero_mul]
        · intro j
          change (M.adjugate j i).natAbs ≤ _
          rw [adjugate_apply]
          apply det_bound
          intro a k
          rw [updateRow_apply]
          split
          · rw [Pi.single_apply]
            split
            · exact hb k
            · exact Nat.zero_le _
          · exact hm a k
    · exact Or.inr hs

theorem selection (X : Finset α) (v : α → ι → ℤ) (b : ι → ℕ)
    (hb : ∀ j, 0 < b j) (hv : ∀ x ∈ X, ∀ j, (v x j).natAbs ≤ b j) :
    (∃ f : ι → α, (∀ i, f i ∈ X) ∧ (Matrix.of (fun i => v (f i))).det ≠ 0) ∨
    (∃ c : ι → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ (Fintype.card ι).factorial * ∏ k, b k) ∧
      ∀ x ∈ X, ∑ j, c j * v x j = 0) := by
  rcases fill X v b hb hv univ with ⟨M,hM,_,h⟩ | hs
  · left
    choose f hf he using fun i => h i (mem_univ i)
    refine ⟨f,hf,?_⟩
    rwa [show Matrix.of (fun i => v (f i)) = M from
      Matrix.ext fun i j => congrFun (he i).symm j]
  · exact Or.inr hs

variable {m T h R : ℕ} {F : Finset ℕ}

def Value (c : Grid m → ℤ) (x y : ℕ) := ∑ j, c j * IntegralDet.row m x y j

def heightMax (m T : ℕ) := 2^((2+2*T)*m*m^2)

theorem resolution (X : Finset α) (x y : α → ℕ) (m : ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T) :
    (∃ f : Grid m → α, (∀ i, f i ∈ X) ∧
      (evaluation (fun i => x (f i)) (fun i => y (f i))).det ≠ 0) ∨
    (∃ c : Grid m → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ heightMax m T) ∧
      ∀ t ∈ X, Value c (x t) (y t) = 0) := by
  let b := fun _ : Grid m => 2^(2*T*m)
  have hb (t : α) (ht : t ∈ X) (s : Grid m) : (IntegralDet.row m (x t) (y t) s).natAbs ≤ b s := by
    simp only [IntegralDet.row,entry,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    calc
      _ ≤ (2^T)^s.1.val * (2^T)^s.2.val :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (hx t ht) _) (Nat.pow_le_pow_left (hy t ht) _)
      _ ≤ b s := by
        unfold b
        rw [← pow_add,← pow_mul,mul_comm 2 T,mul_assoc]
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.mul_le_mul_left _ (by omega)
  rcases selection X (fun t => IntegralDet.row m (x t) (y t)) b (fun _ => by unfold b;positivity) hb
    with ⟨f,hf,hd⟩ | ⟨c,hc,hb',he⟩
  · exact Or.inl ⟨f,hf,hd⟩
  · refine Or.inr ⟨c,hc,fun s => (hb' s).trans ?_,he⟩
    unfold b heightMax
    rw [prod_const,card_univ,grid_card]
    have hn : (m^2).factorial ≤ (2^(2*m))^(m^2) := by
      apply (Nat.factorial_le_pow _).trans
      apply Nat.pow_le_pow_left
      rw [mul_comm 2 m,pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    refine (Nat.mul_le_mul_right _ hn).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add]
    exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by ring))

def freq (F : Finset ℕ) (A : ∀ p, Finset (Cell p)) (x y : ℕ) :=
  #{p ∈ F | red p x y ∈ A p}

structure Fit (m T h R : ℕ) (F : Finset ℕ) (A : ∀ p, Finset (Cell p)) : Prop where
  pm : 0 < m
  ph : 0 < h
  prime : ∀ p ∈ F, Nat.Prime p
  many : 2*R*(2+2*T)*m ≤ h*#F
  small : ∀ p ∈ F, 2*R*#(A p)*h^2 ≤ m^2

variable {A : ∀ p, Finset (Cell p)}

theorem screen (fit : Fit m T h R F A) {x y : Grid m → ℕ}
    (hx : ∀ i, x i ≤ 2^T) (hy : ∀ i, y i ≤ 2^T)
    (hn : (evaluation x y).det ≠ 0) :
    R*(∑ i, freq F A (x i) (y i)) ≤ m^2*#F := by
  have hd := IntegralDet.list_bound hx hy hn fit.prime A h
  have he : ∑ i, freq F A (x i) (y i) =
      ∑ p ∈ F, #(hits (fun i => red p (x i) (y i)) (A p)) := by
    simp only [freq,hits,card_filter]
    rw [sum_comm]
  rw [← he] at hd
  have ha : 2*R*(∑ p ∈ F, #(A p)*h^2) ≤ #F*m^2 := by
    rw [mul_sum,← smul_eq_mul (#F) (m^2),← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_assoc]
    exact fit.small p hp
  apply Nat.le_of_mul_le_mul_left _ fit.ph
  linarith only [Nat.mul_le_mul_left (2*R) hd,Nat.mul_le_mul_right (m^2) fit.many,
    Nat.mul_le_mul_left h ha]

theorem witness (fit : Fit m T h R F A) (X : Finset α) (x y : α → ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T)
    (hf : ∀ t ∈ X, #F < R*freq F A (x t) (y t)) :
    ∃ c : Grid m → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ heightMax m T) ∧
      ∀ t ∈ X, Value c (x t) (y t) = 0 := by
  rcases resolution X x y m hx hy with ⟨f,hi,hd⟩ | hs
  · have h₁ := screen fit (x := fun i => x (f i)) (y := fun i => y (f i))
      (fun i => hx _ (hi i)) (fun i => hy _ (hi i)) hd
    have hu : (univ : Finset (Grid m)).Nonempty := by
      rw [← card_pos,card_univ,grid_card]
      exact pow_pos fit.pm _
    have h₂ := sum_lt_sum_of_nonempty hu (fun i _ => hf _ (hi i))
    rw [← mul_sum,sum_const,smul_eq_mul,card_univ,grid_card] at h₂
    exact (not_lt.mpr h₁ h₂).elim
  · exact hs

/-- R times the size of any algebraic subset is at most N. -/
def Sparse (X : Finset α) (x y : α → ℕ) (m T R N : ℕ) :=
  ∀ U ⊆ X, ∀ c : Grid m → ℤ, c ≠ 0 → (∀ j, (c j).natAbs ≤ heightMax m T) →
    (∀ t ∈ U, Value c (x t) (y t) = 0) → R*#U ≤ N

theorem sieve {M N : ℕ} (fit : Fit m T h (2*M) F A) (X : Finset α) (x y : α → ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T) (hc : #X ≤ N)
    (hs : Sparse X x y m T (2*M) N) :
    M*(∑ t ∈ X, freq F A (x t) (y t)) ≤ N*#F := by
  let g := fun t => freq F A (x t) (y t)
  let high := fun t => #F < 2*M*g t
  let U := X.filter high
  have hu : U ⊆ X := filter_subset _ _
  obtain ⟨c,hc₁,hc₂,he⟩ := witness fit U x y
    (fun t ht => hx t (hu ht)) (fun t ht => hy t (hu ht)) (fun _ ht => (mem_filter.mp ht).2)
  have hhi := hs U hu c hc₁ hc₂ he
  have h₁ : ∑ t ∈ U, g t ≤ #U*#F := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => card_filter_le _ _
  have h₂ : 2*M*(∑ t ∈ X with ¬high t, g t) ≤ N*#F := by
    rw [mul_sum]
    apply le_trans (b := ∑ _ ∈ X.filter (fun t => ¬high t), #F)
    · exact sum_le_sum fun t ht => le_of_not_gt (mem_filter.mp ht).2
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hc)
  change M * (∑ t ∈ X, g t) ≤ _
  rw [← sum_filter_add_sum_filter_not X high g]
  unfold U at *
  linarith only [Nat.mul_le_mul_right (#F) hhi,Nat.mul_le_mul_left (2*M) h₁,h₂]

theorem sieve' {M N : ℕ} (fit : Fit m T h (2*M) F A) (X : Finset α) (x y : α → ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T) (hc : #X ≤ N)
    (hs : Sparse X x y m T (2*M) N) :
    M*(∑ p ∈ F, #{t ∈ X | red p (x t) (y t) ∈ A p}) ≤ N*#F := by
  have hh := sieve fit X x y hx hy hc hs
  simp only [freq,card_filter] at *
  rw [sum_comm]
  exact hh

end

end RankTest
end Bounty

/-!
# The reduction to nonconcentration on algebraic curves

All numerical hypotheses of the determinant and collision estimates
hold at the two specified scales. Every remaining application to a
prime sequence is included in a single statement, CurveBound.
-/

namespace Bounty

open Finset Filter ConvexPrimes Bounty.Cycle Scales Paths Intervals Sizes Encoding
  Collisions IntegralDet RankTest
namespace PlaneLists

noncomputable section
open Classical

variable {q : ℕ → ℕ} {a i o j H K n C : ℕ} {A : ∀ p, Finset (Cell p)}

def heightBits (a : ℕ) := 3*2^a
def width (a : ℕ) := 2^(2^a)
def lossFactor (a : ℕ) := 2^(2^(a-a/16))
def cut (a j : ℕ) := 2^(a+j/4)

/-- A local interval and a set of times with a one-sided bound on the
increase of the gaps. -/
structure Piece (q : ℕ → ℕ) (i a H K : ℕ) (X : Finset ℕ) : Prop where
  large : width a ≤ i
  upper : q (i+2*width a) ≤ 2^(2^(K*a))
  drift : Slope q i (width a) ≤ H*width a
  inside : ∀ t ∈ X, t < width a
  slow : ∀ t ∈ X, Calm q (i+t) H (width a)

/-- Each nonzero polynomial of degree polynomial in log(width)
vanishes on only a small subset of a prime path. -/
def Restriction (a H K : ℕ) : Prop :=
  ∀ (q : ℕ → ℕ) (i : ℕ) (X : Finset ℕ), Valid q → Piece q i a H K X →
    ∀ m : ℕ, m ≤ 2^(K*a) →
    ∀ c : Grid m → ℤ, c ≠ 0 → (∀ j, (c j).natAbs ≤ heightMax m (heightBits a)) →
    (∀ t ∈ X, Value c t (Height q i t) = 0) → lossFactor a * #X ≤ width a

def CurveBound : Prop :=
  ∀ H K : ℕ, 0 < H → 0 < K → ∀ᶠ a : ℕ in atTop, Restriction a H K

theorem cut_large (hj : 1200 ≤ j) (a : ℕ) :
    2*(2*10^9)*(2+2*heightBits a)*Y j ≤ cut a j * #(S j) := by
  have hg := grows hj
  have hx : 10^14*j ≤ 2^(j/4) := by
    calc
      _ ≤ 2^50*2^(j/20) := Nat.mul_le_mul (by norm_num) (by omega)
      _ ≤ _ := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^a := by positivity
  have hl : 2*(2*10^9)*(2+2*heightBits a)*(400*j) ≤ cut a j := by
    rw [heightBits,cut,pow_add]
    have hh := Nat.mul_le_mul_left (2^a) hx
    linarith only [hh,Nat.mul_le_mul_left j hp]
  refine le_trans (Nat.mul_le_mul_left _ (mass_card (by omega : 0 < j))) ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hl

theorem small_fit (hj : 1200 ≤ j) (ha : ∀ p ∈ S j, #(A p)*W j ≤ p^2) :
    Fit (Y j) (heightBits (j/10)) (cut (j/10) j) (2*10^9) (S j) A := by
  refine ⟨by unfold Y; positivity,by unfold cut; positivity,new_primes j,
    cut_large hj _,?_⟩
  intro p hp
  have hh : 2*(2*10^9)*(cut (j/10) j)^2 ≤ W j := by
    refine (Nat.mul_le_mul_right _ (show 2*(2*10^9) ≤ 2^32 by norm_num)).trans ?_
    rw [cut,W,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans ?_ ((ha _ hp).trans (Nat.pow_le_pow_left (numbers hj hp).2.2 2))
  rw [mul_comm (2*(2*10^9)),mul_assoc]
  exact Nat.mul_le_mul_left _ hh

theorem large_fit (hj : 1200 ≤ j) (ha : ∀ p ∈ S j, #(A p) ≤ e j) :
    Fit (Y j) (heightBits (10*j)) (cut (10*j) j) (2*10^9) (S j) A := by
  refine ⟨by unfold Y; positivity,by unfold cut; positivity,new_primes j,
    cut_large hj _,?_⟩
  intro p hp
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ha p hp))).trans ?_
  rw [e,← mul_assoc (2*(2*10^9)) 200,mul_assoc]
  refine (Nat.mul_le_mul_right _ (show 2*(2*10^9)*200 ≤ 2^40 by norm_num)).trans ?_
  rw [cut,Y,← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem small_factor (hj : 1200 ≤ j) : 2*10^9 ≤ lossFactor (j/10) := by
  refine le_trans (by norm_num : 2*10^9 ≤ 2^32) ?_
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 32 ≤ j/10-j/10/16) Nat.lt_two_pow_self.le

theorem large_factor (hj : 1200 ≤ j) : L j*(2*10^9) ≤ lossFactor (10*j) := by
  refine (Nat.mul_le_mul_left _ (show 2*10^9 ≤ 2^32 by norm_num)).trans ?_
  rw [L,lossFactor,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hb : 2*budget j ≤ 2^(10*j-10*j/16) := by
    rw [budget,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₀ : 32 ≤ budget j :=
    le_trans (by omega : 32 ≤ 9*j+j/4) Nat.lt_two_pow_self.le
  omega

def exponent (K : ℕ) := 2000*(K+1)

theorem scale (hj : 1200 ≤ j) (ha : j/10 ≤ a) (K : ℕ) :
    Y j ≤ 2^(exponent K*a) ∧ 4*(Y j)^K ≤ 2^(exponent K*a) := by
  have hh : 100*j + 2 ≤ 2000*a := by omega
  constructor
  · rw [Y,exponent]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · rw [Y,exponent,← pow_mul,show 4 = 2^2 by norm_num,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith

theorem block_upper (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j)
    (ha : j/10 ≤ a) {t : ℕ} (ht : t ≤ n+n) :
    q t ≤ 2^(2^(exponent K*a)) := by
  have hy := Y_large j (by omega)
  have hle : j ≤ n := le_trans (by omega : j ≤ Y j) ((lt_start j).le.trans hw.low)
  have hh := (h.secant 0 (n+n)).2
  rw [zero_add] at hh
  have hv : q t ≤ n^3+(n+n)*(n*n) :=
    ((h.1.monotone ht).trans hh).trans (Nat.add_le_add hw.first
      (Nat.mul_le_mul_left _ (hw.last.trans (Nat.mul_le_mul_right _ (hc.trans hle)))))
  have hn : 3 ≤ n := by omega
  calc
    _ ≤ n^4 := by
      linarith [Nat.mul_le_mul_right (n^3) hn]
    _ ≤ (2^((Y j)^K))^4 := Nat.pow_le_pow_left hw.high _
    _ ≤ _ := by
      rw [← pow_mul,mul_comm _ 4]
      exact Nat.pow_le_pow_right (by decide) (scale hj ha K).2

theorem bit_bounds {X : Finset ℕ} (h : Valid q) (w : Piece q i a H K X)
    (hH : H ≤ width a) {t : ℕ} (ht : t ∈ X) :
    t ≤ 2^(heightBits a) ∧ Height q i t ≤ 2^(heightBits a) := by
  have hh := w.inside _ ht
  have he : 2^(heightBits a) = (width a)^3 := by
    rw [width,heightBits,← pow_mul,mul_comm 3]
  rw [he]
  refine ⟨hh.le.trans (Nat.le_self_pow (by decide) _), (height_le h _ _).trans ?_⟩
  have hu := (Nat.sub_le_sub_right (h.gap_mono (Nat.add_le_add_left hh.le i)) (gap q i)).trans
    w.drift
  refine (Nat.mul_le_mul hh.le (hu.trans (Nat.mul_le_mul_right _ hH))).trans ?_
  exact le_of_eq (by ring)

theorem Piece.sub {X Y : Finset ℕ} (w : Piece q i a H K X) (hy : Y ⊆ X) :
    Piece q i a H K Y :=
  ⟨w.large,w.upper,w.drift,fun _ ht => w.inside _ (hy ht),fun _ ht => w.slow _ (hy ht)⟩

theorem sparse_image {α : Type*} {U : Finset α} {x : α → ℕ} (h : Valid q)
    (w : Piece q i a H (exponent K) (U.image x))
    (hj : 1200 ≤ j) (ha : j/10 ≤ a) (hr : Restriction a H (exponent K))
    (hi : Function.Injective x) (N L : ℕ) (hL : 0 < L)
    (hn : width a ≤ L*N) (hc : L*(2*10^9) ≤ lossFactor a) :
    Sparse U x (fun t => Height q i (x t)) (Y j) (heightBits a) (2*10^9) N := by
  intro V hv c hc' hb he
  have ht := hr q i (V.image x) h (w.sub (image_mono x hv)) _ (scale hj ha K).1 c hc' hb
    (by
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact he t ht)
  rw [card_image_of_injective _ hi] at ht
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [← mul_assoc]
  exact ((Nat.mul_le_mul_right _ hc).trans ht).trans hn

theorem short_piece (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j)
    {u : ℕ} (hu : u ∈ centers q o C (plan j)) :
    Piece q (o+u) (j/10) (limit C) (exponent K)
      ((allowed (b j) (mask q o C (B j)) u).image Fin.val) := by
  obtain ⟨_,h₁,h₂⟩ := (mem_filter.mp hu).2
  change u+b j ≤ B j at h₁
  change Calm q (o+u) (limit C) (2*B j) at h₂
  have hn := hw.left
  have hb := (sizes hj).2.trans hw.low
  have hr := hw.right
  have he : width (j/10) = b j := rfl
  refine ⟨by rw [he];omega,block_upper h hw hj hc le_rfl (by rw [he];omega),
    h₂ _ (by rw [he];omega),?_,?_⟩
  · intro t ht
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht
    exact r.isLt
  · intro t ht
    obtain ⟨r,hr',rfl⟩ := mem_image.mp ht
    have hm : Calm q (o+(u+r.val)) (limit C) (2*B j) := (mem_filter.mp hr').2
    rw [add_assoc]
    exact fun a ha => hm _ (by rw [he] at ha;omega)

theorem long_piece (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) {X : Finset ℕ} (hx : X ⊆ centers q o C (plan j)) :
    Piece q o (10*j) (limit C) (exponent K) X := by
  have he : width (10*j) = B j := rfl
  have hn := hw.left
  have hb := (sizes hj).2.trans hw.low
  have hr := hw.right
  refine ⟨by rw [he];omega,block_upper h hw hj hc (by omega) (by rw [he];omega),?_,?_,?_⟩
  · rw [he]
    have hd : Slope q o (B j) ≤ Slope q o (4*B j) :=
      Nat.sub_le_sub_right (h.gap_mono (by omega)) _
    exact (hd.trans hw.drift).trans (Nat.mul_le_mul_right _ (by unfold limit;omega))
  · intro u hu
    exact mem_range.mp (mem_filter.mp (hx hu)).1
  · intro u hu
    have hm : Calm q (o+u) (limit C) (2*B j) := (mem_filter.mp (hx hu)).2.2.2
    exact fun a ha => hm _ (by rw [he] at ha;omega)

theorem width_ge (hj : 1200 ≤ j) (ha : j/10 ≤ a) : j ≤ width a := by
  refine (tiny_large hj).trans ?_
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans Nat.lt_two_pow_self.le

theorem short (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (j/10) (limit C) (exponent K)) :
    Short q o C (plan j) := by
  intro u hu A ha
  let U := allowed (b j) (mask q o C (B j)) u
  let x : Fin (b j) → ℕ := Fin.val
  let y := fun t => Height q (o+u) (x t)
  have hp : Piece q (o+u) (j/10) (limit C) (exponent K) (U.image x) :=
    short_piece h hw hj hc hu
  have hs := sparse_image h hp hj le_rfl hr Fin.val_injective (b j) 1 (by decide)
    (by rw [one_mul];exact le_rfl) (by rw [one_mul];exact small_factor hj)
  have hh := fun (t : Fin (b j)) (ht : t ∈ U) =>
    bit_bounds h hp (hH.trans (width_ge hj le_rfl)) (mem_image_of_mem x ht)
  have hl : #U ≤ b j := U.card_le_univ.trans_eq (Fintype.card_fin _)
  exact sieve' (small_fit (A := A) hj ha) U x y (fun t ht => (hh t ht).1)
    (fun t ht => (hh t ht).2) hl hs

theorem long_points (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (10*j) (limit C) (exponent K))
    {X : Finset ℕ} (hx : X ⊆ centers q o C (plan j)) (hl : B j ≤ L j*#X)
    (ha : ∀ p ∈ S j, #(A p) ≤ e j) :
    10^9*pairs X (S j) (fun u p => point q o p u ∈ A p) ≤ #X*#(S j) := by
  have hp := long_piece h hw hj hc hx
  have hp' : Piece q o (10*j) (limit C) (exponent K) (X.image id) := by
    rw [image_id]
    exact hp
  have hs := sparse_image h hp' hj (by omega) hr Function.injective_id (#X) (L j)
    (by unfold L;positivity) hl (large_factor hj)
  have hh := fun t (ht : t ∈ X) =>
    bit_bounds h hp (hH.trans (width_ge hj (by omega))) ht
  rw [pairs_rows]
  convert sieve (large_fit hj ha) X id (Height q o) (fun t ht => (hh t ht).1)
    (fun t ht => (hh t ht).2) le_rfl hs using 1
  congr 1
  refine sum_congr rfl fun t _ => ?_
  unfold freq
  congr 2

theorem union_bound {X F : Finset ℕ} {f g : ℕ → ℕ → Prop}
    (hf : 10^9*pairs X F f ≤ #X*#F) (hg : 10^9*pairs X F g ≤ #X*#F) :
    1000000*pairs X F (fun u p => f u p ∨ g u p) ≤ #X*#F := by
  have he : pairs X F (fun u p => f u p ∨ g u p) ≤ pairs X F f + pairs X F g := by
    unfold pairs
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases h : f u p <;> by_cases h' : g u p <;> simp [h,h']
  omega

theorem long (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hk : 0 < K) (hk' : K ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (10*j) (limit C) (exponent K)) :
    Long q o C (plan j) := by
  intro X hx hl D A ha
  have hv := slopes h hw hj hk hk' hc (X := X)
    (fun _ hu => mem_range.mp (mem_filter.mp (hx hu)).1) hl D (fun p hp => (ha p hp).1)
  have hp := long_points (A := A) h hw hj hc hH hr hx hl (fun p hh => (ha p hh).2)
  exact union_bound hv hp

theorem target_of_curves (hcurve : CurveBound) : Bounty.Statement := by
  apply target_of_lists
  intro C K hc hk
  have hH : 0 < limit C := by unfold limit;positivity
  have hK : 0 < exponent K := by unfold exponent;positivity
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hcurve _ _ hH hK)
  filter_upwards [eventually_ge_atTop (1200+C+K+limit C+10*a)] with j hj
  intro n o q h hw
  exact ⟨short h hw (by omega) (by omega) (by omega) (ha (j/10) (by omega)),
    long h hw (by omega) (by omega) hk (by omega) (by omega) (ha (10*j) (by omega))⟩

end

end PlaneLists
end Bounty

/-!
# The determinant on a smooth residue class

Clear the divided difference in the second coordinate by multiplying
each row by an integer prime to p. After row subtraction one extracts
a difference in the first coordinate from every remaining row.
-/

namespace Bounty

open Finset Matrix
namespace SmoothDet

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {p : ℕ}

/-- Integer functions assembled from the two coordinates by ring operations. -/
inductive Form (z : ℕ → ℤ) : (ℕ → ℤ) → Prop
  | const (a : ℤ) : Form z (fun _ => a)
  | first : Form z (fun t => (t:ℤ))
  | second : Form z z
  | add {f g : ℕ → ℤ} (hf : Form z f) (hg : Form z g) : Form z (fun t => f t + g t)
  | mul {f g : ℕ → ℤ} (hf : Form z f) (hg : Form z g) : Form z (fun t => f t * g t)

variable {f g : ℕ → ℤ}

theorem Form.neg (hf : Form z f) : Form z (fun t => -f t) := by
  simpa using (Form.const (-1)).mul hf

theorem Form.sub (hf : Form z f) (hg : Form z g) : Form z (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Form.pow (hf : Form z f) (m : ℕ) : Form z (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using (Form.const (z := z) 1)
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem Form.sum {α : Type*} (s : Finset α) (F : α → ℕ → ℤ)
    (hf : ∀ a ∈ s, Form z (F a)) : Form z (fun t => ∑ a ∈ s, F a t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Form.const (z := z) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih (fun b hb => hf _ (mem_insert_of_mem hb)))

/-- The cleared divided difference for the second coordinate. -/
def Local (z : ℕ → ℤ) (p : ℕ) (U : Finset ℕ) :=
  ∀ u ∈ U, ∃ D C : ℕ → ℤ, Form z D ∧ Form z C ∧
    ∀ t ∈ U, (p:ℤ) ∣ (t:ℤ)-u ∧ ¬(p:ℤ) ∣ D t ∧
      D t * (z t - z u) = ((t:ℤ)-u)*C t

theorem divide {u : ℕ} {D C : ℕ → ℤ} (hd : Form z D) (hc : Form z C)
    (he : ∀ t ∈ U, D t * (z t-z u) = ((t:ℤ)-u)*C t)
    (hf : Form z f) :
    ∃ g : ℕ → ℤ, Form z g ∧ ∀ t ∈ U, D t * (f t-f u) = ((t:ℤ)-u)*g t := by
  induction hf with
  | const a => exact ⟨_,Form.const 0,fun t _ => by simp⟩
  | first => exact ⟨D,hd,fun t _ => mul_comm _ _⟩
  | second => exact ⟨C,hc,he⟩
  | @add f g hf hg ih₁ ih₂ =>
    obtain ⟨f',hf',he₁⟩ := ih₁
    obtain ⟨g',hg',he₂⟩ := ih₂
    refine ⟨_,hf'.add hg',fun t ht => ?_⟩
    dsimp
    linear_combination he₁ t ht + he₂ t ht
  | @mul f g hf hg ih₁ ih₂ =>
    obtain ⟨f',hf',he₁⟩ := ih₁
    obtain ⟨g',hg',he₂⟩ := ih₂
    refine ⟨_,(hf'.mul hg).add ((Form.const (f u)).mul hg'),fun t ht => ?_⟩
    dsimp
    linear_combination g t * he₁ t ht + f u * he₂ t ht

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => n+tri n

/-- The triangular valuation on a smooth residue class follows by
successive row subtractions, without making a choice of a lift. -/
theorem local_dvd (hp : p.Prime) (hl : Local z p U) {n : ℕ} (r : Fin n → ℕ)
    (hr : ∀ i, r i ∈ U) (F : Fin n → ℕ → ℤ) (hf : ∀ j, Form z (F j)) :
    (p:ℤ)^(tri n) ∣ (Matrix.of (fun i j => F j (r i))).det := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    let u := r 0
    obtain ⟨D,C,hd,hc,he⟩ := hl u (hr 0)
    choose G hg hq using fun j =>
      divide hd hc (fun t ht => (he t ht).2.2) (hf j)
    let M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of (fun i j => F j (r i))
    let d := fun i => if i = 0 then (1:ℤ) else D (r i)
    let c := fun i => if i = 0 then (0:ℤ) else D (r i)
    let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
      Matrix.of fun i j => if i = 0 then F j u else ((r i:ℤ)-u)*G j (r i)
    have heq : (∏ i, d i)*M.det = B.det := by
      rw [← det_mul_column]
      refine det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) ?_
      intro i j
      by_cases h : i = 0
      · subst i
        simp [M,B,u,d,c]
      · simp only [of_apply,M,B,d,c,ite_eq_right h,ite_true]
        have hz := hq j (r i) (hr i)
        linear_combination hz
    have hp' := Nat.prime_iff_prime_int.mp hp
    have hu : ¬(p:ℤ) ∣ ∏ i, d i := by
      rw [hp'.dvd_finsetProd_iff]
      rintro ⟨i,_,hh⟩
      unfold d at hh
      split at hh
      · exact hp'.not_dvd_one hh
      · exact (he _ (hr i)).2.1 hh
    change (p:ℤ)^(tri (n+1)) ∣ M.det
    apply hp'.pow_dvd_of_dvd_mul_left _ hu
    rw [heq,det_succ_row_zero]
    refine dvd_sum (fun j _ => dvd_mul_of_dvd_right ?_ _)
    let s := fun i : Fin n => r i.succ
    let v := fun i : Fin n => (s i:ℤ) - u
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun i k => G (j.succAbove k) (s i))
    have h₁ : B.submatrix Fin.succ j.succAbove = Matrix.of (fun i k => v i * A i k) := by
      ext i k
      simp [B,v,A,s]
    have hv : (p:ℤ)^n ∣ ∏ i, v i := by
      have hh : (∏ _i : Fin n, (p:ℤ)) ∣ ∏ i, v i :=
        prod_dvd_prod_of_dvd _ _ fun i _ => (he _ (hr i.succ)).1
      simpa only [prod_const,card_univ,Fintype.card_fin] using hh
    rw [h₁,det_mul_column,tri,pow_add]
    exact mul_dvd_mul hv (ih s (fun i => hr i.succ) (fun k => G (j.succAbove k))
      (fun _ => hg _))

end

end SmoothDet
end Bounty

/-!
# Quadratic graphs as polynomial roots

Two relations on five columns force a quadratic graph. Large pieces
on such graphs are controlled by the ordinary root bound over the
polynomial ring over the rationals.
-/

namespace Bounty

open Finset Polynomial
namespace Polys

noncomputable section
open Classical

variable {R : Type*} [CommRing R] {m : ℕ}

def make (c : Fin m → R) : R[X] := ∑ i, C (c i) * X^i.val

theorem make_coeff (c : Fin m → R) (i : Fin m) :
    (make c).coeff i = c i := by
  rw [make,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Fin.val_inj]
  exact Fintype.sum_ite_eq _ _

theorem make_zero {c : Fin m → R} (h : make c = 0) (i : Fin m) : c i = 0 := by
  rw [← make_coeff c i,h,coeff_zero]

theorem make_eval (c : Fin m → R) (x : R) :
    (make c).eval x = ∑ i, c i*x^i.val := by
  simp [make,eval_finsetSum]

theorem make_deg [Nontrivial R] (c : Fin m → R) :
    (make c).natDegree ≤ m-1 := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans ?_)
  rw [natDegree_X_pow]
  omega

theorem nat_roots [IsDomain R] [CharZero R] {Q : R[X]} (hq : Q ≠ 0) {U : Finset ℕ}
    (hu : ∀ t ∈ U, Q.eval (t:R) = 0) : #U ≤ Q.natDegree := by
  have he : #U ≤ #Q.roots.toFinset := by
    apply card_le_card_of_injOn (fun t : ℕ => (t:R))
    · intro t ht
      exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (hu t ht))
    · exact Nat.cast_injective.injOn
  exact he.trans (Q.roots.toFinset_card_le.trans (card_roots' Q))

theorem nat_zero [IsDomain R] [CharZero R] {Q : R[X]} {U : Finset ℕ}
    (hc : Q.natDegree < #U) (hu : ∀ t ∈ U, Q.eval (t:R) = 0) : Q = 0 :=
  by_contra fun h => hc.not_ge (nat_roots h hu)

theorem four {U : Finset ℕ} (hu : 5 ≤ #U) {a b c d e : ℤ}
    (h : ∀ t ∈ U, a + b*t + c*(t:ℤ)^2 + d*(t:ℤ)^3 + e*(t:ℤ)^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let v : Fin 5 → ℤ := ![a,b,c,d,e]
  have hz : make v = 0 := by
    apply nat_zero (U := U) (lt_of_le_of_lt (make_deg v) hu)
    intro t ht
    rw [make_eval]
    simp [Fin.sum_univ_succ,v]
    linear_combination h t ht
  exact ⟨make_zero hz 0,make_zero hz 1,make_zero hz 2,make_zero hz 3,make_zero hz 4⟩

def quad (a b c : ℚ) : ℚ[X] := make ![a,b,c]

theorem quad_deg (a b c : ℚ) : (quad a b c).natDegree ≤ 2 := make_deg _

theorem quad_eval (a b c t : ℚ) : (quad a b c).eval t = a+b*t+c*t^2 := by
  simp [quad,make_eval,Fin.sum_univ_succ]
  ring

def graph (P : ℚ[X]) (z : ℕ → ℤ) (t : ℕ) := P.eval (t:ℚ) = z t

/-- Eliminate z from a cubic-graph relation and another relation linear
in z with a linear leading coefficient. -/
theorem eliminate {U : Finset ℕ} (hu : 5 ≤ #U) (z : ℕ → ℤ)
    {a b c d e A B C D E : ℤ}
    (h : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0))
    (g : ¬(A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0))
    (hh : ∀ t ∈ U, a+b*t+c*(t:ℤ)^2+d*z t+e*(t:ℤ)^3 = 0)
    (hg : ∀ t ∈ U, A+B*t+C*(t:ℤ)^2+D*z t+E*((t:ℤ)*z t) = 0) :
    ∃ P : ℚ[X], P.natDegree ≤ 2 ∧ ∀ t ∈ U, graph P z t := by
  have hd : d ≠ 0 := by
    intro hd
    obtain ⟨ha,hb,hc,he,_⟩ := four hu (a := a) (b := b) (c := c) (d := e) (e := 0)
      (fun t ht => by simpa [hd] using hh t ht)
    exact h ⟨ha,hb,hc,hd,he⟩
  have he : e = 0 := by
    by_contra he
    obtain ⟨ha,hb,hc,hh₃,hh₄⟩ := four hu (a := D*a-d*A) (b := D*b+E*a-d*B)
      (c := D*c+E*b-d*C) (d := D*e+E*c) (e := E*e) (fun t ht => by
        linear_combination (D+E*(t:ℤ))*hh t ht - d*hg t ht)
    have hE := (mul_eq_zero.mp hh₄).resolve_right he
    rw [hE,zero_mul,add_zero] at hh₃
    have hD := (mul_eq_zero.mp hh₃).resolve_right he
    simp only [hE,hD,zero_mul,zero_add,zero_sub,neg_eq_zero,mul_eq_zero,hd,false_or] at ha hb hc
    exact g ⟨ha,hb,hc,hD,hE⟩
  refine ⟨quad (-a/d) (-b/d) (-c/d),quad_deg _ _ _,fun t ht => ?_⟩
  unfold graph
  rw [quad_eval]
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hq : (a:ℚ)+b*t+c*(t:ℚ)^2+d*z t = 0 := by
    have ht' := hh t ht
    rw [he,zero_mul,add_zero] at ht'
    exact_mod_cast ht'
  field_simp
  linear_combination -hq

def nested (c : Fin m × Fin m → ℤ) : Polynomial (ℚ[X]) :=
  make (fun j => make (fun i => (c (i,j):ℚ)))

theorem nested_ne {c : Fin m × Fin m → ℤ} (hc : c ≠ 0) : nested c ≠ 0 := by
  intro he
  apply hc
  ext ⟨i,j⟩
  have h : (c (i,j):ℚ) = 0 := make_zero (make_zero he j) i
  exact_mod_cast h

theorem nested_deg (c : Fin m × Fin m → ℤ) (P : ℚ[X]) (hp : P.natDegree ≤ 2) :
    ((nested c).eval P).natDegree ≤ 3*m := by
  rw [nested,make_eval]
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine natDegree_mul_le.trans (le_trans
    (Nat.add_le_add (make_deg _) (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp))) ?_)
  omega

theorem nested_eval (c : Fin m × Fin m → ℤ) (P : ℚ[X]) (z : ℕ → ℤ) (t : ℕ)
    (ht : graph P z t) (he : ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0) :
    ((nested c).eval P).eval (t:ℚ) = 0 := by
  have h : ∑ s, (c s:ℚ) * ((t:ℚ)^s.1.val * (z t:ℚ)^s.2.val) = 0 := by
    exact_mod_cast he
  unfold graph at ht
  rw [nested,make_eval,eval_finsetSum]
  rw [Fintype.sum_prod_type,sum_comm] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_pow,ht,make_eval,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

def graphs (c : Fin m × Fin m → ℤ) :=
  {P ∈ (nested c).roots.toFinset | P.natDegree ≤ 2}

theorem graphs_card (c : Fin m × Fin m → ℤ) : #(graphs c) ≤ m :=
  (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((make_deg _).trans (Nat.sub_le _ _))))

theorem mem_graphs {c : Fin m × Fin m → ℤ} (hc : c ≠ 0) {U : Finset ℕ} (hu : 3*m < #U)
    (P : ℚ[X]) (hp : P.natDegree ≤ 2) (z : ℕ → ℤ)
    (ht : ∀ t ∈ U, graph P z t)
    (he : ∀ t ∈ U, ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0) :
    P ∈ graphs c := by
  refine mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (nested_ne hc)).mpr ?_),hp⟩
  exact nat_zero (U := U) ((nested_deg c P hp).trans_lt hu)
    (fun t h => nested_eval c P z t (ht t h) (he t h))

end

end Polys
end Bounty

/-!
# Two determinants on five points

The two fifth columns are X³ and XZ. Both determinants vanish by
size and divisibility. The resulting relations force each large smooth
residue class onto one of the global quadratic graphs.
-/

namespace Bounty

open Finset Matrix SmoothDet Polys IntegralDet RankTest
namespace Cells

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {p W : ℕ}

def five (z : ℕ → ℤ) (k : Bool) (t : ℕ) : Fin 5 → ℤ :=
  ![1,t,(t:ℤ)^2,z t,if k then (t:ℤ)*z t else (t:ℤ)^3]

def size (W : ℕ) : Fin 5 → ℕ := ![1,W,W^2,W^2,W^3]

theorem five_form (z : ℕ → ℤ) (k : Bool) (j : Fin 5) :
    Form z (fun t => five z k t j) := by
  fin_cases j
  · exact Form.const 1
  · exact Form.first
  · exact (Form.first (z := z)).pow 2
  · exact Form.second
  · cases k
    · exact (Form.first (z := z)).pow 3
    · exact (Form.first (z := z)).mul Form.second

theorem five_small {t : ℕ} (ht : t ≤ W) (hz : (z t).natAbs ≤ W^2)
    (k : Bool) (j : Fin 5) : (five z k t j).natAbs ≤ size W j := by
  fin_cases j
  · exact le_rfl
  · exact ht
  · simpa [five,size,Int.natAbs_pow] using Nat.pow_le_pow_left ht 2
  · exact hz
  · cases k
    · simpa [five,size,Int.natAbs_pow] using Nat.pow_le_pow_left ht 3
    · simpa [five,size,Int.natAbs_mul,pow_succ' W 2] using Nat.mul_le_mul ht hz

theorem vol (W : ℕ) : (Fintype.card (Fin 5)).factorial * ∏ j, size W j = 120*W^8 := by
  simp [size,Fin.prod_univ_succ, Nat.factorial]
  ring

theorem relation (hp : p.Prime) (hl : Local z p U)
    (hw : 0 < W) (hb : 120*W^8 < p^10) (hx : ∀ t ∈ U, t ≤ W)
    (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2) (k : Bool) :
    ∃ a b c d e : ℤ, ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∧
    ∀ t ∈ U, a+b*t+c*(t:ℤ)^2+d*z t+e*(if k then (t:ℤ)*z t else (t:ℤ)^3) = 0 := by
  have hpos : ∀ j, 0 < size W j := by
    intro j
    fin_cases j <;> simp [size,hw]
  rcases selection U (five z k) (size W) hpos (fun t ht => five_small (hx t ht) (hz t ht) k)
    with ⟨f,hf,hd⟩ | ⟨c,hc,_,he⟩
  · have hv : p^10 ∣ (Matrix.of (fun i => five z k (f i))).det.natAbs := by
      have hv' := Int.natAbs_dvd_natAbs.mpr
        (local_dvd hp hl f hf (fun j t => five z k t j) (five_form z k))
      simpa only [Int.natAbs_pow,Int.natAbs_natCast,show tri 5 = 10 from rfl] using hv'
    have hu := det_bound (Matrix.of (fun i => five z k (f i))) (size W)
      (fun i j => five_small (hx _ (hf i)) (hz _ (hf i)) k j)
    rw [vol] at hu
    exact (hb.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hv).trans hu)).elim
  · refine ⟨c 0,c 1,c 2,c 3,c 4,?_,?_⟩
    · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
      apply hc
      ext i
      fin_cases i <;> assumption
    · intro t ht
      have ht' := he t ht
      simp [five,Fin.sum_univ_succ] at ht'
      simpa only [add_assoc,mul_ite] using ht'

theorem local_graph (hp : p.Prime) (hl : Local z p U)
    (hw : 0 < W) (hb : 120*W^8 < p^10) (hx : ∀ t ∈ U, t ≤ W)
    (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2) (hu : 5 ≤ #U) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ 2 ∧ ∀ t ∈ U, graph P z t := by
  obtain ⟨_,_,_,_,_,h,hh⟩ := relation hp hl hw hb hx hz false
  obtain ⟨_,_,_,_,_,g,hg⟩ := relation hp hl hw hb hx hz true
  exact eliminate hu z h g hh hg

def onGraph {m : ℕ} (c : Grid m → ℤ) (z : ℕ → ℤ) (t : ℕ) :=
  ∃ P ∈ graphs c, graph P z t

theorem local_card {m : ℕ} {c : Grid m → ℤ} (hc : c ≠ 0)
    (hp : p.Prime) (hl : Local z p U)
    (hw : 0 < W) (hb : 120*W^8 < p^10) (hx : ∀ t ∈ U, t ≤ W)
    (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2)
    (he : ∀ t ∈ U, ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0)
    (ho : ∀ t ∈ U, ¬onGraph c z t) :
    #U ≤ 3*m+4 := by
  by_contra! hbig
  obtain ⟨P,hp',ht⟩ := local_graph hp hl hw hb hx hz (by omega)
  have hP := mem_graphs hc (by omega : 3*m < #U) P hp' z ht he
  obtain ⟨t,hu⟩ := card_pos.mp (show 0 < #U by omega)
  exact ho t hu ⟨P,hP,ht t hu⟩

end

end Cells
end Bounty

/-!
# Recovering a smooth equation by differentiation

Discard the first coordinates at which every coefficient is zero.
For every remaining point choose the derivative immediately before
the first nonzero derivative. A prime preserving that nonvanishing
makes the divided difference usable on the entire residue class.
-/

namespace Bounty

open Finset SmoothDet Polys IntegralDet
namespace Jets

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {p m k : ℕ}

def coeff (c : Grid m → ℤ) (x : ℤ) (j : Fin m) :=
  ∑ i : Fin m, c (i,j) * x^i.val

def jet (c : Grid m → ℤ) (k : ℕ) (x y : ℤ) : ℤ :=
  ∑ j : Fin m, coeff c x j * (j.val.descFactorial k : ℤ)*y^(j.val-k)

variable {c : Grid m → ℤ}

theorem jet_zero (c : Grid m → ℤ) (x y : ℤ) :
    jet c 0 x y = ∑ s, c s * (x^s.1.val * y^s.2.val) := by
  simp only [jet,coeff,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_one,mul_one,
    Fintype.sum_prod_type,sum_mul,mul_assoc]
  exact sum_comm

/-- Pick the first order with nonzero derivative. Its predecessor
has a simple root in the second variable. -/
theorem pick_jet {x y : ℤ} (hx : ∃ j, coeff c x j ≠ 0)
    (he : jet c 0 x y = 0) :
    ∃ k < m, jet c k x y = 0 ∧ jet c (k+1) x y ≠ 0 := by
  let S := {j ∈ (univ : Finset (Fin m)) | coeff c x j ≠ 0}
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := hx
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let a := S.max' hs
  have ha : coeff c x a ≠ 0 := (mem_filter.mp (S.max'_mem hs)).2
  have hb : jet c a.val x y ≠ 0 := by
    rw [jet,sum_eq_single a]
    · rw [Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one]
      exact mul_ne_zero ha (by exact_mod_cast (Nat.factorial_pos _).ne')
    · intro j _ hj
      by_cases hh : coeff c x j = 0
      · rw [hh,zero_mul,zero_mul]
      · have hle : j ≤ a := S.le_max' _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
        have hlt : j.val < a.val := lt_of_le_of_ne hle (fun h => hj (Fin.ext h))
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,Nat.cast_zero,mul_zero,zero_mul]
    · exact fun h => False.elim (h (mem_univ _))
  have H : ∃ b, jet c b x y ≠ 0 := ⟨_,hb⟩
  have h₁ := Nat.find_spec H
  have h₂ := Nat.find_min' H hb
  have h₃ : Nat.find H ≠ 0 := fun h => h₁ (h ▸ he)
  exact ⟨Nat.find H-1,by omega,not_ne_iff.mp (Nat.find_min H (by omega)),by
    rw [Nat.sub_add_cancel (by omega)]
    exact h₁⟩

theorem coeff_bad {X : Finset ℕ} (hc : c ≠ 0)
    (hx : ∀ t ∈ X, ∀ j, coeff c t j = 0) : #X ≤ m := by
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hc
  let v : Fin m → ℤ := fun i => c (i,j)
  have hv : make v ≠ 0 := fun h => hij (make_zero h i)
  have he : ∀ t ∈ X, (make v).eval (t:ℤ) = 0 := by
    intro t ht
    rw [make_eval]
    exact hx _ ht j
  exact (nat_roots hv he).trans ((make_deg v).trans (Nat.sub_le _ _))

def diff (x u : ℤ) (r : ℕ) := ∑ i ∈ range r, x^i * u^(r-1-i)

theorem diff_form {f : ℕ → ℤ} (hf : Form z f) (u : ℤ) (r : ℕ) :
    Form z (fun t => diff (f t) u r) :=
  Form.sum (range r) (fun i t => f t ^ i * u^(r-1-i))
    (fun i _ => (hf.pow i).mul (Form.const _))

def dx (c : Grid m → ℤ) (k : ℕ) (x u v : ℤ) :=
  ∑ j : Fin m, (∑ i : Fin m, c (i,j) * diff x u i.val) *
    (j.val.descFactorial k:ℤ) * v^(j.val-k)

def dy (c : Grid m → ℤ) (k : ℕ) (x y v : ℤ) :=
  ∑ j : Fin m, coeff c x j * (j.val.descFactorial k:ℤ) * diff y v (j.val-k)

theorem forms (c : Grid m → ℤ) (k : ℕ) (u v : ℤ) (z : ℕ → ℤ) :
    Form z (fun t => dx c k t u v) ∧ Form z (fun t => dy c k t (z t) v) := by
  constructor
  · unfold dx
    refine Form.sum univ (fun j t => (∑ i : Fin m, c (i,j) * diff t u i.val) *
      (j.val.descFactorial k:ℤ) * v^(j.val-k)) (fun j _ => ?_)
    exact ((Form.sum univ (fun i t => c (i,j) * diff t u i.val)
      (fun i _ => (Form.const _).mul (diff_form Form.first u i.val))).mul
        (Form.const _)).mul (Form.const _)
  · unfold dy
    refine Form.sum univ (fun j t => coeff c t j * (j.val.descFactorial k:ℤ) *
      diff (z t) v (j.val-k)) (fun j _ => ?_)
    exact ((Form.sum univ (fun i t => c (i,j) * (t:ℤ)^i.val)
      (fun i _ => (Form.const _).mul (Form.first.pow i.val))).mul
        (Form.const _)).mul (diff_form Form.second _ _)

theorem factor_x (c : Grid m → ℤ) (k : ℕ) (x u v : ℤ) :
    (x-u)*dx c k x u v = jet c k x v - jet c k u v := by
  rw [dx,mul_sum,jet,jet,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul,← sub_mul,← mul_assoc,← mul_assoc,coeff,coeff,
    mul_sum,← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [diff,← mul_sub,← geom_sum₂_mul]
  ring

theorem factor_y (c : Grid m → ℤ) (k : ℕ) (x y v : ℤ) :
    dy c k x y v * (y-v) = jet c k x y - jet c k x v := by
  rw [dy,sum_mul,jet,jet,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc _ (diff _ _ _),diff,geom_sum₂_mul,mul_sub]

theorem dy_self (c : Grid m → ℤ) (k : ℕ) (x y : ℤ) :
    dy c k x y y = jet c (k+1) x y := by
  rw [dy,jet]
  refine sum_congr rfl fun j _ => ?_
  rw [diff,geom_sum₂_self,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
  ring

theorem dy_mod {x y v : ℤ} (h : (y:ZMod p) = v) :
    (dy c k x y v : ZMod p) = jet c (k+1) x y := by
  rw [← dy_self]
  simp only [dy,diff,Int.cast_sum,Int.cast_mul,Int.cast_pow,h]

theorem local_of_jet (he : ∀ t ∈ U, jet c k t (z t) = 0)
    (hd : ∀ t ∈ U, (jet c (k+1) t (z t) : ZMod p) ≠ 0)
    (hm : ∀ t ∈ U, ∀ u ∈ U, (t:ZMod p) = u ∧ (z t:ZMod p) = z u) :
    Local z p U := by
  intro u hu
  obtain ⟨hx,hy⟩ := forms c k u (z u) z
  refine ⟨_,_,hy,hx.neg,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hm t ht u hu
  refine ⟨?_,?_,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,h₁,sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,dy_mod h₂]
    exact hd t ht
  · rw [factor_y,mul_neg,factor_x,he t ht,he u hu]
    ring

def polyAt (c : Grid m → ℤ) (k : ℕ) (x : ZMod p) : Polynomial (ZMod p) :=
  ∑ j : Fin m, Polynomial.C ((∑ i : Fin m, (c (i,j):ZMod p) * x^i.val) *
    (j.val.descFactorial k : ZMod p)) * Polynomial.X^(j.val-k)

theorem poly_eval (c : Grid m → ℤ) (p k : ℕ) (x y : ℤ) :
    (polyAt c k (x:ZMod p)).eval (y:ZMod p) = jet c k x y := by
  simp [polyAt,Polynomial.eval_finsetSum,jet,coeff]

theorem poly_degree [Fact p.Prime] (c : Grid m → ℤ) (k : ℕ) (x : ZMod p) :
    (polyAt c k x).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans ?_)
  rw [Polynomial.natDegree_X_pow]
  omega

theorem derivative (c : Grid m → ℤ) (k : ℕ) (x : ZMod p) :
    Polynomial.derivative (polyAt c k x) = polyAt c (k+1) x := by
  rw [polyAt,polyAt,Polynomial.derivative_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.derivative_C_mul_X_pow,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub,
    mul_assoc,mul_comm (_:ZMod p) (↑(j.val-k):ZMod p)]

theorem fiber_bound {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) {M : ℕ}
    (hb : ∀ b ∈ t, #{a ∈ s | f a = b} ≤ M) : #s ≤ #t*M := by
  have hs := sum_card_fiberwise_eq_card_filter s t f
  rw [filter_true_of_mem hf] at hs
  rw [← hs,← smul_eq_mul,← sum_const]
  exact sum_le_sum hb

theorem residue_bound [Fact p.Prime] {s : Finset ℕ}
    (he : ∀ t ∈ s, jet c k t (z t) = 0)
    (hd : ∀ t ∈ s, (jet c (k+1) t (z t) : ZMod p) ≠ 0)
    {M : ℕ} (hb : ∀ U ⊆ s, Local z p U → #U ≤ M) :
    #s ≤ p*(m*M) := by
  have hh : #(univ : Finset (ZMod p)) = p := by rw [card_univ,ZMod.card]
  conv_rhs => lhs; rw [← hh]
  refine fiber_bound (f := fun t : ℕ => (t : ZMod p)) (fun _ _ => mem_univ _) ?_
  intro x _
  let S : Finset ℕ := s.filter (fun t : ℕ => (t:ZMod p) = x)
  let Q := polyAt c k x
  have hroots (t : ℕ) (ht : t ∈ S) : (z t:ZMod p) ∈ Q.roots.toFinset := by
    obtain ⟨ht',hv⟩ := mem_filter.mp ht
    have hv' : (↑(t:ℤ) : ZMod p) = x := by rw [Int.cast_natCast];exact hv
    have hn : Q ≠ 0 := by
      intro hz
      specialize hd t ht'
      apply hd
      rw [← poly_eval,hv',← derivative]
      change (Polynomial.derivative Q).eval _ = _
      rw [hz,Polynomial.derivative_zero,Polynomial.eval_zero]
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr ?_)
    change Q.eval (z t:ZMod p) = _
    rw [show Q = polyAt c k (↑(t:ℤ):ZMod p) by rw [hv'],poly_eval,he t ht',Int.cast_zero]
  apply le_trans (b := #Q.roots.toFinset * M)
  · refine fiber_bound (f := fun t => (z t:ZMod p)) hroots ?_
    intro y _
    let U := {t ∈ S | (z t:ZMod p) = y}
    have hu : U ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
    apply hb U hu
    apply local_of_jet (c := c) (k := k) (fun t ht => he t (hu ht))
      (fun t ht => hd t (hu ht))
    intro t ht u hu'
    obtain ⟨ht₀,ht₁⟩ := mem_filter.mp ht
    obtain ⟨hu₀,hu₁⟩ := mem_filter.mp hu'
    exact ⟨(mem_filter.mp ht₀).2.trans (mem_filter.mp hu₀).2.symm,ht₁.trans hu₁.symm⟩
  · exact Nat.mul_le_mul_right _ (Q.roots.toFinset_card_le.trans
      ((Polynomial.card_roots' _).trans (poly_degree _ _ _)))

theorem jet_size {x y : ℤ} {B Z : ℕ} (hb : ∀ s, (c s).natAbs ≤ B)
    (hx : x.natAbs ≤ Z) (hy : y.natAbs ≤ Z) (hm : m ≤ Z) (hk : k ≤ m) (hz : 0 < Z) :
    (jet c k x y).natAbs ≤ m*(m*(B*Z^m)*Z^m*Z^m) := by
  have ha (j : Fin m) : (coeff c x j).natAbs ≤ m*(B*Z^m) := by
    unfold coeff
    refine (Int.natAbs_sum_le _ _).trans (le_trans
      (b := ∑ _i : Fin m, B*Z^m) (sum_le_sum ?_) (by simp))
    intro i _
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.mul_le_mul (hb _) ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right hz i.isLt.le))
  unfold jet
  refine (Int.natAbs_sum_le _ _).trans (le_trans
    (b := ∑ _j : Fin m, m*(B*Z^m)*Z^m*Z^m) (sum_le_sum ?_) (by simp))
  intro j _
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul (ha j) ((Nat.descFactorial_le_pow _ _).trans
    ((Nat.pow_le_pow_left (j.isLt.le.trans hm) _).trans (Nat.pow_le_pow_right hz hk))))
    ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hz (by omega)))

def jetBits (m T : ℕ) := (2+2*T)*m*m^2 + 3*T*m + 2*T

theorem jet_height {x y : ℤ} {T : ℕ}
    (hb : ∀ s, (c s).natAbs ≤ RankTest.heightMax m T)
    (hx : x.natAbs ≤ 2^T) (hy : y.natAbs ≤ 2^T) (hm : m ≤ 2^T) (hk : k ≤ m) :
    (jet c k x y).natAbs ≤ 2^(jetBits m T) := by
  refine (jet_size hb hx hy hm hk (by positivity)).trans ?_
  refine (Nat.mul_le_mul hm (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)))).trans ?_
  rw [RankTest.heightMax,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold jetBits
  exact le_of_eq (by ring)

end

end Jets
end Bounty

/-!
# Covering integer points by quadratic graphs

A small set of primes suffices for the derivative tests. Off the
quadratic graphs, count by order of differentiation, prime, and
smooth residue class. The result requires no irreducibility hypothesis.
-/

namespace Bounty

open Finset SmoothDet Polys IntegralDet RankTest Jets Cells ConvexPrimes Bounty.Cycle
namespace CurveCover

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {m T W Y : ℕ} {F : Finset ℕ}
  {c : Grid m → ℤ}

theorem cover_bound {α β : Type*} {s : Finset α} {t : Finset β} {M : ℕ}
    (P : α → β → Prop) (hc : ∀ a ∈ s, ∃ b ∈ t, P a b)
    (hb : ∀ b ∈ t, ∀ V ⊆ s, (∀ a ∈ V, P a b) → #V ≤ M) :
    #s ≤ #t*M := by
  have hs : s ⊆ t.biUnion (fun b => s.filter (fun a => P a b)) := by
    intro a ha
    obtain ⟨b,hb',he⟩ := hc a ha
    exact mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨ha,he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun b hb' => hb b hb' _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

theorem some_prime (hf : primes F) (hs : T < #F) {a : ℤ} (ha : a ≠ 0)
    (hm : a.natAbs ≤ 2^T) : ∃ p ∈ F, (a:ZMod p) ≠ 0 := by
  by_contra! h
  have he : ∀ p ∈ F, (a.natAbs:ZMod p) = ((0:ℕ):ZMod p) := by
    intro p hp
    rw [ZMod.natCast_eq_natCast_iff,Nat.modEq_zero_iff_dvd]
    have ht := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h _ hp))
    simpa only [Int.natAbs_natCast] using ht
  have hx := Collisions.separate hf hm (Nat.zero_le _) (Int.natAbs_pos.mpr ha).ne'
  rw [filter_true_of_mem he] at hx
  omega

def vanishes (c : Grid m → ℤ) (z : ℕ → ℤ) (t : ℕ) :=
  ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0

def good (c : Grid m → ℤ) (z : ℕ → ℤ) (t : ℕ) (a : ℕ × ℕ) :=
  jet c a.1 t (z t) = 0 ∧ (jet c (a.1+1) t (z t) : ZMod a.2) ≠ 0

theorem off_graph (hc : c ≠ 0) (hf : primes F) (hs : jetBits m T < #F)
    (hw : 0 < W) (hb : ∀ p ∈ F, 120*W^8 < p^10) (hp : ∀ p ∈ F, p ≤ Y)
    (hx : ∀ t ∈ U, t ≤ W) (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2)
    (hu : ∀ t ∈ U, t ≤ 2^T ∧ (z t).natAbs ≤ 2^T)
    (hm : m ≤ 2^T) (hh : ∀ s, (c s).natAbs ≤ heightMax m T)
    (he : ∀ t ∈ U, vanishes c z t) (ho : ∀ t ∈ U, ¬onGraph c z t) :
    #U ≤ m + m * #F * (Y * (m*(3*m+4))) := by
  let h := fun t : ℕ => ∀ j, Jets.coeff c t j = 0
  rw [← card_filter_add_card_filter_not h]
  apply Nat.add_le_add (coeff_bad hc (fun _ ht => (mem_filter.mp ht).2))
  let V := U.filter fun t => ¬h t
  have hv : V ⊆ U := filter_subset _ _
  have hend : #(range m ×ˢ F) = m * #F := by rw [card_product,card_range]
  rw [← hend]
  apply cover_bound (good c z)
  · intro t ht
    have ht' := hv ht
    have hn : ∃ j, Jets.coeff c t j ≠ 0 := not_forall.mp (mem_filter.mp ht).2
    obtain ⟨k,hk,h₁,h₂⟩ := pick_jet (y := z t) hn (by rw [jet_zero];exact he _ ht')
    have hx' : (t:ℤ).natAbs ≤ 2^T := (hu t ht').1
    obtain ⟨p,hp',hd⟩ := some_prime hf hs h₂ (jet_height hh hx' (hu t ht').2 hm hk)
    exact ⟨(k,p),mem_product.mpr ⟨mem_range.mpr hk,hp'⟩,h₁,hd⟩
  · rintro ⟨k,p⟩ hkp S hS hg
    have hp' : p ∈ F := (mem_product.mp hkp).2
    let _ : Fact p.Prime := ⟨hf _ hp'⟩
    refine le_trans (residue_bound (c := c) (k := k) (z := z) (p := p)
      (fun _ ht => (hg _ ht).1) (fun _ ht => (hg _ ht).2) ?_)
      (Nat.mul_le_mul_right _ (hp _ hp'))
    intro X hX hl
    have hi := hX.trans (hS.trans hv)
    exact local_card hc (hf _ hp') hl hw (hb p hp') (fun t ht => hx t (hi ht))
      (fun t ht => hz t (hi ht)) (fun t ht => he t (hi ht)) (fun t ht => ho t (hi ht))

def residueCost (m T Y : ℕ) := m + m * (jetBits m T+1) * (Y * (m*(3*m+4)))

theorem algebraic_cover {G : ℕ} (hc : c ≠ 0) (hf : primes F) (hs : jetBits m T < #F)
    (hw : 0 < W) (hb : ∀ p ∈ F, 120*W^8 < p^10) (hp : ∀ p ∈ F, p ≤ Y)
    (hx : ∀ t ∈ U, t ≤ W) (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2)
    (hu : ∀ t ∈ U, t ≤ 2^T ∧ (z t).natAbs ≤ 2^T)
    (hm : m ≤ 2^T) (hh : ∀ s, (c s).natAbs ≤ heightMax m T)
    (he : ∀ t ∈ U, vanishes c z t)
    (hg : ∀ (P : Polynomial ℚ), P.natDegree ≤ 2 →
      ∀ V ⊆ U, (∀ t ∈ V, graph P z t) → #V ≤ G) :
    #U ≤ m*G + residueCost m T Y := by
  obtain ⟨A,ha,hcard⟩ := exists_subset_card_eq (show jetBits m T + 1 ≤ #F from hs)
  rw [← card_filter_add_card_filter_not (onGraph c z)]
  apply Nat.add_le_add
  · refine le_trans ?_ (Nat.mul_le_mul_right G (graphs_card c))
    apply cover_bound (fun t P => graph P z t)
    · exact fun _ ht => (mem_filter.mp ht).2
    · exact fun P hP V hv => hg P (mem_filter.mp hP).2 V (hv.trans (filter_subset _ _))
  · let V := U.filter (fun t => ¬onGraph c z t)
    have hv : V ⊆ U := filter_subset _ _
    unfold residueCost
    rw [← hcard]
    exact off_graph hc (fun p h => hf p (ha h)) (by omega) hw
      (fun p h => hb p (ha h)) (fun p h => hp p (ha h)) (fun t h => hx t (hv h))
      (fun t h => hz t (hv h)) (fun t h => hu t (hv h)) hm hh (fun t h => he t (hv h))
      (fun t h => (mem_filter.mp h).2)

theorem cost_estimates {P : ℕ} (hp : 16 ≤ P) (hm : m ≤ P) (ht : T ≤ P) (hy : 0 < Y) :
    jetBits m T + 1 ≤ P^6 ∧ residueCost m T Y ≤ P^11 * Y := by
  have hpos : 1 ≤ P := by omega
  have hjet : jetBits m T + 1 ≤ P^6 := by
    have he : jetBits m T + 1 ≤ jetBits P P + 1 := by unfold jetBits;gcongr
    refine he.trans ?_
    unfold jetBits
    have h₁ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 1 ≤ 4)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 2 ≤ 4)
    have h₃ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 3 ≤ 4)
    have h₄ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 5 ≤ 6)
    linarith only [h₁,h₂,h₃,h₄,hpos,Nat.mul_le_mul_right (P^4) hp]
  refine ⟨hjet,?_⟩
  have he : residueCost m T Y ≤ P + P * P^6 * (Y * (P*(3*P+4))) := by
    unfold residueCost
    gcongr
  refine he.trans ?_
  have h₁ : P ≤ P^8*Y := (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ hy)
  have h₂ := Nat.mul_le_mul_right Y (Nat.pow_le_pow_right
    (by omega : 0 < P) (by decide : 8 ≤ 9))
  have h₃ := Nat.mul_le_mul_right Y (Nat.pow_le_pow_right
    (by omega : 0 < P) (by decide : 10 ≤ 11))
  linarith only [h₁,h₂,h₃,Nat.mul_le_mul_right (P^9*Y) hp]

end

end CurveCover
end Bounty

/-!
# Reduction to ordinary quadratics

Choose a prime band with top near width^0.9. Outside the quadratic
graphs the integer point bound has room to spare. The remaining
hypothesis GraphBound concerns exact equality with a rational
polynomial of degree at most two on a single interval.
-/

namespace Bounty

open Finset Filter ConvexPrimes Scales Paths Collisions IntegralDet RankTest PlaneLists
  CurveCover Polys
namespace GraphReduction

noncomputable section
open Classical

variable {q : ℕ → ℕ} {a i K H m p : ℕ} {X : Finset ℕ}

def idx (a : ℕ) := 9*2^a/1000
def rad (a : ℕ) := 2^(2^a+2^a/64)
def env (a K : ℕ) := (K+2)*a
def amp (a : ℕ) := 2^(2^(a-a/32))

/-- A quadratic is allowed arbitrary rational coefficients. -/
def ThinGraphs (a H K : ℕ) :=
  ∀ (q : ℕ → ℕ) (i : ℕ) (X : Finset ℕ), Valid q → Piece q i a H K X →
    ∀ P : Polynomial ℚ, P.natDegree ≤ 2 →
    (∀ t ∈ X, graph P (fun t => (Height q i t:ℤ)) t) → amp a * #X ≤ width a

def GraphBound : Prop :=
  ∀ H K : ℕ, 0 < H → 0 < K → ∀ᶠ a : ℕ in atTop, ThinGraphs a H K

theorem envelope (ha : 1200 ≤ a) (hk : K ≤ a) :
    10000*env a K ≤ 2^(a-a/16) := by
  have hh := j_dom (by omega : 60 ≤ a/4)
  unfold env
  rw [← mul_assoc]
  refine le_trans (Nat.mul_le_mul (by omega : 10000*(K+2) ≤ 2^(a/4))
    (by omega : a ≤ 2^(a/4))) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem env_le (ha : 1200 ≤ a) (hk : K ≤ a) :
    10000*env a K ≤ 2^a := (envelope ha hk).trans
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem env_ge (a K : ℕ) : K*a + 2*a = env a K := by unfold env;ring

theorem idx_bounds (ha : 1200 ≤ a) :
    0 < idx a ∧ 88*2^a ≤ 10000*idx a ∧ 10000*idx a ≤ 90*2^a := by
  have := j_dom (by omega : 60 ≤ a)
  unfold idx
  omega

theorem psize (ha : 1200 ≤ a) (hp : p ∈ S (idx a)) :
    120*(rad a)^8 < p^10 := by
  have h₁ := (idx_bounds ha).2.1
  have h₂ := j_dom (by omega : 60 ≤ a)
  have hl : 2^(100*idx a-6) ≤ p := by
    have hx : Y (idx a) = 64 * 2^(100*idx a-6) := by
      rw [show (64:ℕ) = 2^6 by norm_num,Y,← pow_add]
      congr 1
      omega
    have hh := ((S_iff _ _).mp hp).2.2
    omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hl 10)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 120 ≤ 2^7 by norm_num)) ?_
  rw [rad,← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem mass_enough (ha : 1200 ≤ a) (hk : K ≤ a) :
    (2^(env a K))^6 ≤ #(S (idx a)) := by
  obtain ⟨hi,hlo,hhi⟩ := idx_bounds ha
  have h₁ := env_le ha hk
  have h₂ := j_dom (by omega : 60 ≤ a)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 400*idx a)
  refine le_trans ?_ (mass_card hi)
  refine (Nat.mul_le_mul_right _ (show 400*idx a ≤ 2^(a+10) by rw [pow_add];omega)).trans ?_
  rw [Y,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_size (ha : 1200 ≤ a) (hk : K ≤ a) :
    2*lossFactor a*((2^(env a K))^11 * Y (idx a)) ≤ width a := by
  have hh := env_le ha hk
  have h₁ := (idx_bounds ha).2.2
  have h₂ := j_dom (by omega : 60 ≤ a)
  have h₃ : 128*2^(a-a/16) ≤ 2^a := by
    rw [show 128 = 2^7 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [lossFactor,Y,width,← pow_succ',← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem graph_size (ha : 1200 ≤ a) (hk : K ≤ a) :
    2*lossFactor a*2^(env a K) ≤ amp a := by
  have hh := envelope ha hk
  have hm : 2 * 2^(a-a/16) ≤ 2^(a-a/32) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^(a-a/16) := by positivity
  rw [lossFactor,amp,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem costs (ha : 1200 ≤ a) (hk : K ≤ a) (hm : m ≤ 2^(K*a)) :
    Jets.jetBits m (heightBits a) < #(S (idx a)) ∧
    2*lossFactor a*residueCost m (heightBits a) (Y (idx a)) ≤ width a ∧
    2*lossFactor a*m ≤ amp a ∧ m ≤ 2^(heightBits a) := by
  have he := env_ge a K
  have h₁ : 16 ≤ 2^(env a K) := le_trans (by omega : 16 ≤ env a K) Nat.lt_two_pow_self.le
  have h₂ : m ≤ 2^(env a K) := hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₃ : heightBits a ≤ 2^(env a K) := by
    refine (Nat.mul_le_mul_right _ (show 3 ≤ 2^2 by decide)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hj,ht⟩ := cost_estimates h₁ h₂ h₃ (Y := Y (idx a)) (by unfold Y;positivity)
  have hl := env_le ha hk
  exact ⟨hj.trans (mass_enough ha hk),
    (Nat.mul_le_mul_left _ ht).trans (cost_size ha hk),
    (Nat.mul_le_mul_left _ h₂).trans (graph_size ha hk),
    hm.trans (Nat.pow_le_pow_right (by decide) (by unfold heightBits;omega))⟩

theorem box (h : Valid q) (hw : Piece q i a H K X) (ha : 1200 ≤ a) (hh : H ≤ a)
    {t : ℕ} (ht : t ∈ X) : t ≤ rad a ∧ Height q i t ≤ (rad a)^2 := by
  have h₀ := j_dom (by omega : 60 ≤ a)
  have h₁ : H ≤ 2^(2^a/64) := le_trans (by omega : H ≤ 2^a/64) Nat.lt_two_pow_self.le
  have ht' := hw.inside t ht
  have hs : Slope q i t ≤ H*width a :=
    (Nat.sub_le_sub_right (h.gap_mono (Nat.add_le_add_left ht'.le i)) _).trans hw.drift
  have hr : rad a = width a*2^(2^a/64) := pow_add _ _ _
  have hwr : width a ≤ rad a := by rw [hr];exact Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨ht'.le.trans hwr, (height_le h i t).trans ?_⟩
  rw [sq]
  refine Nat.mul_le_mul (ht'.le.trans hwr) (hs.trans ?_)
  rw [hr,mul_comm H]
  exact Nat.mul_le_mul_left _ h₁

theorem restrict (ha : 1200 ≤ a) (hk : K ≤ a) (hh : H ≤ a)
    (hg : ThinGraphs a H K) : Restriction a H K := by
  intro q i X h hw m hm c hc hs he
  let z := fun t => (Height q i t : ℤ)
  obtain ⟨hj,hcost,hg',hm'⟩ := costs ha hk hm
  have hz : 0 < amp a := by unfold amp;positivity
  have h₀ : H ≤ width a := hh.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have hu : ∀ t ∈ X, t ≤ 2^(heightBits a) ∧ (z t).natAbs ≤ 2^(heightBits a) :=
    fun _ ht => bit_bounds h hw h₀ ht
  have hx : ∀ t ∈ X, t ≤ rad a := fun t ht => (box h hw ha hh ht).1
  have hy : ∀ t ∈ X, (z t).natAbs ≤ (rad a)^2 := fun t ht => (box h hw ha hh ht).2
  have hv : ∀ t ∈ X, vanishes c z t := fun t ht => he t ht
  have hcard := algebraic_cover (Y := Y (idx a)) (G := width a / amp a) hc
    (new_primes (idx a)) hj (by unfold rad;positivity : 0 < rad a) (fun _ hp => psize ha hp)
    (fun _ hp => ((S_iff _ _).mp hp).2.1) hx hy hu hm' hs hv (by
      intro P hp V hV he'
      rw [Nat.le_div_iff_mul_le hz,mul_comm]
      exact hg q i V h (hw.sub hV) P hp he')
  have hb := Nat.mul_le_mul_left (2*lossFactor a) hcard
  have hu' := (Nat.mul_le_mul_right (width a / amp a) hg').trans
    (Nat.mul_div_le (width a) (amp a))
  linarith only [hcost,hb,hu']

theorem curves_of_graphs (h : GraphBound) : CurveBound := by
  intro H K hh hk
  filter_upwards [h H K hh hk,eventually_ge_atTop (1200+H+K)] with a ha hle
  exact restrict (by omega) (by omega) (by omega) ha

theorem target_of_graphs (h : GraphBound) : Bounty.Statement :=
  target_of_curves (curves_of_graphs h)

end

end GraphReduction
end Bounty

/-!
# Counts in a full period and a truncated interval

Use the Chinese remainder theorem to identify one period with the
dependent product of the residue spaces. The possible remainder
has at most the length of the period.
-/

namespace Bounty

open Finset Bounty.Cycle
namespace SieveCRT

noncomputable section
open Classical

abbrev Lists := ∀ p : ℕ, Finset (ZMod p)

variable {p n m : ℕ} {F : Finset ℕ} {A : Lists}

def meets (A : Lists) (F : Finset ℕ) (t : ℕ) := ∀ p ∈ F, (t:ZMod p) ∈ A p

def count (A : Lists) (F : Finset ℕ) (n : ℕ) := #{t ∈ range n | meets A F t}

def rate (A : Lists) (p : ℕ) := (#(A p):ℝ) / (p:ℝ)

theorem complete (A : Lists) (hf : primes F) : count A F (modulus F) = ∏ p ∈ F, #(A p) := by
  let _ : ∀ p : F, NeZero p.val := fun p => ⟨(hf p.val p.property).ne_zero⟩
  let g := fun t : ℕ => fun p : F => (t : ZMod p.val)
  have hi {x y : ℕ} (hx : x < modulus F) (hy : y < modulus F) (he : g x = g y) : x = y := by
    have hm : x ≡ y [MOD modulus F] := by
      rw [crt _ hf]
      exact fun p hp => (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun he ⟨p,hp⟩)
    exact hm.eq_of_lt_of_lt hx hy
  let f := fun t : Fin (modulus F) => g t.val
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u v he => Fin.ext (hi u.isLt v.isLt he),?_⟩
    rw [Fintype.card_fin,Fintype.card_pi]
    simp only [ZMod.card]
    exact (prod_coe_sort F id).symm
  let T := Fintype.piFinset (fun p : F => A p.val)
  have ht : #T = ∏ p ∈ F, #(A p) := by
    rw [Fintype.card_piFinset]
    exact prod_coe_sort F fun p => #(A p)
  rw [← ht]
  apply card_bij (fun t _ => g t)
  · intro t h
    exact Fintype.mem_piFinset.mpr (fun p => (mem_filter.mp h).2 p.val p.property)
  · intro a ha b hb
    exact hi (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  · intro s hs
    obtain ⟨u,hu⟩ := hbij.2 s
    subst s
    exact ⟨u.val,mem_filter.mpr ⟨mem_range.mpr u.isLt,
      fun p hp => Fintype.mem_piFinset.mp hs ⟨p,hp⟩⟩,rfl⟩

theorem plus_period (A : Lists) (hf : primes F) (n : ℕ) :
    count A F (modulus F+n) = count A F (modulus F) + count A F n := by
  unfold count
  simp only [card_filter,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t _
  have ht : modulus F + t ≡ t [MOD modulus F] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (modulus F))).add_right t
  have he : meets A F (modulus F+t) ↔ meets A F t := by
    unfold meets
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((crt F hf).mp ht p hp)]
  simp only [he]

theorem rate_nonneg (A : Lists) (p : ℕ) : 0 ≤ rate A p := by unfold rate;positivity

theorem rate_le (A : Lists) (hp : p.Prime) : rate A p ≤ 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [rate,div_le_iff₀ (by exact_mod_cast hp.pos),one_mul]
  exact Nat.cast_le.mpr ((A p).card_le_univ.trans_eq (ZMod.card p))

theorem prod_rate_le (A : Lists) (hf : primes F) : ∏ p ∈ F, rate A p ≤ 1 :=
  prod_le_one₀ (fun p _ => rate_nonneg A p) (fun p hp => rate_le A (hf p hp))

theorem complete_real (A : Lists) (hf : primes F) :
    (count A F (modulus F) : ℝ) = (modulus F:ℝ) * ∏ p ∈ F, rate A p := by
  rw [complete A hf,modulus,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [rate,mul_div_cancel₀ _ (by exact_mod_cast (hf p hp).ne_zero)]

theorem error (A : Lists) (hf : primes F) (n : ℕ) :
    |(count A F n : ℝ) - n * ∏ p ∈ F, rate A p| ≤ modulus F := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hh : n < modulus F
    · have hx : (count A F n:ℝ) ≤ n := Nat.cast_le.mpr
        ((card_filter_le _ _).trans_eq (card_range _))
      have hn : (n:ℝ) ≤ modulus F := Nat.cast_le.mpr hh.le
      have hp : 0 ≤ ∏ p ∈ F, rate A p := prod_nonneg fun _ _ => rate_nonneg _ _
      rw [abs_le]
      constructor
      · linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (prod_rate_le A hf),
          Nat.cast_nonneg (α := ℝ) (count A F n)]
      · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp]
    · let t := n-modulus F
      have ht : t < n := by have := mod_pos hf;unfold t;omega
      have he : n = modulus F+t := (Nat.add_sub_of_le (le_of_not_gt hh)).symm
      rw [he,plus_period A hf,Nat.cast_add,Nat.cast_add,complete_real A hf,add_mul,
        add_sub_add_left_eq_sub]
      exact ih t ht

end

end SieveCRT
end Bounty

/-!
# A finite sieve with explicit remainder

Induct on the unused primes. At each level the error splits into
an untested term and one extra required congruence. The resulting
factorial tail gives an exponential saving in the sum of local rates.
-/

namespace Bounty

open Finset Bounty.Cycle SieveCRT
namespace Brun

noncomputable section
open Classical

variable {A : Lists} {F J : Finset ℕ} {p n Z h : ℕ}

def avoid (A : Lists) (F : Finset ℕ) (t : ℕ) := ∀ p ∈ F, (t:ZMod p) ∉ A p

def sift (A : Lists) (n : ℕ) (J F : Finset ℕ) :=
  #{t ∈ range n | meets A J t ∧ avoid A F t}

def mass (A : Lists) (F : Finset ℕ) := ∑ p ∈ F, rate A p

def main (A : Lists) (n : ℕ) (J : Finset ℕ) := (n:ℝ)*(∏ p ∈ J, rate A p)
def predicted (A : Lists) (n : ℕ) (J F : Finset ℕ) :=
  main A n J * ∏ p ∈ F, (1-rate A p)

def rem (Z h : ℕ) (J F : Finset ℕ) := (modulus J:ℝ)*(1+(Z:ℝ)*#F)^h

def tail (x : ℝ) (h : ℕ) := x^h / (h.factorial:ℝ)

theorem increment {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ℕ) :
    x^(h+1) + (h+1:ℝ)*y*x^h ≤ (x+y)^(h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) (h+1)) hy
    rw [pow_succ (x+y) (h+1),pow_succ x (h+1)]
    rw [pow_succ x h] at h₁ h₂ ⊢
    linarith

theorem tail_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ℕ) :
    tail x (h+1)+y*tail x h ≤ tail (y+x) (h+1) := by
  unfold tail
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one]
  have hf : (0:ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [add_comm y x]
  field_simp
  linarith only [increment hx hy h]

theorem sift_step (A : Lists) (n : ℕ) (J F : Finset ℕ) (p : ℕ) :
    sift A n J (insert p F) + sift A n (insert p J) F = sift A n J F := by
  let Q := fun t : ℕ => (t:ZMod p) ∈ A p
  let X := {t ∈ range n | meets A J t ∧ avoid A F t}
  have h₁ : sift A n J (insert p F) = #(X.filter (fun t => ¬Q t)) := by
    unfold sift X
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro t _
    simp only [meets,avoid,Q,forall_mem_insert]
    tauto
  have h₂ : sift A n (insert p J) F = #(X.filter Q) := by
    unfold sift X
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro t _
    simp only [meets,avoid,Q,forall_mem_insert]
    tauto
  rw [h₁,h₂,add_comm]
  exact card_filter_add_card_filter_not Q

theorem main_pos (A : Lists) (n : ℕ) (J : Finset ℕ) :
    0 ≤ main A n J := mul_nonneg (by positivity) (prod_nonneg fun _ _ => rate_nonneg _ _)

theorem mass_pos (A : Lists) (F : Finset ℕ) : 0 ≤ mass A F :=
  sum_nonneg fun _ _ => rate_nonneg _ _

theorem main_insert (A : Lists) (n : ℕ) (hp : p ∉ J) :
    main A n (insert p J) = main A n J * rate A p := by
  rw [main,prod_insert hp,main]
  ring

theorem predicted_step (A : Lists) (n : ℕ) (hp : p ∉ J) (hf : p ∉ F) :
    predicted A n J (insert p F) + predicted A n (insert p J) F = predicted A n J F := by
  unfold predicted
  rw [prod_insert hf,main_insert A n hp]
  ring

theorem rem_step (hp : p ∉ J) (hf : p ∉ F) (hZ : p ≤ Z) (h : ℕ) :
    rem Z (h+1) J F + rem Z h (insert p J) F ≤ rem Z (h+1) J (insert p F) := by
  let x := 1+(Z:ℝ)*#F
  have hx : 0 ≤ x := by unfold x;positivity
  have hh : x^(h+1)+(p:ℝ)*x^h ≤ (x+Z)^(h+1) := by
    refine le_trans ?_ (increment hx (Nat.cast_nonneg Z) h)
    have hp' : (p:ℝ) ≤ Z := Nat.cast_le.mpr hZ
    gcongr
    exact hp'.trans (le_mul_of_one_le_left (by positivity) (by simp))
  unfold rem
  rw [card_insert_of_notMem hf,Nat.cast_add,Nat.cast_one,
    show modulus (insert p J) = p*modulus J from prod_insert hp,Nat.cast_mul]
  rw [mul_add (Z:ℝ),mul_one,← add_assoc]
  unfold x at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (modulus J))]

theorem predicted_bds (A : Lists) (n : ℕ) (J : Finset ℕ) (hf : primes F) :
    0 ≤ predicted A n J F ∧ predicted A n J F ≤ main A n J := by
  have hn : ∀ p ∈ F, 0 ≤ 1-rate A p := fun p hp => sub_nonneg.mpr (rate_le _ (hf p hp))
  exact ⟨mul_nonneg (main_pos _ _ _) (prod_nonneg hn),
    mul_le_of_le_one_right (main_pos _ _ _)
      (prod_le_one₀ hn (fun _ _ => sub_le_self _ (rate_nonneg _ _)))⟩

theorem crude (A : Lists) (n Z : ℕ) (hj : primes J) (hf : primes F) :
    |(sift A n J F:ℝ)-predicted A n J F| ≤ rem Z 0 J F + main A n J * tail (mass A F) 0 := by
  have hs : sift A n J F ≤ count A J n := card_le_card
    (fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩)
  have he : (count A J n : ℝ)-main A n J ≤ modulus J := (abs_le.mp (error A hj n)).2
  have ht := Nat.cast_le (α := ℝ) |>.mpr hs
  obtain ⟨hp,hl⟩ := predicted_bds A n J hf
  simp only [rem,tail,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (sift A n J F),Nat.cast_nonneg (α := ℝ) (modulus J)]
  · linarith

theorem truncated (A : Lists) (n : ℕ) (hj : primes J) (hf : primes F)
    (hd : Disjoint J F) (hz : ∀ p ∈ F, p ≤ Z) (h : ℕ) :
    |(sift A n J F:ℝ)-predicted A n J F| ≤ rem Z h J F + main A n J * tail (mass A F) h := by
  induction F using Finset.induction_on generalizing J h with
  | empty =>
    have he : sift A n J ∅ = count A J n := by simp [sift,count,avoid]
    rw [he]
    simp only [predicted,prod_empty,mul_one,rem,card_empty,Nat.cast_zero,mul_zero,add_zero,
      one_pow,main]
    refine le_add_of_le_of_nonneg (error A hj n) ?_
    have hn := main_pos A n J
    have hp := mass_pos A ∅
    exact mul_nonneg hn (div_nonneg (pow_nonneg hp _) (by positivity))
  | @insert p F hp ih =>
    have hf' : primes F := fun r hr => hf r (mem_insert_of_mem hr)
    have h₁ := hf p (mem_insert_self _ _)
    have hz' := fun r (hr : r ∈ F) => hz r (mem_insert_of_mem hr)
    have ⟨h₂,h₃⟩ := disjoint_insert_right.mp hd
    have hj' : primes (insert p J) := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact h₁
      · exact hj r hr
    cases h with
    | zero => exact crude A n Z hj hf
    | succ h =>
      have ha := ih hj hf' h₃ hz' (h+1)
      have hb := ih hj' hf' (disjoint_insert_left.mpr ⟨hp,h₃⟩) hz' h
      have hc := rem_step h₂ hp (hz p (mem_insert_self _ _)) h
      have ht := tail_step (mass_pos A F) (rate_nonneg A p) h
      have ht' := mul_le_mul_of_nonneg_left ht (main_pos A n J)
      rw [main_insert A n h₂] at hb
      rw [show mass A (insert p F) = rate A p + mass A F from sum_insert hp]
      have he := Nat.cast_add (R := ℝ) (sift A n J (insert p F)) (sift A n (insert p J) F)
      rw [sift_step] at he
      have he' := predicted_step A n h₂ hp
      rw [abs_le] at ha hb ⊢
      constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc,ht',he,he']

theorem excess {x : ℝ} {R : ℕ} (hx : 0 ≤ x)
    (hl : (R:ℝ) ≤ x) (hu : 8*x ≤ h) :
    (2:ℝ)^R * (Real.exp (-x) + tail x h) ≤ 2 := by
  have hr : R ≤ h := by exact_mod_cast (show (R:ℝ) ≤ h by linarith)
  have he : (2:ℝ)^R ≤ Real.exp x := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans hl
  have he' : Real.exp (2*x) ≤ (2:ℝ)^(h-R) := by
    rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow,Nat.cast_sub hr]
    have hr' : (R:ℝ) ≤ h := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr hr')]
  have h₁ : (2:ℝ)^R * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact he
  have h₂ : (2:ℝ)^R * tail x h ≤ 1 := by
    have ht := (Real.pow_div_factorial_le_exp (2*x) (by positivity) h).trans he'
    rw [mul_pow,mul_div_assoc,← tail] at ht
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(h-R))
    rw [mul_one,← mul_assoc,← pow_add,Nat.sub_add_cancel hr]
    exact ht
  rw [mul_add]
  linarith

theorem no_hits (A : Lists) (n : ℕ) (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z)
    {R : ℕ} (hl : (R:ℝ) ≤ mass A F) (hu : 8*mass A F ≤ h)
    {X : Finset ℕ} (hx : ∀ t ∈ X, t < n) (ha : ∀ t ∈ X, avoid A F t) :
    2^R*#X ≤ 2*n + 2^R*(1+Z*#F)^h := by
  have hcard : #X ≤ sift A n ∅ F := by
    apply card_le_card
    intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (hx t ht),by simp [meets],ha t ht⟩
  have hu₀ : ∏ p ∈ F, (1-rate A p) ≤ Real.exp (-mass A F) := by
    rw [mass,← sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod₀ (fun p hp => sub_nonneg.mpr (rate_le A (hf p hp)))
      (fun p _ => by linarith [Real.add_one_le_exp (-rate A p)])
  have hb := (abs_le.mp (truncated A n (J := ∅) (by simp [primes]) hf
    (by simp) hz h)).2
  simp only [predicted,main,prod_empty,mul_one,rem,modulus,Nat.cast_one,one_mul] at hb
  have hh : (#X:ℝ) ≤ n*(Real.exp (-mass A F)+tail (mass A F) h) +
      (1+(Z:ℝ)*#F)^h := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hcard,hb,
      mul_le_mul_of_nonneg_left hu₀ (Nat.cast_nonneg (α := ℝ) n)]
  have he := excess (mass_pos A F) hl hu
  have hs : (2:ℝ)^R*#X ≤ 2*n + (2:ℝ)^R*(1+(Z:ℝ)*#F)^h := by
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^R),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hs

end

end Brun
end Bounty

/-!
# A simultaneous sieve for many functions

Trim the chosen primes just above the required weight. Count one root
for each eligible function at each prime. Disjointness suffices to
add these contributions, even if more roots exist.
-/

namespace Bounty

open Finset Bounty.Cycle SieveCRT Brun
namespace Sieve

noncomputable section
open Classical

variable {A : Lists} {F : Finset ℕ} {X : Finset ℕ} {Z n R h : ℕ}

theorem trim (A : Lists) (hf : primes F) (hl : (R:ℝ) ≤ mass A F) :
    ∃ G ⊆ F, (R:ℝ) ≤ mass A G ∧ mass A G ≤ R+1 := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,hl,by simp [mass];positivity⟩
  | @insert p F hp ih =>
    by_cases h : (R:ℝ) ≤ mass A F
    · obtain ⟨G,hG,h₁,h₂⟩ := ih (fun _ h' => hf _ (mem_insert_of_mem h')) h
      exact ⟨G,hG.trans (subset_insert _ _),h₁,h₂⟩
    · refine ⟨insert p F,Subset.rfl,hl,?_⟩
      rw [show mass A (insert p F) = rate A p + mass A F from sum_insert hp]
      linarith [rate_le A (hf p (mem_insert_self _ _))]

theorem transfer (A : Lists) (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z)
    (hn : 2^R*(1+Z*Z)^h ≤ n)
    (hl : (R:ℝ) ≤ mass A F) (hu : 8*(R+1) ≤ h)
    (hx : ∀ t ∈ X, t < n) (ha : ∀ t ∈ X, avoid A F t) :
    2^R*#X ≤ 3*n := by
  obtain ⟨G,hg,h₁,h₂⟩ := trim A hf hl
  have hf' : primes G := fun _ hp => hf _ (hg hp)
  have hz' : ∀ p ∈ G, p ≤ Z := fun _ hp => hz _ (hg hp)
  have hcard : #G ≤ Z := by
    have hh : G ⊆ Icc 1 Z := fun p hp => mem_Icc.mpr ⟨(hf' _ hp).pos,hz' p hp⟩
    exact (card_le_card hh).trans (by simp)
  have hu' : 8*mass A G ≤ h := by
    have hu'' : (8:ℝ)*(R+1) ≤ h := by exact_mod_cast hu
    linarith
  have hh := no_hits A n hf' hz' h₁ hu' hx (fun t ht p hp => ha t ht p (hg hp))
  have hs : 2^R*(1+Z*#G)^h ≤ n := by
    refine le_trans ?_ hn
    gcongr
  omega

def total (F : Finset ℕ) := ∑ p ∈ F, (p:ℝ)⁻¹

theorem weighted {T : Finset ℕ} {M : ℕ} (Q : ℕ → ℕ → Prop)
    (hs : ∀ p ∈ F, #{a ∈ T | Q a p} ≤ #(A p))
    (hw : ∀ a ∈ T, (M:ℝ) ≤ total {p ∈ F | Q a p}) :
    (↑(#T*M):ℝ) ≤ mass A F := by
  have ht := sum_le_sum hw
  simp only [total,sum_filter,sum_const,nsmul_eq_mul] at ht
  rw [sum_comm] at ht
  rw [Nat.cast_mul]
  refine ht.trans (sum_le_sum fun p hp => ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,rate,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs p hp)) (by positivity)

def classes (f : ℕ → ℕ → ℤ) (T : Finset ℕ) : Lists := fun p =>
  ((range p).filter (fun t => ∃ a ∈ T, (f a t:ZMod p) = 0)).image Nat.cast

theorem no_class {t p : ℕ} {f : ℕ → ℕ → ℤ} {T : Finset ℕ}
    (hf : ∀ a ∈ T, ∀ u v : ℕ, (u:ZMod p) = v →
      (f a u:ZMod p) = f a v)
    (ht : ∀ a ∈ T, (f a t:ZMod p) ≠ 0) : (t:ZMod p) ∉ classes f T p := by
  intro h
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  obtain ⟨a,ha,he'⟩ := (mem_filter.mp hu).2
  exact ht _ ha ((hf _ ha u t he).symm.trans he')

theorem many_classes {f : ℕ → ℕ → ℤ} {T U : Finset ℕ} {p : ℕ}
    (hu : U ⊆ T)
    (he : ∀ a ∈ U, ∃ t < p, (f a t:ZMod p) = 0)
    (hd : ∀ a ∈ U, ∀ b ∈ U, ∀ t : ℕ, (f a t:ZMod p) = 0 →
      (f b t:ZMod p) = 0 → a = b) : #U ≤ #(classes f T p) := by
  choose! t ht hroot using he
  apply card_le_card_of_injOn (fun a => (t a:ZMod p))
  · intro a ha
    exact mem_image.mpr ⟨t a,mem_filter.mpr ⟨mem_range.mpr (ht _ ha),a,hu ha,hroot _ ha⟩,rfl⟩
  · intro a ha b hb hab
    have heq := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hab).eq_of_lt_of_lt (ht _ ha) (ht _ hb)
    exact hd _ ha _ hb (t a) (hroot _ ha) (by rw [heq];exact hroot _ hb)

theorem sift_many {f : ℕ → ℕ → ℤ} {T : Finset ℕ} {M : ℕ} (Q : ℕ → ℕ → Prop)
    (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z)
    (hn : 2^(#T*M)*(1+Z*Z)^h ≤ n) (hu : 8*(#T*M+1) ≤ h)
    (hw : ∀ a ∈ T, (M:ℝ) ≤ total {p ∈ F | Q a p})
    (he : ∀ p ∈ F, ∀ a ∈ T, Q a p → ∃ t < p, (f a t:ZMod p) = 0)
    (hd : ∀ p ∈ F, ∀ a ∈ T, ∀ b ∈ T, ∀ t : ℕ, (f a t:ZMod p) = 0 →
      (f b t:ZMod p) = 0 → a = b)
    (hc : ∀ p ∈ F, ∀ a ∈ T, ∀ u v : ℕ, (u:ZMod p) = v → (f a u:ZMod p) = f a v)
    (hx : ∀ t ∈ X, t < n) (ha : ∀ t ∈ X, ∀ p ∈ F, ∀ a ∈ T, (f a t:ZMod p) ≠ 0) :
    2^(#T*M)*#X ≤ 3*n := by
  apply transfer (classes f T) hf hz hn (weighted Q _ hw) hu hx
    (fun t ht p hp => no_class (hc p hp) (ha t ht p hp))
  intro p hp
  apply many_classes (filter_subset _ _)
  · intro a h
    exact he p hp a (mem_filter.mp h).1 (mem_filter.mp h).2
  · intro a h₁ b h₂
    exact hd p hp a (mem_filter.mp h₁).1 b (mem_filter.mp h₂).1

end

end Sieve
end Bounty

/-!
# Sifting linked quadratic values

The resultants separate distinct linear coefficients unless the
discriminant is a square. In this exception primality forces one of
two linear factors into a short interval.
-/

namespace Bounty

open Finset Bounty.Cycle Sieve
namespace Quadratics

noncomputable section
open Classical

structure Family where
  A : ℤ
  B : ℕ → ℤ
  C : ℕ → ℤ

def value (f : Family) (i t : ℕ) :=
  f.A*(t:ℤ)^2 + f.B i*t + f.C i

def disc (f : Family) (i : ℕ) :=
  (f.B i)^2 - 4*f.A*f.C i

def resultant (f : Family) (i j : ℕ) :=
  f.A*(f.C i-f.C j)^2 - f.B i*(f.B i-f.B j)*(f.C i-f.C j) + f.C i*(f.B i-f.B j)^2

def split (f : Family) (i p : ℕ) := IsSquare (disc f i : ZMod p)

variable {f : Family} {i j t p u : ℕ} {T : Finset ℕ}

theorem congruent (h : (t:ZMod p) = u) :
    (value f i t:ZMod p) = value f i u := by
  simp only [value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,h]

theorem resultant_ne (hs : ¬ IsSquare (disc f i)) (hb : f.B i ≠ f.B j) :
    resultant f i j ≠ 0 := by
  intro h
  have he : disc f i * (f.B i - f.B j)^2 =
      (f.B i * (f.B i-f.B j) - 2*f.A*(f.C i-f.C j))^2 := by
    unfold disc
    unfold resultant at h
    linear_combination -4*f.A*h
  apply hs
  rw [← Rat.isSquare_intCast_iff,isSquare_iff_exists_sq]
  let b := f.B i - f.B j
  let c := f.B i * (f.B i-f.B j) - 2*f.A*(f.C i-f.C j)
  have hn : (b:ℚ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hb)
  refine ⟨(c:ℚ)/b,?_⟩
  rw [div_pow,eq_div_iff (pow_ne_zero 2 hn)]
  exact_mod_cast he

theorem common (h₁ : (value f i t : ZMod p) = 0) (h₂ : (value f j t : ZMod p) = 0) :
    (resultant f i j : ZMod p) = 0 := by
  simp only [value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h₁ h₂
  unfold resultant
  push_cast
  have he : (f.C i:ZMod p) - f.C j = -((f.B i:ZMod p)-f.B j) * t := by
    linear_combination h₁ - h₂
  rw [he]
  linear_combination ((f.B i:ZMod p)-f.B j)^2*h₁

theorem root (hp : p.Prime) (ha : ((2*f.A:ℤ):ZMod p) ≠ 0) (hs : split f i p) :
    ∃ t < p, (value f i t : ZMod p) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,h⟩ := hs
  let r : ZMod p := (s-f.B i)/((2*f.A:ℤ):ZMod p)
  refine ⟨r.val,r.val_lt,?_⟩
  have he : ((2*f.A:ℤ):ZMod p)*r + f.B i = s := by
    rw [show r = _ from rfl,mul_div_cancel₀ _ ha,sub_add_cancel]
  have hv : (((2*f.A:ℤ):ZMod p)*r + f.B i)^2 - (disc f i:ZMod p) = 0 := by
    rw [he,h,sq,sub_self]
  have h₁ : (2:ZMod p) * f.A ≠ 0 := by simpa using ha
  have h₂ : (2:ZMod p) ≠ 0 := left_ne_zero_of_mul h₁
  apply mul_left_cancel₀ (mul_ne_zero h₂ h₁)
  unfold value
  unfold disc at hv
  push_cast at hv ⊢
  rw [ZMod.natCast_zmod_val,mul_zero]
  linear_combination hv

def ban (f : Family) (D : ℕ) (T : Finset ℕ) :=
  2*f.A*(D:ℤ) * ∏ i ∈ T, ∏ j ∈ T, if i = j then 1 else resultant f i j

def Realizes (f : Family) (D Z : ℕ) (T X : Finset ℕ) :=
  ∀ t ∈ X, ∀ i ∈ T, ∃ q : ℕ, q.Prime ∧ Z < q ∧ value f i t = D*(q:ℤ)

variable {D Z : ℕ} {F X : Finset ℕ}

theorem ban_ne (ha : f.A ≠ 0) (hd : 0 < D)
    (hs : ∀ i ∈ T, ¬ IsSquare (disc f i)) (hb : Set.InjOn f.B ↑T) :
    ban f D T ≠ 0 := by
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) ha) (by exact_mod_cast hd.ne'))
  apply prod_ne_zero_iff.mpr
  intro i hi
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  split
  · exact one_ne_zero
  · next h => exact resultant_ne (hs i hi) (fun he => h (hb hi hj he))

theorem ban_info (hp : p.Prime) (hb : (ban f D T : ZMod p) ≠ 0) :
    ((2*f.A:ℤ):ZMod p) ≠ 0 ∧ (D:ZMod p) ≠ 0 ∧
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (resultant f i j : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [ban,Int.cast_mul,Int.cast_mul,Int.cast_natCast] at hb
  refine ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hb),
    right_ne_zero_of_mul (left_ne_zero_of_mul hb),?_⟩
  have hv := right_ne_zero_of_mul hb
  simp only [Int.cast_prod,prod_ne_zero_iff] at hv
  intro i hi j hj he
  simpa only [ite_eq_right he] using hv i hi j hj

theorem avoids (hr : Realizes f D Z T X) (hp : p.Prime) (hz : p ≤ Z)
    (hb : (ban f D T:ZMod p) ≠ 0) (ht : t ∈ X) (hi : i ∈ T) :
    (value f i t : ZMod p) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq,hh,hv⟩ := hr t ht i hi
  rw [hv,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  apply mul_ne_zero (ban_info hp hb).2.1
  intro he
  have hd : p ∣ q := Nat.modEq_zero_iff_dvd.mp
    ((ZMod.natCast_eq_natCast_iff q 0 p).mp (by simpa using he))
  exact (show p ≠ q by omega) ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

theorem sift_family {M n h : ℕ} (hr : Realizes f D Z T X)
    (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z) (hb : ∀ p ∈ F, (ban f D T:ZMod p) ≠ 0)
    (hw : ∀ i ∈ T, (M:ℝ) ≤ total {p ∈ F | split f i p})
    (hn : 2^(#T*M)*(1+Z*Z)^h ≤ n) (hu : 8*(#T*M+1) ≤ h)
    (hx : ∀ t ∈ X, t < n) :
    2^(#T*M)*#X ≤ 3*n := by
  refine sift_many (f := value f) (split f) hf hz hn hu hw ?_ ?_
    (fun _ _ _ _ _ _ he => congruent he) hx
    (fun _ ht p hp _ hi => avoids hr (hf p hp) (hz p hp) (hb p hp) ht hi)
  · exact fun p hp _ _ hs => root (hf p hp) (ban_info (hf p hp) (hb p hp)).1 hs
  · intro p hp i hi j hj t h₁ h₂
    by_contra he
    exact (ban_info (hf p hp) (hb p hp)).2.2 i hi j hj he (common h₁ h₂)

theorem small_factor {q : ℕ} {u v W : ℤ} (hq : q.Prime) (hw : W ≠ 0)
    (he : u*v = W*q) : u.natAbs ≤ W.natAbs ∨ v.natAbs ≤ W.natAbs := by
  have hp := Nat.prime_iff_prime_int.mp hq
  have hd : (q:ℤ) ∣ u*v := he.symm ▸ dvd_mul_left _ _
  have hsmall (x y : ℤ) (hxy : x*y = W*q) (hy : (q:ℤ) ∣ y) : x.natAbs ≤ W.natAbs := by
    apply Nat.le_of_dvd (Int.natAbs_pos.mpr hw)
    apply Int.natAbs_dvd_natAbs.mpr
    obtain ⟨a,rfl⟩ := hy
    refine ⟨a, mul_right_cancel₀ hp.ne_zero ?_⟩
    rw [← hxy]
    ring
  rcases hp.dvd_or_dvd hd with hu|hv
  · exact Or.inr (hsmall v u ((mul_comm _ _).trans he) hu)
  · exact Or.inl (hsmall u v he hv)

theorem linear_small {X : Finset ℕ} {A B : ℤ} {R : ℕ} (ha : A ≠ 0)
    (h : ∀ t ∈ X, (A*t+B).natAbs ≤ R) : #X ≤ 2*R+1 := by
  have he : #(Icc (-(R:ℤ)) R) = 2*R+1 := by rw [Int.card_Icc];omega
  rw [← he]
  apply card_le_card_of_injOn (fun t : ℕ => A*t+B)
  · intro t ht
    have hh := h t ht
    exact mem_Icc.mpr (by dsimp;omega)
  · intro a _ b _ he'
    exact Nat.cast_injective (mul_left_cancel₀ ha (add_right_cancel he'))

theorem reducible (hr : Realizes f D Z T X) (ha : f.A ≠ 0) (hd : 0 < D)
    (hi : i ∈ T) (hs : IsSquare (disc f i)) : #X ≤ 16*f.A.natAbs*D+2 := by
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp hs
  let W := 4*f.A*D
  let L := fun t : ℕ => 2*f.A*(t:ℤ)+f.B i
  have hw : W ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) ha) (by exact_mod_cast hd.ne')
  have hf (t : ℕ) (ht : t ∈ X) :
      (L t-s).natAbs ≤ W.natAbs ∨ (L t+s).natAbs ≤ W.natAbs := by
    obtain ⟨q,hq,_,he⟩ := hr t ht i hi
    apply small_factor hq hw
    unfold L W
    unfold disc at hs
    unfold value at he
    linear_combination hs + 4*f.A*he
  have ha' : 2*f.A ≠ 0 := mul_ne_zero (by decide) ha
  let P := fun t => (L t-s).natAbs ≤ W.natAbs
  have h₁ : #(X.filter P) ≤ 2*W.natAbs+1 := by
    apply linear_small (B := f.B i-s) ha'
    intro t ht
    rw [← add_sub_assoc]
    exact (mem_filter.mp ht).2
  have h₂ : #{t ∈ X | ¬P t} ≤ 2*W.natAbs+1 := by
    apply linear_small (B := f.B i+s) ha'
    intro t ht
    rw [← add_assoc]
    exact (hf t (mem_filter.mp ht).1).resolve_left (mem_filter.mp ht).2
  rw [← card_filter_add_card_filter_not P]
  have he : W.natAbs = 4*f.A.natAbs*D := by
    simp [W,Int.natAbs_mul]
  linarith only [h₁,h₂,he]

structure Box (f : Family) (D : ℕ) (T : Finset ℕ) (b : ℕ) : Prop where
  large : 1 ≤ b
  scale : D ≤ 2^b
  lead : f.A.natAbs ≤ 2^b
  mid : ∀ i ∈ T, (f.B i).natAbs ≤ 2^b
  small : ∀ i ∈ T, (f.C i).natAbs ≤ 2^b

variable {b : ℕ}

theorem disc_bound (h : Box f D T b) (hi : i ∈ T) : (disc f i).natAbs ≤ 2^(5*b) := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_mul]
  refine (Nat.add_le_add (Nat.pow_le_pow_left (h.mid _ hi) 2)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.lead) (h.small _ hi))).trans ?_
  change (2^b)^2+4*2^b*2^b ≤ _
  calc
    _ ≤ 2^3*(2^b)^2 := by nlinarith
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := h.large;omega)

theorem resultant_bound (h : Box f D T b) (hi : i ∈ T) (hj : j ∈ T) :
    (resultant f i j).natAbs ≤ 2^(7*b) := by
  have hB := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (h.mid _ hi) (h.mid _ hj))
  have hC := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (h.small _ hi) (h.small _ hj))
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right (Int.natAbs_sub_le _ _) _).trans ?_)
  simp only [Int.natAbs_mul,Int.natAbs_pow]
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul h.lead (Nat.pow_le_pow_left hC _))
    (Nat.mul_le_mul (Nat.mul_le_mul (h.mid _ hi) hB) hC))
    (Nat.mul_le_mul (h.small _ hi) (Nat.pow_le_pow_left hB _))).trans ?_
  calc
    _ ≤ 2^4*(2^b)^3 := by linarith [Nat.zero_le ((2^b)^3)]
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := h.large;omega)

theorem ban_bound (h : Box f D T b) :
    (ban f D T).natAbs ≤ 2^(3*b+7*b*#T*#T) := by
  have hh : (2*f.A*(D:ℤ)).natAbs ≤ 2^(3*b) := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
    have hp : (2:ℤ).natAbs ≤ 2^b :=
      Nat.le_self_pow (by have := h.large;omega) _
    refine (Nat.mul_le_mul (Nat.mul_le_mul hp h.lead) h.scale).trans ?_
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [ban,Int.natAbs_mul,pow_add]
  refine Nat.mul_le_mul hh ?_
  rw [← Int.natAbsHom_apply,map_prod,pow_mul]
  apply prod_le_pow_card
  intro i hi
  rw [map_prod,pow_mul]
  apply prod_le_pow_card
  intro j hj
  split
  · rw [map_one]
    exact Nat.one_le_pow _ _ (by decide)
  · exact resultant_bound h hi hj

end

end Quadratics
end Bounty

/-!
# Parameters for the finite sieve

SplitMass is a uniform lower bound on the harmonic mass of splitting
primes after removal of the divisors of any given nonzero integer.
Both the discriminant and the integer may be much larger than the
sifting limit.
-/

namespace Bounty

open Finset Filter PlaneLists GraphReduction Quadratics
namespace SieveSizes

noncomputable section
open Classical

def small (a : ℕ) := a/2048
def ceiling (a : ℕ) := 2^(2^(5*small a))
def length (a : ℕ) := 2^(a-a/64)
def order (a : ℕ) := 2^(a-a/128)
def hop (a : ℕ) := 8*amp a
def chunk (a H : ℕ) := 2^(length a*(H+20))
def bits (a K : ℕ) := 2^((K+10)*a)

def usable (a : ℕ) (B : ℤ) := {p ∈ Nat.primesLE (ceiling a) | (B:ZMod p) ≠ 0}
def splitters (a : ℕ) (B Δ : ℤ) := {p ∈ usable a B | IsSquare (Δ:ZMod p)}
def Abundant (a M K : ℕ) :=
  ∀ B Δ : ℤ, B ≠ 0 → Δ ≠ 0 → B.natAbs ≤ 2^(2^(K*a)) → Δ.natAbs ≤ 2^(2^(K*a)) →
    (M:ℝ) ≤ Sieve.total (splitters a B Δ)
def SplitMass := ∀ M K : ℕ, ∀ᶠ a in atTop, Abundant a M K

variable {a H K : ℕ}

theorem dominates (ha : 1000000 ≤ a) : 2000*a ≤ 2^(small a) := by
  unfold small
  have := Scales.j_dom (by omega : 60 ≤ a/2048)
  omega

theorem long (ha : 1000000 ≤ a) : 2000*a ≤ length a := by
  refine (dominates ha).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold small
  omega

theorem room (ha : 1000000 ≤ a) (hh : H ≤ a) :
    8*(length a*(H+20)+1) ≤ order a := by
  have hl : 0 < length a := by unfold length; positivity
  have h₁ : 8*(H+20)+8 ≤ 2^(small a) := by have := dominates ha;omega
  refine le_trans ?_ ((Nat.mul_le_mul_left (length a) h₁).trans ?_)
  · nlinarith
  · rw [length,← pow_add,order]
    exact Nat.pow_le_pow_right (by decide) (by unfold small;omega)

theorem spare (ha : 1000000 ≤ a) : 8*order a*2^(5*small a) ≤ 2^a := by
  rw [show (8:ℕ) = 2^3 by decide,order,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold small;omega)

theorem chunk_pos (a H : ℕ) : 0 < chunk a H := by unfold chunk; positivity

theorem volume (ha : 1000000 ≤ a) (hh : H ≤ a) :
    chunk a H * (1+ceiling a*ceiling a)^order a ≤ width a := by
  let b := 2^(5*small a)
  have h : 1+ceiling a*ceiling a ≤ 2^(3*b) := by
    have ht : 1 ≤ 2^(2*b) := Nat.one_le_pow _ _ (by decide)
    have hb : 0 < b := by unfold b;positivity
    change 1+2^b*2^b ≤ _
    rw [← pow_add,← two_mul]
    refine le_trans (by omega : 1+2^(2*b) ≤ 2^(2*b)*2^1) ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans ?_
  rw [chunk,← pow_mul,← pow_add,width]
  apply Nat.pow_le_pow_right (by decide)
  have hr := room ha hh
  have hs : 8*order a*b ≤ 2^a := spare ha
  have hb : 0 < b := by unfold b;positivity
  nlinarith

theorem lots (ha : 1000000 ≤ a) (hh : H ≤ a) : (chunk a H)^16 ≤ width a := by
  rw [chunk,← pow_mul,width]
  apply Nat.pow_le_pow_right (by decide)
  have hr := room ha hh
  have hs := spare ha
  have hb : 0 < 2^(5*small a) := by positivity
  nlinarith

theorem compression (ha : 1000000 ≤ a) : hop a + 1 ≤ 2^(length a) := by
  have hx : 2^(a-a/32)*2^1 ≤ length a := by
    rw [← pow_add,length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl := long ha
  have hp : 0 < amp a := by unfold amp;positivity
  refine le_trans (by unfold hop;omega : hop a+1 ≤ 2^4*amp a) ?_
  rw [amp,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem count (ha : 1000000 ≤ a) (hh : H ≤ a) :
    16*amp a*((hop a+1)*((H*(hop a)^2+1)*2^((H+1)*length a))) ≤ chunk a H := by
  have hc := compression ha
  have hl := long ha
  have hg : H+1 ≤ 2^(length a) :=
    le_trans (by omega : H+1 ≤ length a) Nat.lt_two_pow_self.le
  have hs : H*(hop a)^2+1 ≤ 2^(length a*3) := by
    have hp : 0 < hop a := by unfold hop amp;positivity
    calc
      _ ≤ (H+1)*(hop a)^2 := by nlinarith
      _ ≤ _ := by
        rw [pow_mul,pow_succ' _ 2]
        exact Nat.mul_le_mul hg (Nat.pow_le_pow_left (by omega) _)
  have hu : amp a ≤ 2^(length a) := by unfold hop at hc;omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2^4)) hu)
    (Nat.mul_le_mul hc (Nat.mul_le_mul_right _ hs))).trans ?_
  simp only [← pow_add,chunk]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem hop_le (ha : 1000000 ≤ a) : hop a ≤ chunk a H := by
  refine le_trans (Nat.le_of_succ_le (compression ha)) ?_
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem chunk_le (ha : 1000000 ≤ a) (hh : H ≤ a) : chunk a H ≤ width a :=
  (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans (lots ha hh)

theorem ceiling_lt (ha : 1000000 ≤ a) : ceiling a < width a :=
  Nat.pow_lt_pow_right (by decide)
    (Nat.pow_lt_pow_right (by decide) (by unfold small;omega))

theorem length_le (a : ℕ) : length a ≤ width a :=
  Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans Nat.lt_two_pow_self.le)

theorem h_le (ha : 1000000 ≤ a) (hh : H ≤ a) : H ≤ chunk a H := by
  have hl := long ha
  exact le_trans (by omega : H ≤ length a)
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < H+20)).trans Nat.lt_two_pow_self.le)

theorem run_le (ha : 1000000 ≤ a) (hk : K ≤ a) :
    2*Scales.Y (env a K) ≤ chunk a H := by
  have he := envelope (by omega : 1200 ≤ a) hk
  have hl : 2^(a-a/16) ≤ length a := Nat.pow_le_pow_right (by decide) (by omega)
  have hh := long ha
  rw [Scales.Y,← pow_succ',chunk]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 100 * env a K + 1 ≤ length a) (Nat.le_mul_of_pos_right _ (by omega))

theorem bit_fit (ha : 1000000 ≤ a) :
    3*bits a K + 7*bits a K*length a*length a ≤ 2^((K+13)*a) ∧
    5*bits a K ≤ 2^((K+13)*a) := by
  have hl : length a ≤ 2^a := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hlo : 1 ≤ length a := Nat.one_le_pow _ _ (by decide)
  have hx : 10*bits a K*length a*length a ≤ 2^((K+13)*a) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (by norm_num : 10 ≤ 2^4)) hl) hl).trans ?_
    rw [bits,← pow_add,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  have hb : bits a K ≤ bits a K * length a * length a :=
    (Nat.le_mul_of_pos_right _ hlo).trans (Nat.le_mul_of_pos_right _ hlo)
  constructor <;> linarith

theorem squared {A D x : ℕ} (ha : 1000000 ≤ a) (hh : H ≤ a)
    (hA : A ≤ (chunk a H)^3) (hD : D ≤ (chunk a H)^3) (hx : x ≤ 16*A*D+2) :
    chunk a H * x ≤ 3*width a := by
  let m := chunk a H
  have hp : 2 ≤ m := Nat.le_self_pow
    (by have := long ha;exact (Nat.mul_pos (by omega) (by omega)).ne') _
  have ht : 18 ≤ m^5 :=
    (by decide : 18 ≤ 2^5).trans (Nat.pow_le_pow_left hp _)
  have hl : x ≤ m^11 := by
    calc
      _ ≤ 16*m^3*m^3+2 := hx.trans
        (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hD) 2)
      _ ≤ 18*m^6 := by linarith [Nat.one_le_pow 6 m (by omega)]
      _ ≤ m^5*m^6 := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  refine (Nat.mul_le_mul_left _ hl).trans ?_
  change m * m^11 ≤ _
  rw [← pow_succ']
  exact ((Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 11+1 ≤ 16)).trans
    (lots ha hh)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem apply_sieve {f : Family} {D : ℕ} {X : Finset ℕ}
    (ha : 1000000 ≤ a) (hh : H ≤ a) (hs : Abundant a (H+20) (K+13))
    (hr : Realizes f D (ceiling a) (range (length a)) X)
    (hi : Set.InjOn f.B ↑(range (length a))) (hd : 0 < D) (hn : f.A ≠ 0)
    (hD : D ≤ (chunk a H)^3) (hA : f.A.natAbs ≤ (chunk a H)^3)
    (hb : Box f D (range (length a)) (bits a K)) (hx : ∀ t ∈ X, t < width a) :
    chunk a H * #X ≤ 3*width a := by
  let T := range (length a)
  by_cases he : ∀ i ∈ T, ¬ IsSquare (disc f i)
  · let B := ban f D T
    have hne : B ≠ 0 := ban_ne hn hd he hi
    have hbit := bit_fit (K := K) ha
    have hm : B.natAbs ≤ 2^(2^((K+13)*a)) := by
      exact (ban_bound hb).trans (Nat.pow_le_pow_right (by decide)
        (by rw [card_range]; exact hbit.1))
    have hw (i : ℕ) (h : i ∈ T) :
        ((H+20:ℕ):ℝ) ≤ Sieve.total {p ∈ usable a B | Quadratics.split f i p} :=
      hs B (disc f i) hne (fun ez => he i h (by rw [ez];exact IsSquare.zero)) hm
        ((disc_bound hb h).trans (Nat.pow_le_pow_right (by decide) hbit.2))
    have hl : 2^(#T*(H+20))*(1+ceiling a*ceiling a)^order a ≤ width a := by
      rw [show #T = length a from card_range _]
      exact volume ha hh
    have hu : 8*(#T*(H+20)+1) ≤ order a := by
      rw [show #T = length a from card_range _]
      exact room ha hh
    have hp (p : ℕ) (h : p ∈ usable a B) := Nat.mem_primesLE.mp (mem_filter.mp h).1
    have h := sift_family hr (F := usable a B) (fun _ h => (hp _ h).2)
      (fun _ h => (hp _ h).1) (fun _ h => (mem_filter.mp h).2) hw hl hu hx
    simpa only [card_range,chunk] using h
  · push Not at he
    obtain ⟨i,hi',hs'⟩ := he
    exact squared ha hh hA hD (reducible hr hn hd hi' hs')

end

end SieveSizes
end Bounty

/-!
# Recording short patterns of differences

A monotone list of nonnegative slopes can be encoded by a subset:
add each position to the corresponding slope. Two applications of a
spacing argument reduce concentration on a quadratic to hits with the
same local data and two close anchors.
-/

namespace Bounty

open Finset Filter PlaneLists GraphReduction ConvexPrimes Paths SieveSizes
namespace Records

noncomputable section
open Classical

variable {q : ℕ → ℕ} {W s a H K t i u r : ℕ} {X : Finset ℕ}

def near (X : Finset ℕ) (s t : ℕ) := ∃ d : ℕ, 0 < d ∧ d ≤ s ∧ t+d ∈ X

theorem spacing (hw : ∀ t ∈ X, t < W) (hs : ∀ t ∈ X, ¬ near X s t) :
    s * #X ≤ W+s := by
  have he : s * #X = #(range s ×ˢ X) := by rw [card_product,card_range]
  rw [he,← card_range (W+s)]
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.1+x.2)
  · rintro ⟨c,t⟩ h
    have hc := mem_range.mp (mem_product.mp h).1
    have ht := hw t (mem_product.mp h).2
    apply mem_range.mpr
    dsimp at *
    omega
  · rintro ⟨c,t⟩ h ⟨b,u⟩ g e
    obtain ⟨hc,ht⟩ := mem_product.mp h
    obtain ⟨hb,hu⟩ := mem_product.mp g
    rw [mem_range] at hb hc
    dsimp at *
    rcases lt_trichotomy t u with h'|h'|h'
    · exact (hs t ht ⟨u-t,by omega,by omega,by rwa [Nat.add_sub_of_le h'.le]⟩).elim
    · congr 1
      omega
    · exact (hs u hu ⟨t-u,by omega,by omega,by rwa [Nat.add_sub_of_le h'.le]⟩).elim

def code (q : ℕ → ℕ) (i j : ℕ) := j + Slope q i j

def word (q : ℕ → ℕ) (i a : ℕ) := (range (SieveSizes.length a)).image (code q i)

theorem code_strict (h : Valid q) (i : ℕ) : StrictMono (code q i) := by
  intro x y he
  have hx := h.gap_mono (Nat.add_le_add_left he.le i)
  unfold code Slope
  omega

theorem word_mem (w : Piece q i a H K X) (ht : t ∈ X) :
    word q (i+t) a ∈ (range ((H+1)*SieveSizes.length a)).powerset := by
  apply mem_powerset.mpr
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have hh := mem_range.mp hj
  have hl := w.slow t ht j (hh.le.trans (SieveSizes.length_le _))
  have hu := Nat.mul_le_mul_left H hh.le
  rw [mem_range,code]
  nlinarith

theorem decode {j : ℕ} (h : Valid q) (he : word q t a = word q u a)
    (hj : j < SieveSizes.length a) : Slope q t j = Slope q u j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hf : code q t j ∈ word q u a := by
      rw [← he]
      exact mem_image_of_mem _ (mem_range.mpr hj)
    have hg : code q u j ∈ word q t a := by
      rw [he]
      exact mem_image_of_mem _ (mem_range.mpr hj)
    obtain ⟨x,hx,ex⟩ := mem_image.mp hf
    obtain ⟨y,hy,ey⟩ := mem_image.mp hg
    have h₁ : j ≤ x := by
      by_contra! hl
      have hs := ih x hl (mem_range.mp hx)
      have hlt := code_strict h t hl
      unfold code at ex hlt
      omega
    have h₂ : j ≤ y := by
      by_contra! hl
      have hs := ih y hl (mem_range.mp hy)
      have hlt := code_strict h u hl
      unfold code at ey hlt
      omega
    have eq := le_antisymm (((code_strict h t).monotone h₂).trans ey.le)
      (((code_strict h u).monotone h₁).trans ex.le)
    exact Nat.add_left_cancel eq

theorem decode_height {j : ℕ} (h : Valid q) (he : word q t a = word q u a)
    (hj : j ≤ SieveSizes.length a) : Height q t j = Height q u j := by
  induction j with
  | zero => simp [Height]
  | succ j ih =>
    rw [height_add h,height_add h,ih (by omega),decode h he (by omega)]
    have hz (v : ℕ) : Height q v 1 = 0 := by simp [Height,h.step v]
    rw [hz,hz]

def quad (A B C : ℚ) (t : ℕ) : ℚ := A*t^2+B*t+C

theorem get_quad (h : Valid q) (P : Polynomial ℚ) (hd : P.natDegree ≤ 2)
    (hg : ∀ t ∈ X, Polys.graph P (fun t => (Height q i t:ℤ)) t) :
    ∃ A B C : ℚ, ∀ t ∈ X, (q (i+t):ℚ) = quad A B C t := by
  refine ⟨P.coeff 2, P.coeff 1 + gap q i, P.coeff 0 + q i, ?_⟩
  intro t ht
  have he := hg t ht
  unfold Polys.graph at he
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 3 from Nat.lt_succ_of_le hd)] at he
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,Int.cast_natCast] at he
  rw [height_formula h,quad]
  push_cast
  linear_combination -he

abbrev Entry := ℕ × ℕ × Finset ℕ

def records (a H : ℕ) : Finset Entry :=
  range (hop a+1) ×ˢ range (H*(hop a)^2+1) ×ˢ (range ((H+1)*SieveSizes.length a)).powerset

def tracks (q : ℕ → ℕ) (i a : ℕ) (X : Finset ℕ) (t : ℕ) (v : Entry) :=
  0 < v.1 ∧ t+v.1 ∈ X ∧ Height q (i+t) v.1 = v.2.1 ∧ word q (i+t) a = v.2.2

theorem data (h : Valid q) (w : Piece q i a H K X) (ht : t ∈ X)
    (hn : near X (hop a) t) : ∃ v ∈ records a H, tracks q i a X t v := by
  obtain ⟨d,hd,hb,he⟩ := hn
  refine ⟨(d, Height q (i+t) d, word q (i+t) a),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),word_mem w ht⟩⟩,
    hd,he,rfl,rfl⟩
  have h₁ := w.inside (t+d) he
  exact (height_le h _ _).trans ((Nat.mul_le_mul hb ((w.slow _ ht d (by omega)).trans
    (Nat.mul_le_mul_left H hb))).trans (by ring_nf;exact le_rfl))

/-- A common step and height, matching future heights, and two close anchors. -/
structure Links (q : ℕ → ℕ) (i a H : ℕ) (X : Finset ℕ)
    (s r u d : ℕ) (A B C : ℚ) : Prop where
  pos : 0 < s
  step : s ≤ hop a
  rise : r ≤ H*(hop a)^2
  start : u ∈ X
  next : u+d ∈ X
  diff : 0 < d
  short : d ≤ chunk a H
  point : ∀ t ∈ X, (q (i+t):ℚ) = quad A B C t
  forward : ∀ t ∈ X, (q (i+(t+s)):ℚ) = quad A B C (t+s)
  height : ∀ t ∈ X, Height q (i+t) s = r
  match_height : ∀ t ∈ X, ∀ j < SieveSizes.length a, Height q (i+t) j = Height q (i+u) j

def LinkedBound (a H K : ℕ) := ∀ (q : ℕ → ℕ) (i : ℕ) (X : Finset ℕ),
  Valid q → Piece q i a H K X → ∀ (s r u d : ℕ) (A B C : ℚ),
    Links q i a H X s r u d A B C → chunk a H * #X ≤ 3*width a

theorem per_record (ha : 1000000 ≤ a) (hh : H ≤ a) (hl : LinkedBound a H K)
    (h : Valid q) (w : Piece q i a H K X) {A B C : ℚ}
    (hg : ∀ t ∈ X, (q (i+t):ℚ) = quad A B C t)
    {v : Entry} (hv : v ∈ records a H) {U : Finset ℕ} (hu : U ⊆ X)
    (ht : ∀ t ∈ U, tracks q i a X t v) :
    chunk a H * #U ≤ 3*width a := by
  have wu := w.sub hu
  by_cases he : ∃ u ∈ U, near U (chunk a H) u
  · obtain ⟨u,hum,d,hd,hd',hn⟩ := he
    obtain ⟨hs,hr,_⟩ := show v.1 < hop a+1 ∧ v.2.1 < H*(hop a)^2+1 ∧
        v.2.2 ∈ (range ((H+1)*SieveSizes.length a)).powerset from by
      simpa only [records,mem_product,mem_range] using hv
    apply hl q i U h wu v.1 v.2.1 u d A B C
    refine ⟨(ht _ hum).1,Nat.le_of_lt_succ hs,Nat.le_of_lt_succ hr,hum,hn,hd,hd',
      fun t h' => hg t (hu h'),fun t h' => hg _ (ht _ h').2.1,
      fun t h' => (ht t h').2.2.1,?_⟩
    intro t h' j hj
    exact decode_height h ((ht _ h').2.2.2.trans (ht _ hum).2.2.2.symm) hj.le
  · push Not at he
    have hh' := chunk_le ha hh
    exact (spacing wu.inside he).trans (by omega)

theorem thin (ha : 1000000 ≤ a) (hh : H ≤ a) (hl : LinkedBound a H K) :
    ThinGraphs a H K := by
  intro q i X h w P hd hg
  obtain ⟨A,B,C,hg'⟩ := get_quad h P hd hg
  let good := near X (hop a)
  let U := X.filter good
  let V := X.filter (fun t => ¬ good t)
  have he : #U + #V = #X := card_filter_add_card_filter_not good
  have hv : 8*amp a*#V ≤ 2*width a := by
    have hs : ∀ t ∈ V, ¬ near V (hop a) t := by
      intro t ht hn
      obtain ⟨d,hd,hb,hv⟩ := hn
      exact (mem_filter.mp ht).2 ⟨d,hd,hb,(mem_filter.mp hv).1⟩
    have hn : hop a ≤ width a := (hop_le (H := H) ha).trans (chunk_le ha hh)
    exact (spacing (w.sub (filter_subset _ _)).inside hs).trans (by omega)
  let M := 3*width a/chunk a H
  have hp := chunk_pos a H
  have hm : M*chunk a H ≤ 3*width a := Nat.div_mul_le_self _ _
  have hu : #U ≤ #(records a H)*M := by
    apply CurveCover.cover_bound (tracks q i a X)
    · intro t ht
      exact data h w (mem_filter.mp ht).1 (mem_filter.mp ht).2
    · intro v hv' Y hy ht
      rw [Nat.le_div_iff_mul_le hp, mul_comm]
      exact per_record ha hh hl h w hg' hv' (hy.trans (filter_subset _ _)) ht
  have hc : 16*amp a*#(records a H) ≤ chunk a H := by
    simpa only [records,card_product,card_range,card_powerset] using count ha hh
  have hu' : 16*amp a*#U ≤ 3*width a := by
    calc
      _ ≤ 16*amp a*(#(records a H)*M) := Nat.mul_le_mul_left _ hu
      _ ≤ chunk a H*M := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hc
      _ ≤ _ := (mul_comm _ _).le.trans hm
  rw [← he,mul_add]
  linarith

end

end Records
end Bounty

/-!
# Reduction to harmonic mass of splitting primes

Two secants determine the leading coefficient after multiplication by
twice the product of their lengths. Every shifted prime in a common
word consequently contributes a different linear coefficient. Zero
slope increase is handled directly by divisibility along progressions.
-/

namespace Bounty

open Finset Filter PlaneLists GraphReduction ConvexPrimes Paths SieveSizes Records
namespace Linked

noncomputable section
open Classical

variable {q : ℕ → ℕ} {a H K i u t s r d j : ℕ} {X : Finset ℕ} {A B C : ℚ}

theorem secant (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X) :
    (s:ℚ)*gap q (i+t) + r = 2*A*s*t + A*s^2+B*s := by
  have he := L.forward t ht
  rw [← add_assoc,height_formula h,L.height _ ht] at he
  push_cast at he
  rw [L.point _ ht] at he
  unfold quad at he
  push_cast at he
  linear_combination he

theorem affine (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X) :
    (gap q (i+t):ℚ) = gap q (i+u) + 2*A*((t:ℚ)-u) := by
  apply mul_left_cancel₀ (show (s:ℚ) ≠ 0 by exact_mod_cast L.pos.ne')
  linear_combination secant h L ht - secant h L L.start

theorem slope (h : Valid q) (L : Links q i a H X s r u d A B C) :
    (Slope q (i+u) d:ℚ) = 2*A*d := by
  have he := affine h L L.next
  rw [← add_assoc,slope_formula h] at he
  push_cast at he
  linear_combination he

theorem base (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X) :
    (s:ℚ) * ((q (i+t):ℚ)-q (i+u)) =
      s*A*((t:ℚ)-u)^2+(s*(gap q (i+u):ℚ)+r-A*s^2)*((t:ℚ)-u) := by
  rw [L.point _ ht,L.point _ L.start]
  unfold quad
  linear_combination -((t:ℚ)-u)*secant h L L.start

theorem shifted (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X)
    (hj : j < SieveSizes.length a) :
    (s:ℚ)*((q (i+t+j):ℚ)-q (i+u+j)) =
      s*A*((t:ℚ)-u)^2 + (s*(gap q (i+u):ℚ)+r-A*s^2+2*s*A*j)*((t:ℚ)-u) := by
  rw [height_formula h (i+t) j, height_formula h (i+u) j, L.match_height t ht j hj]
  push_cast
  linear_combination base h L ht + (s:ℚ)*j*affine h L ht

def scale (s d : ℕ) := 2*s*d

def cross (s d r g k j : ℕ) : ℤ :=
  2*(s:ℤ)*d*g + 2*d*r - (s:ℤ)^2*k + 2*s*k*j

def family (q : ℕ → ℕ) (i u s d r k : ℕ) : Quadratics.Family where
  A := (s:ℤ)*k
  B j := cross s d r (gap q (i+u)) k j - 2*(s:ℤ)*k*u
  C j := (scale s d:ℤ)*q (i+u+j) + s*k*(u:ℤ)^2 - cross s d r (gap q (i+u)) k j*u

theorem identity (h : Valid q) (L : Links q i a H X s r u d A B C) (ht : t ∈ X)
    (hj : j < SieveSizes.length a) :
    Quadratics.value (family q i u s d r (Slope q (i+u) d)) j t =
      (scale s d:ℤ)*q (i+t+j) := by
  apply (Int.cast_injective (α := ℚ))
  simp only [Quadratics.value,family,scale,cross]
  push_cast
  rw [slope h L]
  linear_combination -2*(d:ℚ)*shifted h L ht hj

theorem distinct {k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    Function.Injective (family q i u s d r k).B := by
  intro x y he
  have hn : 2*(s:ℤ)*k ≠ 0 := by positivity
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ hn
  simp only [family,cross] at he
  linear_combination he

theorem realized (h : Valid q) (L : Links q i a H X s r u d A B C)
    (w : Piece q i a H K X) (ha : 1000000 ≤ a) :
    Quadratics.Realizes (family q i u s d r (Slope q (i+u) d)) (scale s d)
      (ceiling a) (range (SieveSizes.length a)) X := by
  intro t ht j hj
  refine ⟨q (i+t+j), (h.2 _).1, ?_, identity h L ht (mem_range.mp hj)⟩
  exact (ceiling_lt ha).trans_le (w.large.trans
    ((by omega : i ≤ i+t+j).trans (h.1.id_le _)))

theorem sizes (L : Links q i a H X s r u d A B C)
    (w : Piece q i a H K X) (ha : 1000000 ≤ a) (hh : H ≤ a) :
    0 < scale s d ∧ scale s d ≤ (chunk a H)^3 ∧
    Slope q (i+u) d ≤ (chunk a H)^2 ∧
    s*Slope q (i+u) d ≤ (chunk a H)^3 ∧ r ≤ (chunk a H)^3 := by
  have hs := L.step.trans (hop_le (H := H) ha)
  have hd := L.short
  have hh' := h_le ha hh
  have hu := w.inside _ L.next
  have hk := (w.slow _ L.start d (by omega)).trans (Nat.mul_le_mul hh' hd)
  rw [← sq] at hk
  have h₂ : 2 ≤ chunk a H := by
    have ht : 0 < amp a := by unfold amp;positivity
    exact (show 2 ≤ hop a by unfold hop;omega).trans (hop_le ha)
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) L.pos) L.diff, ?_, hk, ?_, ?_⟩
  · rw [pow_succ,sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul h₂ hs) hd
  · rw [pow_succ']
    exact Nat.mul_le_mul hs hk
  · rw [pow_succ']
    exact L.rise.trans (Nat.mul_le_mul hh' (Nat.pow_le_pow_left (hop_le ha) _))

theorem cross_size {Q k g : ℕ} (hq : 0 < Q)
    (hs : s ≤ Q) (hd : d ≤ Q) (hr : r ≤ Q)
    (hg : g ≤ Q) (hk : k ≤ Q) (hj : j ≤ Q) :
    (cross s d r g k j).natAbs ≤ 8*Q^3 := by
  unfold cross
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add_right
    (Int.natAbs_sub_le _ _) _).trans ((Nat.add_le_add_right
      (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _).trans ?_))
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 from rfl]
  calc
    _ ≤ 2*Q*Q*Q+2*Q*Q+Q^2*Q+2*Q*Q*Q := by gcongr
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (Q^2) hq]

theorem big {Q : ℕ} (hQ : Q = 2^(2^(env a K))) (ha : 1000000 ≤ a) :
    16*Q^4 ≤ 2^(bits a K) := by
  rw [hQ,show (16:ℕ)=2^4 by decide,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hv : 1 ≤ 2^(env a K) := Nat.one_le_pow _ _ (by decide)
  refine le_trans (by omega : 4+2^(env a K)*4 ≤ 2^(env a K)*2^3) ?_
  rw [← pow_add,bits,env]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem box (h : Valid q) (L : Links q i a H X s r u d A B C)
    (w : Piece q i a H K X) (ha : 1000000 ≤ a) (hh : H ≤ a) :
    Quadratics.Box (family q i u s d r (Slope q (i+u) d)) (scale s d)
      (range (SieveSizes.length a)) (bits a K) := by
  let Q := 2^(2^(env a K))
  have hq : 0 < Q := by unfold Q;positivity
  have h₀ : width a ≤ Q := by
    unfold width Q env
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hu := w.inside _ L.start
  have hu' := hu.le.trans h₀
  have h₁ : q (i+2*width a) ≤ Q :=
    w.upper.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (by rw [← env_ge];omega)))
  have hg : gap q (i+u) ≤ Q :=
    (Nat.sub_le _ _).trans ((h.1.monotone (by omega : i+u+1 ≤ i+2*width a)).trans h₁)
  have hqj (j : ℕ) (hj : j < SieveSizes.length a) : q (i+u+j) ≤ Q :=
    (h.1.monotone (by have := SieveSizes.length_le a;omega : i+u+j ≤ i+2*width a)).trans h₁
  obtain ⟨_,hD,hk,hm,hr⟩ := sizes L w ha hh
  have hp := chunk_pos a H
  have h₃ : (chunk a H)^3 ≤ Q :=
    (Nat.pow_le_pow_right hp (by decide : 3 ≤ 16)).trans ((lots ha hh).trans h₀)
  have hl := (chunk_le ha hh).trans h₀
  have hs := L.step.trans ((hop_le ha).trans hl)
  have hd := L.short.trans hl
  have hk' := hk.trans ((Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)).trans h₃)
  have hc (j : ℕ) (hj : j ∈ range (SieveSizes.length a)) :=
    cross_size hq hs hd (hr.trans h₃) hg hk'
      ((mem_range.mp hj).le.trans ((SieveSizes.length_le a).trans h₀))
  have hq₄ : 16*Q^4 ≤ 2^(bits a K) := big rfl ha
  have hmax := h₃.trans ((Nat.le_self_pow (by decide : 4 ≠ 0) Q).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hq₄))
  refine ⟨Nat.one_le_pow _ _ (by decide),hD.trans hmax,?_,?_,?_⟩
  · simpa only [family, Int.natAbs_mul,Int.natAbs_natCast] using hm.trans hmax
  · intro j hj
    apply le_trans _ hq₄
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul,Int.natAbs_natCast,show (2:ℤ).natAbs = 2 from rfl]
    refine (Nat.add_le_add (hc j hj)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs) hk') hu')).trans ?_
    linarith only [Nat.zero_le (Q^4),Nat.pow_le_pow_right hq (by decide : 3 ≤ 4)]
  · intro j hj
    apply le_trans _ hq₄
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add_right (Int.natAbs_add_le _ _) _).trans ?_)
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
    refine (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul (hD.trans h₃) (hqj j (mem_range.mp hj)))
      (Nat.mul_le_mul (Nat.mul_le_mul hs hk') (Nat.pow_le_pow_left hu' 2)))
      (Nat.mul_le_mul (hc j hj) hu')).trans ?_
    linarith only [Nat.zero_le (Q^4),Nat.pow_le_pow_right hq (by decide : 2 ≤ 4)]

open Bounty.Cycle Scales

theorem constant_run (h : Valid q) (w : Piece q i a H K X)
    (ha : 1000000 ≤ a) (hk : K ≤ a) (hu : u ∈ X)
    (he : ∀ t ∈ X, gap q (i+t) = gap q (i+u)) : #X ≤ chunk a H := by
  let j := env a K
  have hj : 0 < j := Nat.mul_pos (by omega) (by omega)
  let v := gap q (i+u)
  have hv : 0 < v := h.gap_pos _
  have hv' : v ≤ 2^(2^(K*a)) :=
    (Nat.sub_le _ _).trans ((h.1.monotone
      (by have := w.inside _ hu;omega : i+u+1 ≤ i+2*width a)).trans w.upper)
  have hc : #X ≤ reps q (i+width a) v := by
    apply card_le_card_of_injOn (fun t : ℕ => i+t)
    · exact fun t ht => mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_left (w.inside _ ht) _),
        he t ht⟩
    · exact fun _ _ _ _ h => Nat.add_left_cancel h
  by_contra! hh
  have hd : modulus (S j) ∣ v := by
    rw [← Nat.modEq_zero_iff_dvd,crt _ (new_primes j)]
    intro p hp
    rw [Nat.modEq_zero_iff_dvd]
    apply h.dvd_of_run (n := i+width a) (new_primes j _ hp)
    exact (Nat.mul_le_mul_left 2 ((S_iff _ _).mp hp).2.1).trans
      ((run_le ha hk).trans (hh.le.trans hc))
  have hm := (mass j hj).trans (Real.log_le_log (by exact_mod_cast mod_pos (new_primes j))
    (Nat.cast_le.mpr ((Nat.le_of_dvd hv hd).trans hv')))
  have hy : 4*2^(K*a) ≤ Y j := by
    rw [show (4:ℕ) = 2^2 from rfl,← pow_add,Y]
    apply Nat.pow_le_pow_right (by decide)
    rw [show j = K*a+2*a from (env_ge a K).symm]
    omega
  have hx : 4*(2:ℝ)^(K*a) ≤ Y j := by exact_mod_cast hy
  push_cast at hm
  rw [Real.log_pow] at hm
  push_cast at hm
  linarith [mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by positivity : (0:ℝ) < 2^(K*a))]

theorem linked (ha : 1000000 ≤ a) (hk : K ≤ a) (hh : H ≤ a)
    (hm : Abundant a (H+20) (K+13)) : LinkedBound a H K := by
  intro q i X h w s r u d A B C L
  obtain ⟨hp,hD,_,hA,_⟩ := sizes L w ha hh
  by_cases hc : Slope q (i+u) d = 0
  · have he : A = 0 := by
      have he := slope h L
      rw [hc,Nat.cast_zero] at he
      have hd : (d:ℚ) ≠ 0 := by exact_mod_cast L.diff.ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hd)).resolve_left (by decide)
    have hg (t : ℕ) (ht : t ∈ X) : gap q (i+t) = gap q (i+u) := by
      have ht' := affine h L ht
      rw [he,mul_zero,zero_mul,add_zero] at ht'
      exact_mod_cast ht'
    have hl := constant_run h w ha hk L.start hg
    refine (Nat.mul_le_mul_left _ hl).trans ?_
    rw [← sq]
    exact ((Nat.pow_le_pow_right (chunk_pos a H) (by decide : 2 ≤ 16)).trans
      (lots ha hh)).trans (Nat.le_mul_of_pos_left _ (by decide))
  · apply apply_sieve ha hh hm (realized h L w ha)
      ((distinct L.pos (Nat.pos_of_ne_zero hc)).injOn) hp _ hD _
      (box h L w ha hh) w.inside
    · change (s:ℤ)*Slope q (i+u) d ≠ 0
      exact mul_ne_zero (by exact_mod_cast L.pos.ne') (by exact_mod_cast hc)
    · simpa only [family,Int.natAbs_mul,Int.natAbs_natCast] using hA

theorem graphs (hs : SplitMass) : GraphBound := by
  intro H K _ _
  filter_upwards [hs (H+20) (K+13), eventually_ge_atTop H, eventually_ge_atTop K,
    eventually_ge_atTop (1000000:ℕ)] with a hm hh hk ha
  exact thin ha hh (linked ha hk hh hm)

theorem target_of_splitting (hs : SplitMass) : Bounty.Statement :=
  target_of_graphs (graphs hs)

end

end Linked
end Bounty

/-!
# Bounds in the half-plane of conditional convergence

The partial sums of a nonprincipal character are periodic and bounded
by its modulus. The Mellin transform of this step function continues
the absolutely convergent Dirichlet series into the right half-plane.
-/

namespace Bounty

open Finset Filter Asymptotics MeasureTheory
open scoped Topology DirichletCharacter
namespace CharSums

noncomputable section
open Classical

variable {m : ℕ} (χ : DirichletCharacter ℂ m) {z : ℂ}

def part (n : ℕ) := ∑ i ∈ Icc 1 n, χ i

theorem part_range (n : ℕ) : part χ n = ∑ i ∈ range n, χ (1+i) := by
  have he : Icc 1 n = Ico 1 (n+1) := by
    ext k
    simp
  rw [part,he,sum_Ico_eq_sum_range]
  simp

theorem trivial (n : ℕ) : ‖part χ n‖ ≤ n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i (_ : i ∈ Icc 1 n) => χ.norm_le_one i)).trans ?_)
  simp [Nat.card_Icc]

variable [NeZero m] {χ}

theorem complete (hn : χ ≠ 1) : part χ m = 0 := by
  rw [part_range,← MulChar.sum_eq_zero_of_ne_one hn]
  refine sum_bij (fun i _ => 1+(i:ZMod m)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj he
    exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp (add_left_cancel he)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro x _
    exact ⟨(x-1).val, mem_range.mpr (ZMod.val_lt _), by simp⟩

theorem period (hn : χ ≠ 1) (n : ℕ) : part χ (m+n) = part χ n := by
  rw [part_range, sum_range_add,← part_range,complete hn,zero_add,part_range]
  simp

theorem bounded (hn : χ ≠ 1) (n : ℕ) : ‖part χ n‖ ≤ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < m
    · exact (trivial _ _).trans (by exact_mod_cast hs.le)
    · have hm : 0 < m := NeZero.pos _
      have he := period hn (n-m)
      rw [Nat.add_sub_of_le (by omega)] at he
      rw [he]
      exact ih _ (by omega)

def step (χ : DirichletCharacter ℂ m) :=
  (Set.Ioi (1:ℝ)).indicator (fun x : ℝ => part χ ⌊x⌋₊)

theorem step_bound (hn : χ ≠ 1) (x : ℝ) : ‖step χ x‖ ≤ m := by
  unfold step
  by_cases he : x ∈ Set.Ioi (1:ℝ)
  · rw [Set.indicator_of_mem he]
    exact bounded hn _
  · rw [Set.indicator_of_notMem he,norm_zero]
    positivity

theorem locally (hn : χ ≠ 1) : LocallyIntegrableOn (step χ) (Set.Ioi 0) volume := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro k _ hk
  have hm : Measurable (step χ) :=
    ((Measurable.of_discrete (f := part χ)).comp
      (measurable_id (α := ℝ)).nat_floor).indicator (measurableSet_Ioi (a := (1:ℝ)))
  exact IntegrableOn.of_bound hk.measure_lt_top hm.aestronglyMeasurable _
    (Eventually.of_forall (step_bound hn))

theorem regular (hn : χ ≠ 1) (hz : 0 < z.re) :
    DifferentiableAt ℂ (mellin (step χ)) (-z) := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-z).re-1) (locally hn)
  · exact isBigO_iff.mpr ⟨(m:ℝ), Eventually.of_forall fun t => by
      simpa using step_bound hn t⟩
  · simpa
  · refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht
    have he : t ∉ Set.Ioi (1:ℝ) := not_lt.mpr (Set.mem_Iio.mp ht).le
    simp [step,he]
  · linarith

omit [NeZero m] in
theorem integral (χ : DirichletCharacter ℂ m) (z : ℂ) :
    mellin (step χ) (-z) =
      ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) := by
  have hi : Set.Ioi (0:ℝ) ∩ Set.Ioi 1 = Set.Ioi 1 := Set.inter_eq_right.mpr
    (Set.Ioi_subset_Ioi zero_le_one)
  let f := fun t : ℝ => part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1))
  change _ = ∫ t in Set.Ioi (1:ℝ), f t
  rw [← hi,← setIntegral_indicator measurableSet_Ioi,mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  by_cases ht : t ∈ Set.Ioi (1:ℝ)
  · simp [step,f,ht,smul_eq_mul,mul_comm,sub_eq_add_neg,add_comm]
  · simp [step,ht]

theorem agrees (hn : χ ≠ 1) (hz : 1 < z.re) :
    DirichletCharacter.LFunction χ z = z * mellin (step χ) (-z) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz,integral]
  exact LSeries_eq_mul_integral _ (r := 0) le_rfl (by linarith)
    (χ.LSeriesSummable_of_one_lt_re hz)
    (isBigO_iff.mpr ⟨(m:ℝ), Eventually.of_forall fun n => by simpa [part] using bounded hn n⟩)

theorem continuation (hn : χ ≠ 1) (hz : 0 < z.re) :
    DirichletCharacter.LFunction χ z =
      z * ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) := by
  let U : Set ℂ := {s | 0 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := convex_halfSpace_gt Complex.reLm.isLinear 0
  have hf := (DirichletCharacter.differentiable_LFunction hn).differentiableOn.analyticOnNhd ho
  have hg : DifferentiableOn ℂ (fun s : ℂ => s * mellin (step χ) (-s)) U :=
    fun s hs => (differentiableAt_id.mul
      ((regular hn hs).comp s differentiableAt_id.neg)).differentiableWithinAt
  have he : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2:ℂ)]
      fun s => s * mellin (step χ) (-s) := by
    have ht : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by change (1:ℝ)<(2:ℂ).re;norm_num)
    exact eventually_of_mem ht fun _ hs => agrees hn hs
  rw [← integral]
  exact hf.eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd ho)
    hc.isPreconnected (by change (0:ℝ)<(2:ℂ).re;norm_num) he hz

theorem at_right (χ : DirichletCharacter ℂ m) (hz : 1 < z.re) :
    DirichletCharacter.LFunction χ z =
      z * ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact LSeries_eq_mul_integral _ zero_le_one hz (χ.LSeriesSummable_of_one_lt_re hz)
    (isBigO_of_le _ fun n => by simpa [part] using trivial χ n)

theorem growth (hn : χ ≠ 1 ∨ 1 < z.re) {δ B e : ℝ} (hd : 0 < δ) (he : 0 ≤ e)
    (hz : e+δ ≤ z.re) (hb : 0 ≤ B)
    (hp : ∀ t : ℝ, 1 < t → ‖part χ ⌊t⌋₊‖ ≤ B*t^e) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * (B * δ⁻¹) := by
  have ho : DirichletCharacter.LFunction χ z =
      z * ∫ t in Set.Ioi (1:ℝ), part χ ⌊t⌋₊ * (t:ℂ)^(-(z+1)) :=
    hn.elim (fun h => continuation h (by linarith)) (at_right χ)
  rw [ho,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hf : -δ-1 < -1 := by linarith
  have hg := (integrableOn_Ioi_rpow_of_lt hf (by norm_num : (0:ℝ)<1)).const_mul B
  refine le_trans (norm_integral_le_of_norm_le hg ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 1 < t := ht
    have ht₀ : 0 < t := by linarith
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
    calc
      _ ≤ B*t^e*t^(-(z+1)).re := by gcongr;exact hp t ht'
      _ ≤ _ := by
        rw [mul_assoc,← Real.rpow_add ht₀]
        apply mul_le_mul_of_nonneg_left _ hb
        apply Real.rpow_le_rpow_of_exponent_le ht'.le
        simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
        linarith
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt hf (by norm_num : (0:ℝ) < 1),
      Real.one_rpow,sub_add_cancel,neg_div_neg_eq,one_div]

theorem outer (hn : χ ≠ 1) (hz : (1:ℝ)/2 ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * ((m:ℝ) * 2) := by
  simpa using growth (Or.inl hn) (δ := 1/2) (e := 0) (B := m) (by norm_num) le_rfl
    (by linarith) (by positivity) (fun t _ => by simpa using bounded hn ⌊t⌋₊)

theorem inner (χ : DirichletCharacter ℂ m) {δ : ℝ} (hd : 0 < δ) (hz : 1+δ ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ ‖z‖ * δ⁻¹ := by
  simpa using growth (χ := χ) (Or.inr (by linarith : 1 < z.re)) (B := 1) hd zero_le_one hz zero_le_one (fun t ht => by
    simpa using (trivial χ ⌊t⌋₊).trans (Nat.floor_le (by linarith : 0 ≤ t)))

theorem two_le (χ : DirichletCharacter ℂ m) : ‖DirichletCharacter.LFunction χ 2‖ ≤ 2 := by
  simpa using inner χ (δ := 1) (z := 2) zero_lt_one (by norm_num)

theorem two_ge (χ : DirichletCharacter ℂ m) : 1/2 ≤ ‖DirichletCharacter.LFunction χ 2‖ := by
  have h := χ.norm_LFunction_product_ge_one (x := 1) zero_lt_one 0
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_zero,add_zero,one_add_one_eq_two,
    norm_mul,norm_pow] at h
  have ht : ‖DirichletCharacter.LFunctionTrivChar m 2‖ ≤ 2 :=
    two_le (1 : DirichletCharacter ℂ m)
  by_contra! hb
  have he := pow_lt_pow_left₀ hb (norm_nonneg _) (by decide : (4:ℕ) ≠ 0)
  have hh := h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht 3)
      (by positivity)) (two_le (χ^2)) (norm_nonneg _) (by positivity))
  linarith

end

end CharSums
end Bounty

/-!
# Uniform variation of the logarithm of L

The choice of a small annulus depending on K is crucial. The
three-circles exponent can be made arbitrarily small, so that
conductor growth is absorbed by the short real displacement. The
Schwarz lemma then removes the remaining factor.
-/

namespace Bounty

open Set Filter Metric CharSums DirichletCharacter SieveSizes
open scoped Topology
namespace LogEst

noncomputable section
open Classical

/-- The four used results of the Dirichlet nonvanishing development.
An instance with no hypotheses is supplied by the final assembly. -/
structure Input : Prop where
  free {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) {s : ℂ}
    (hs : (7/8:ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) : LFunction χ s ≠ 0
  logarithm {L : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hL : DifferentiableOn ℂ L (ball c R))
    (h0 : ∀ z ∈ ball c R, L z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧
      EqOn (Complex.exp ∘ g) L (ball c R)
  bc {g : ℂ → ℂ} {c : ℂ} {r R M A : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hM : 0 < M) (hA : 0 ≤ A)
    (hg : DifferentiableOn ℂ g (ball c R))
    (hRe : ∀ z ∈ ball c R, (g z).re ≤ M) (hc : ‖g c‖ ≤ A)
    {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖g z‖ ≤ 2 * M * r / (R - r) + A * (R + r) / (R - r)
  power {g : ℂ → ℂ} {c z : ℂ} {r ρ R S A B T : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hRS : R < S)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hT : 1 ≤ T)
    (hg : DifferentiableOn ℂ g (ball c S))
    (ha : ∀ w ∈ closedBall c r, ‖g w‖ ≤ A)
    (hb : ∀ w ∈ closedBall c R, ‖g w‖ ≤ B * T)
    (hz : z ∈ closedBall c ρ) :
    ‖g z‖ ≤ A * B * T ^ ((Real.log ρ - Real.log r) /
      (Real.log R - Real.log r))

def theta (δ : ℝ) :=
  (Real.log (1+δ) - Real.log (1-δ))/(Real.log (17/16)-Real.log (1-δ))

def Suitable (K : ℕ) (δ : ℝ) :=
  0 < δ ∧ δ < 1/16 ∧ theta δ < 1/(4096*((K:ℝ)+1))

theorem suitable (K : ℕ) : ∃ δ, Suitable K δ := by
  have hc : ContinuousAt theta 0 := by
    unfold theta
    have hd : Real.log (17/16) - Real.log (1-0) ≠ 0 := by
      simpa using (Real.log_pos (by norm_num : (1:ℝ)<17/16)).ne'
    fun_prop (disch := norm_num <;> assumption)
  have ht : theta 0 < 1/(4096*((K:ℝ)+1)) := by
    simp only [theta,add_zero,sub_zero,sub_self,zero_div]
    positivity
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), Suitable K δ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/16)),
      mem_nhdsWithin_of_mem_nhds (hc (Iio_mem_nhds ht))] with δ ha hb hh
    exact ⟨ha,hb,hh⟩
  exact he.exists

variable {K a m : ℕ} {δ : ℝ} [NeZero m] {χ : DirichletCharacter ℂ m} {g : ℂ → ℂ}

theorem exponent (ha : 4096 ≤ a) (hδ : Suitable K δ) :
    ((2:ℝ)^(K*a))^(theta δ) ≤ 2^(small a) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast _ (small a)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  refine (mul_le_mul_of_nonneg_left hδ.2.2.le (by positivity : (0:ℝ) ≤ ↑(K*a))).trans ?_
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  exact_mod_cast (show K*a ≤ small a*(4096*(K+1)) by
    have hs : a ≤ small a * 4096 := by unfold small;omega
    nlinarith)

theorem in_disk {z : ℂ} {R : ℝ} (hz : z ∈ ball (2:ℂ) R) :
    2-R < z.re ∧ ‖z‖ < R+2 := by
  have he : ‖z-2‖ < R := by rwa [mem_ball, dist_eq_norm] at hz
  have h₁ := Complex.abs_re_le_norm (z-2)
  have h₂ := norm_sub_norm_le z (2:ℂ)
  norm_num at h₁
  norm_num at h₂
  constructor <;> linarith [neg_le_abs (z.re-2)]

def logL (χ : DirichletCharacter ℂ m) (z : ℂ) : ℝ := Real.log ‖LFunction χ z‖

structure Branch (χ : DirichletCharacter ℂ m) (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g (ball 2 (9/8))
  val : ∀ z ∈ ball (2:ℂ) (9/8), (g z).re = logL χ z - logL χ 2
  base : g 2 = 0

theorem branch (h : Input) (hn : χ ≠ 1) : ∃ g, Branch χ g := by
  have hf : ∀ z ∈ ball (2:ℂ) (9/8), LFunction χ z ≠ 0 := by
    intro z hz
    exact h.free χ (by linarith [(in_disk hz).1]) (fun he => hn he.1)
  obtain ⟨f,hd,he⟩ := h.logarithm (by norm_num : (0:ℝ)<9/8)
    (differentiable_LFunction hn).differentiableOn hf
  have hl (z : ℂ) (hz : z ∈ ball (2:ℂ) (9/8)) : logL χ z = (f z).re := by
    rw [logL,show LFunction χ z = Complex.exp (f z) from (he hz).symm,
      Complex.norm_exp,Real.log_exp]
  refine ⟨fun z => f z - f 2,hd.sub_const _,?_,sub_self _⟩
  intro z hz
  rw [Complex.sub_re,hl _ hz,hl _ (mem_ball_self (by norm_num))]

theorem lower (χ : DirichletCharacter ℂ m) : -1 ≤ logL χ 2 := by
  refine le_trans ?_ (Real.log_le_log (by norm_num) (two_ge χ))
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
  linarith [Real.log_two_lt_d9]

theorem outer_re (h : Input) (hn : χ ≠ 1) (hg : Branch χ g)
    (hm : m ≤ 2^(2^(K*a))) {z : ℂ} (hz : z ∈ ball (2:ℂ) (9/8)) :
    (g z).re ≤ 10*(2:ℝ)^(K*a) := by
  obtain ⟨h₁,h₂⟩ := in_disk hz
  have hl := h.free χ (s := z) (by linarith) (fun he => hn he.1)
  have hu : ‖LFunction χ z‖ ≤ 8*m := by
    refine (outer hn (z := z) (by linarith)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : ‖z‖ ≤ 4) (Nat.cast_nonneg (α := ℝ) m)]
  have hm' : (m:ℝ) ≤ 2^(2^(K*a):ℕ) := by exact_mod_cast hm
  have hp : 0 < m := NeZero.pos _
  have hv := (Real.log_le_log (norm_pos_iff.mpr hl) hu).trans
    (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hm' (by norm_num)))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hv
  push_cast at hv
  rw [hg.val z hz]
  have hh := lower χ
  unfold logL at hh ⊢
  have ht : 1 ≤ (2:ℝ)^(K*a) := one_le_pow₀ (by norm_num)
  nlinarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

def innerRe (δ : ℝ) := 4*(δ/2)⁻¹ + 1
def innerNorm (δ : ℝ) := 1 + 2*innerRe δ*(1-δ)/((1-δ/2)-(1-δ))

theorem inner_re (h : Input) (hn : χ ≠ 1) (hg : Branch χ g) (hd : Suitable K δ)
    {z : ℂ} (hz : z ∈ ball (2:ℂ) (1-δ/2)) : (g z).re ≤ innerRe δ := by
  obtain ⟨h₁,h₂⟩ := in_disk hz
  have hp := hd.1
  have hl := h.free χ (s := z) (by linarith) (fun he => hn he.1)
  have hu : ‖LFunction χ z‖ ≤ 4*(δ/2)⁻¹ :=
    (inner χ (by positivity) (z := z) (δ := δ/2) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hr := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hl)
  rw [hg.val z (ball_subset_ball (by linarith : 1-δ/2 ≤ 9/8) hz),innerRe]
  have hh := lower χ
  unfold logL at hh ⊢
  linarith

theorem innerNorm_ge (hd : Suitable K δ) : 1 ≤ innerNorm δ := by
  have hp := hd.1
  have hx := hd.2.1
  have hl : 0 < 1-δ := by linarith
  have hr : 0 < 1-δ/2-(1-δ) := by linarith
  rw [innerNorm,innerRe]
  exact le_add_of_nonneg_right (by positivity)

theorem control (h : Input) (hn : χ ≠ 1) (hg : Branch χ g)
    (ha : 4096 ≤ a) (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ)
    {z : ℂ} (hz : z ∈ closedBall (2:ℂ) (1+δ)) :
    ‖g z‖ ≤ innerNorm δ * 400 * (2:ℝ)^small a := by
  have hp := hd.1
  have hx := hd.2.1
  have hi := innerNorm_ge hd
  have hi' : 0 < innerRe δ := by unfold innerRe;positivity
  have ht : 1 ≤ (2:ℝ)^(K*a) := one_le_pow₀ (by norm_num)
  have hc : ‖g 2‖ ≤ 0 := by rw [hg.base,norm_zero]
  have ho (w : ℂ) (hw : w ∈ closedBall (2:ℂ) (17/16)) :
      ‖g w‖ ≤ 400*(2:ℝ)^(K*a) := by
    have hu := h.bc (by norm_num) (by norm_num) (by positivity) le_rfl hg.diff
      (fun z hz => outer_re h hn hg hm hz) hc hw
    norm_num at hu
    linarith
  have hr (w : ℂ) (hw : w ∈ closedBall (2:ℂ) (1-δ)) :
      ‖g w‖ ≤ innerNorm δ := by
    have hu := h.bc (by linarith) (by linarith) hi' le_rfl
      (hg.diff.mono (ball_subset_ball (by linarith : 1-δ/2 ≤ 9/8)))
      (fun z hz => inner_re h hn hg hd hz) hc hw
    unfold innerNorm
    simp only [zero_mul,zero_div,add_zero] at hu
    linarith
  refine (h.power (by linarith) (by linarith) (by linarith) (by norm_num)
    hi (by norm_num) ht hg.diff hr ho hz).trans ?_
  exact mul_le_mul_of_nonneg_left (exponent ha hd) (by positivity)

def pt (x : ℝ) : ℂ := 1 + (x:ℂ)

theorem dist_pt (x y : ℝ) : dist (pt x) (pt y) = |x-y| := by
  simp [pt,dist_eq_norm, ← Complex.ofReal_sub]

theorem dist_two {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1) : dist (pt x) 2 ≤ 1 := by
  rw [show (2:ℂ) = pt 1 by norm_num [pt], dist_pt]
  exact abs_le.mpr (by constructor <;> linarith)

def allowance (δ : ℝ) := 2 * (innerNorm δ * 400) / δ

theorem variation (h : Input) (hn : χ ≠ 1)
    (ha : 4096 ≤ a) (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < δ)
    (hsize : y * 2^small a ≤ 1) :
    logL χ (pt y) - logL χ (pt x) ≤ allowance δ := by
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
    _ ≤ allowance δ * 1 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (sub_le_self y hx) (by positivity)).trans hsize) hpos
    _ = _ := mul_one _

end

end LogEst
end Bounty

/-!
# Linear terms of the Euler products

The logarithm differs from its prime terms by a universal bounded
error. Pair a character with the trivial one modulo 1. The residue
of zeta supplies the gain. A principal character only increases the
difference of the two prime sums.
-/

namespace Bounty

open Filter Metric LogEst DirichletCharacter
open scoped Topology
namespace Euler

noncomputable section
open Classical

variable {m : ℕ} (χ : DirichletCharacter ℂ m) {x y : ℝ}

def weight (x : ℝ) (p : ℕ) := (p:ℝ)^(-(1+x))
def coeff (χ : DirichletCharacter ℂ m) (p : ℕ) : ℝ := (χ p).re
def first (χ : DirichletCharacter ℂ m) (x : ℝ) (p : Nat.Primes) :=
  coeff χ p * weight x p
def linear (χ : DirichletCharacter ℂ m) (x : ℝ) :=
  ∑' p : Nat.Primes, first χ x p
def err (p : Nat.Primes) := ((p:ℕ):ℝ)^(-(2:ℝ))
def totalErr : ℝ := ∑' p : Nat.Primes, err p
def plain : DirichletCharacter ℂ 1 := 1
def W (x : ℝ) := ∑' p : Nat.Primes, weight x p

theorem coeff_bound (p : ℕ) : |coeff χ p| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)

theorem plain_coeff (p : ℕ) : coeff plain p = 1 := by
  have he : (p:ZMod 1) = 1 := Subsingleton.elim _ _
  simp [coeff,he]

theorem weight_nn (x : ℝ) (p : ℕ) : 0 ≤ weight x p := by unfold weight;positivity

theorem prime_ge (p : Nat.Primes) : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.two_le

theorem decreasing (h : x ≤ y) (p : Nat.Primes) : weight y p ≤ weight x p :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [prime_ge p]) (by linarith)

theorem w_le (hx : 0 ≤ x) (p : Nat.Primes) : weight x p ≤ ((p:ℕ):ℝ)⁻¹ := by
  refine (decreasing hx p).trans ?_
  rw [weight,add_zero,Real.rpow_neg (by positivity),Real.rpow_one]

theorem half (hx : 0 ≤ x) (p : Nat.Primes) : weight x p ≤ 1/2 := by
  exact (w_le hx p).trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (prime_ge p))

theorem sq_le (hx : 0 ≤ x) (p : Nat.Primes) : (weight x p)^2 ≤ err p := by
  refine (pow_le_pow_left₀ (weight_nn _ _) (w_le hx p) 2).trans ?_
  rw [err,Real.rpow_neg (by positivity),Real.rpow_two, inv_pow]

theorem ws (hx : 0 < x) : Summable (fun p : Nat.Primes => weight x p) :=
  Nat.Primes.summable_rpow.mpr (by linarith : -(1+x) < -1)

theorem has_err : HasSum err totalErr :=
  (Nat.Primes.summable_rpow.mpr (by norm_num : -(2:ℝ) < -1)).hasSum

theorem has_first (hx : 0 < x) : HasSum (first χ x) (linear χ x) := by
  apply Summable.hasSum
  refine (ws hx).of_norm_bounded ?_
  intro p
  rw [first,Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_nn x _)]
  exact mul_le_of_le_one_left (weight_nn _ _) (coeff_bound χ _)

theorem plain_sum (x : ℝ) : linear plain x = W x := by simp [linear,first,plain_coeff,W]

def factor (x : ℝ) (p : Nat.Primes) : ℂ := χ (p:ℕ) * ((p:ℕ):ℂ)^(-pt x)

theorem factor_eq (x : ℝ) (p : Nat.Primes) :
    factor χ x p = χ (p:ℕ) * (weight x p:ℂ) := by
  rw [factor,weight,Complex.ofReal_cpow (by positivity),pt]
  push_cast
  rfl

theorem factor_re (x : ℝ) (p : Nat.Primes) : (factor χ x p).re = first χ x p := by
  rw [factor_eq,first,coeff]
  simp

theorem norm_factor (x : ℝ) (p : Nat.Primes) : ‖factor χ x p‖ ≤ weight x p := by
  rw [factor_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn x _)]
  exact mul_le_of_le_one_left (weight_nn _ _) (χ.norm_le_one _)

def term (x : ℝ) (p : Nat.Primes) := (-Complex.log (1-factor χ x p)).re

theorem point_error (hx : 0 < x) (p : Nat.Primes) :
    ‖term χ x p - first χ x p‖ ≤ err p := by
  let z := factor χ x p
  have h₁ : ‖-z‖ ≤ 1/2 := (norm_neg z).le.trans ((norm_factor χ x p).trans (half hx.le p))
  have h₂ := Complex.norm_log_one_add_sub_self_le (z := -z) (by linarith)
  have hi : (1-‖-z‖)⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num : (0:ℝ)<1/2) (by linarith : 1/2 ≤ 1-‖-z‖)).trans (by norm_num)
  have ht : ‖Complex.log (1+-z) - -z‖ ≤ err p := by
    refine h₂.trans ?_
    have hz : ‖-z‖^2 ≤ err p := (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_neg z).le.trans (norm_factor χ x p)) 2).trans (sq_le hx.le p)
    linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖-z‖)]
  rw [term,← factor_re,Real.norm_eq_abs]
  have ha := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.neg_re,sub_neg_eq_add] at ha
  rw [Complex.neg_re,← neg_add',abs_neg]
  exact ha

def paired (x y : ℝ) (p : Nat.Primes) :=
  (1+coeff χ p) * (weight x p-weight y p)

def combined (x y : ℝ) := (W x-W y)+(linear χ x - linear χ y)

theorem has_paired (hx : 0 < x) (hy : 0 < y) :
    HasSum (paired χ x y) (combined χ x y) := by
  have h := (((ws hx).hasSum).sub (ws hy).hasSum).add ((has_first χ hx).sub (has_first χ hy))
  refine h.congr_fun ?_
  intro p
  unfold paired first
  ring

theorem principal (hx : 0 < x) (hy : x ≤ y) :
    0 ≤ linear (1:DirichletCharacter ℂ m) x - linear (1:DirichletCharacter ℂ m) y := by
  have h := (has_first (1:DirichletCharacter ℂ m) hx).sub
    (has_first (1:DirichletCharacter ℂ m) (hx.trans_le hy))
  rw [← h.tsum_eq]
  apply tsum_nonneg
  intro p
  rw [first,first,← mul_sub]
  apply mul_nonneg _ (sub_nonneg.mpr (decreasing hy p))
  unfold coeff
  by_cases hp : IsUnit ((p:ℕ):ZMod m)
  · rw [MulChar.one_apply hp,Complex.one_re]
    exact zero_le_one
  · rw [MulChar.map_nonunit _ hp,Complex.zero_re]

variable [NeZero m]

theorem has_term (hx : 0 < x) : HasSum (term χ x) (logL χ (pt x)) := by
  have hp : 1 < (pt x).re := by simp [pt,hx]
  rw [logL,LFunction_eq_LSeries _ hp,← LSeries_eulerProduct_exp_log χ hp,
    Complex.norm_exp,Real.log_exp]
  exact Complex.hasSum_re (χ.summable_neg_log_one_sub_mul_prime_cpow hp).hasSum

theorem accuracy (hx : 0 < x) : |logL χ (pt x) - linear χ x| ≤ totalErr :=
  ((has_term χ hx).sub (has_first χ hx)).norm_le_of_bounded has_err (point_error χ hx)

theorem gain {K a : ℕ} {δ : ℝ} (h : Input) (ha : 4096 ≤ a)
    (hm : m ≤ 2^(2^(K*a))) (hd : Suitable K δ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < δ) (hsize : y * 2^SieveSizes.small a ≤ 1) :
    W x - W y - (allowance δ + 2*totalErr) ≤ combined χ x y := by
  unfold combined
  have hx' := abs_le.mp (accuracy χ hx)
  have hy' := abs_le.mp (accuracy χ (hx.trans_le hxy))
  by_cases hn : χ = 1
  · have hp := principal (m := m) hx hxy
    rw [← hn] at hp
    have hi := innerNorm_ge hd
    have hδ := hd.1
    have hu : 0 ≤ allowance δ := by unfold allowance;positivity
    linarith
  · have hv := variation h hn ha hm hd hx.le hxy hy hsize
    linarith

theorem pole : Tendsto (fun x : ℝ => Real.log x + logL plain (pt x))
    (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto pt (𝓝[>] 0) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous pt := by unfold pt;fun_prop
      simpa [pt] using (hc.continuousWithinAt (s := Set.Ioi 0) (x := (0:ℝ))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hh : 0 < x := hx
      simp [pt,hh.ne']
  have he := (riemannZeta_residue_one.comp hm).norm.log (by simp)
  rw [norm_one,Real.log_one] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hh : 0 < x := hx
  have hz := riemannZeta_ne_zero_of_one_lt_re (s := pt x) (by simp [pt,hh])
  simp only [Function.comp_apply,norm_mul,logL,LFunction_modOne_eq]
  rw [Real.log_mul (by simp [pt,hh.ne']) (norm_ne_zero_iff.mpr hz)]
  simp [pt,Real.norm_of_nonneg hh.le]

theorem w_bound : ∀ᶠ x in 𝓝[>] (0:ℝ), |W x + Real.log x| ≤ totalErr + 1 := by
  filter_upwards [self_mem_nhdsWithin, pole.eventually (Metric.ball_mem_nhds _ zero_lt_one)]
    with x hx ht
  have hp : 0 < x := hx
  rw [Real.dist_eq,sub_zero] at ht
  have ha := accuracy plain hp
  rw [plain_sum] at ha
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp ha,abs_lt.mp ht])

end

end Euler
end Bounty

/-!
# Concentration between the two cutoffs

Compare each end of the prime sum with a constant multiple of a
convergent Euler sum. Only the residue of zeta at 1 is used.
-/

namespace Bounty

open Filter LogEst Euler
open scoped Topology
namespace Cutoff

noncomputable section
open Classical

def R (b : ℕ) := (2:ℝ)^b
def x (b : ℕ) := (R b ^ 4)⁻¹
def y (b : ℕ) := (R b ^ 3)⁻¹
def lower (b : ℕ) := 2^(2^(2*b))
def upper (b : ℕ) := 2^(2^(5*b))

variable {b : ℕ} {p : Nat.Primes}

theorem pos (b : ℕ) : 0 < R b := by unfold R;positivity
theorem ge (b : ℕ) : 1 ≤ R b := one_le_pow₀ (by norm_num)
theorem xpos (b : ℕ) : 0 < x b := by have := pos b;unfold x;positivity
theorem ypos (b : ℕ) : 0 < y b := by have := pos b;unfold y;positivity

theorem xy (b : ℕ) : x b ≤ y b :=
  inv_anti₀ (by have := pos b; positivity)
    (pow_le_pow_right₀ (ge b) (by decide : 3 ≤ 4))

theorem size (b : ℕ) : y b * 2^b ≤ 1 := by
  change (R b^3)⁻¹ * R b ≤ 1
  rw [inv_mul_le_iff₀ (by have := pos b;positivity),mul_one]
  exact (pow_one (R b)).symm.le.trans (pow_le_pow_right₀ (ge b) (by decide))

theorem log_lower (b : ℕ) : Real.log (lower b) = R b ^ 2 * Real.log 2 := by
  rw [lower]
  push_cast
  rw [Real.log_pow]
  push_cast
  rw [R,← pow_mul,mul_comm b 2]

theorem log_upper (b : ℕ) : Real.log (upper b) = R b ^ 5 * Real.log 2 := by
  rw [upper]
  push_cast
  rw [Real.log_pow]
  push_cast
  rw [R,← pow_mul,mul_comm b 5]

theorem shift (p : Nat.Primes) (u v : ℝ) :
    weight v p = weight u p * ((p:ℕ):ℝ)^(-(v-u)) := by
  have hp : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  rw [weight, weight,← Real.rpow_add hp]
  ring_nf

theorem bottom (hp : (p:ℕ) ≤ lower b) :
    weight (x b) p - weight (y b) p ≤ (R b)⁻¹ * weight (x b) p := by
  have hp' : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  have hl : Real.log (p:ℕ) ≤ R b ^ 2 := by
    have ht := Real.log_le_log hp' (Nat.cast_le.mpr hp)
    rw [log_lower] at ht
    exact ht.trans (mul_le_of_le_one_right (sq_nonneg _) (by linarith [Real.log_two_lt_d9]))
  have hh : Real.log (p:ℕ) * (y b - x b) ≤ (R b)⁻¹ := by
    refine (mul_le_mul hl (sub_le_self (y b) (xpos b).le)
      (sub_nonneg.mpr (xy b)) (sq_nonneg _)).trans ?_
    have hr := pos b
    rw [y]
    exact le_of_eq (by field_simp)
  have hc := Real.add_one_le_exp (Real.log (p:ℕ) * (-(y b-x b)))
  have hv : 1 - ((p:ℕ):ℝ)^(-(y b-x b)) ≤ (R b)⁻¹ := by
    rw [Real.rpow_def_of_pos hp']
    linarith
  rw [shift p (x b) (y b)]
  linarith [mul_le_mul_of_nonneg_right hv (weight_nn (x b) p)]

theorem top (hb : 60 ≤ b) (hp : upper b ≤ (p:ℕ)) :
    weight (x b) p - weight (y b) p ≤ (R b)⁻¹ * weight (x b/2) p := by
  have hp' : (0:ℝ) < (p:ℕ) := by linarith [prime_ge p]
  have hl : R b ^ 5 * Real.log 2 ≤ Real.log (p:ℕ) :=
    (log_upper b).symm.le.trans (Real.log_le_log (by unfold upper;positivity) (Nat.cast_le.mpr hp))
  have hg : 2*(b:ℝ) ≤ R b := by
    unfold R
    exact_mod_cast (show 2*b ≤ 2^b by have := Scales.j_dom hb;omega)
  have hr := pos b
  have hx := xpos b
  have hpow : ((p:ℕ):ℝ)^(-(x b-x b/2)) ≤ (R b)⁻¹ := by
    rw [Real.rpow_def_of_pos hp',← Real.le_log_iff_exp_le (by positivity),Real.log_inv]
    have he : Real.log (R b) = b*Real.log 2 := Real.log_pow _ _
    have hs : (b:ℝ) * Real.log 2 ≤ Real.log (p:ℕ) * (x b/2) := by
      calc
        _ ≤ R b/2 * Real.log 2 := mul_le_mul_of_nonneg_right (by linarith)
          (Real.log_nonneg (by norm_num))
        _ = R b ^ 5 * Real.log 2 * (x b/2) := by unfold x;field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
    linarith
  refine (sub_le_self _ (weight_nn _ _)).trans ?_
  rw [shift p (x b/2) (x b),mul_comm]
  exact mul_le_mul_of_nonneg_right hpow (weight_nn _ _)

theorem limit_inv {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun b => (R b^k)⁻¹) atTop (𝓝[>] (0:ℝ)) := by
  have h : Tendsto (fun b => R b^k) atTop atTop :=
    tendsto_atTop_mono (f := R)
      (fun b => (pow_one (R b)).symm.le.trans (pow_le_pow_right₀ (ge b) hk))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  exact tendsto_nhdsWithin_iff.mpr ⟨h.inv_tendsto_atTop,
    Eventually.of_forall fun b => Set.mem_Ioi.mpr (by have := pos b;positivity)⟩

theorem limit_x : Tendsto x atTop (𝓝[>] (0:ℝ)) := limit_inv (by decide)
theorem limit_y : Tendsto y atTop (𝓝[>] (0:ℝ)) := limit_inv (by decide)

theorem limit_half : Tendsto (fun b => x b/2) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
    fun b => Set.mem_Ioi.mpr (by have := xpos b;positivity)⟩
  have h := (tendsto_nhdsWithin_iff.mp limit_x).1.div_const 2
  simpa using h

theorem log_x (b : ℕ) : Real.log (x b) = -4*(b:ℝ)*Real.log 2 := by
  rw [x, Real.log_inv,Real.log_pow,R,Real.log_pow]
  push_cast
  ring

theorem log_y (b : ℕ) : Real.log (y b) = -3*(b:ℝ)*Real.log 2 := by
  rw [y, Real.log_inv,Real.log_pow,R,Real.log_pow]
  push_cast
  ring

structure Ready (b M : ℕ) (δ : ℝ) : Prop where
  big : 60 ≤ b
  small : y b < δ
  left : (R b)⁻¹ * W (x b) ≤ 1
  right : (R b)⁻¹ * W (x b/2) ≤ 1
  enough : 2*(M:ℝ)+6 ≤ W (x b) - W (y b) - (allowance δ + 2*totalErr)

theorem ready (M : ℕ) {δ : ℝ} (hd : 0 < δ) : ∀ᶠ b in atTop, Ready b M δ := by
  have h₁ : ∀ᶠ b : ℕ in atTop, totalErr+1 ≤ (b:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have h₂ : ∀ᶠ b : ℕ in atTop,
      2*(2*(M:ℝ)+8+allowance δ+4*totalErr) ≤ (b:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have h₃ : ∀ᶠ b in atTop, y b < δ :=
    (tendsto_nhdsWithin_iff.mp limit_y).1.eventually (gt_mem_nhds hd)
  filter_upwards [eventually_ge_atTop (60:ℕ),h₁,h₂,h₃,limit_x.eventually w_bound,
    limit_y.eventually w_bound,limit_half.eventually w_bound] with b hb he ha hy hx hw hh
  rw [log_x] at hx
  rw [log_y] at hw
  rw [Real.log_div (xpos b).ne' (by norm_num),log_x] at hh
  have hg : 16000000*(b:ℝ) ≤ R b := by unfold R;exact_mod_cast Scales.j_dom hb
  have hc : (60:ℝ) ≤ b := by exact_mod_cast hb
  have hhi := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  have hlo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) b)
  refine ⟨hb,hy,?_,?_,?_⟩
  · rw [inv_mul_le_iff₀ (pos b),mul_one]
    linarith [abs_le.mp hx]
  · rw [inv_mul_le_iff₀ (pos b),mul_one]
    linarith [abs_le.mp hh,Real.log_two_lt_d9]
  · linarith [abs_le.mp hx,abs_le.mp hw]

theorem small_limit : Tendsto SieveSizes.small atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2048*b)] with a ha
  unfold SieveSizes.small
  omega

end

end Cutoff
end Bounty

/-!
# Uniform harmonic mass of splitting primes

The paired sum is zero at inert primes. The large divisors of B
contribute at most one because their number is at most the bit length
of B.
-/

namespace Bounty

open Finset Filter SieveSizes Euler Bounty.Cycle Cutoff LogEst
namespace PrimeMass

noncomputable section
open Classical

variable {a b m K M : ℕ} {B Δ : ℤ} {p : Nat.Primes} {χ : DirichletCharacter ℂ m}

def onSet (F : Finset ℕ) (p : Nat.Primes) : ℝ :=
  if (p:ℕ) ∈ F then ((p:ℕ):ℝ)⁻¹ else 0

theorem on_nonneg (F : Finset ℕ) (p : Nat.Primes) : 0 ≤ onSet F p := by
  unfold onSet
  split <;> positivity

theorem has_on {F : Finset ℕ} (h : primes F) : HasSum (onSet F) (Sieve.total F) := by
  let f := fun n : ℕ => if n ∈ F then (n:ℝ)⁻¹ else 0
  have he : Sieve.total F = ∑ n ∈ F, f n := by
    exact sum_congr rfl (fun n hn => (ite_eq_left hn).symm)
  rw [he]
  change HasSum (f ∘ (fun p : Nat.Primes => (p:ℕ))) _
  have hi : Function.Injective (fun p : Nat.Primes => (p:ℕ)) := Nat.Primes.coe_nat_injective
  refine (hi.hasSum_iff (f := f) ?_).mpr ?_
  · intro n hn
    exact ite_eq_right (fun hx => hn ⟨⟨n,h n hx⟩,rfl⟩)
  · exact hasSum_sum_of_ne_finset_zero (fun _ hn => ite_eq_right hn)

def bad (a : ℕ) (B : ℤ) := {p ∈ Nat.primesLE (ceiling a) |
  Cutoff.lower (small a) < p ∧ (B:ZMod p) = 0}

theorem bad_primes (a : ℕ) (B : ℤ) : primes (bad a B) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

theorem good_primes (a : ℕ) (B Δ : ℤ) : primes (splitters a B Δ) :=
  fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2

theorem bad_card (hB : B ≠ 0) (hh : B.natAbs ≤ 2^(2^(K*a))) : #(bad a B) ≤ 2^(K*a) := by
  have hd (p : ℕ) (hp : p ∈ bad a B) : p^(1:ℕ) ∣ B.natAbs := by
    rw [pow_one]
    have he : (B:ZMod p) = 0 := (mem_filter.mp hp).2.2
    simpa using (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp he))
  simpa using IntegralDet.combined_bound (f := fun _ => 1) (bad_primes a B)
    hd (Int.natAbs_pos.mpr hB) hh

theorem bad_cost (ha : 1000000 ≤ a) (hk : K ≤ a)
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

def Detects (χ : DirichletCharacter ℂ m) (Δ : ℤ) :=
  ∀ p : Nat.Primes, 2 < (p:ℕ) → ¬ IsSquare (Δ:ZMod (p:ℕ)) → coeff χ p = -1

def Characters := ∀ Δ : ℤ, Δ ≠ 0 →
  ∃ χ : DirichletCharacter ℂ (8*Δ.natAbs), Detects χ Δ

theorem middle (hd : Detects χ Δ)
    (hp : Cutoff.lower (small a) < (p:ℕ)) (hu : (p:ℕ) ≤ ceiling a)
    (he : coeff χ p ≠ -1) :
    (p:ℕ) ∈ bad a B ∨ (p:ℕ) ∈ splitters a B Δ := by
  have hp' := Nat.mem_primesLE.mpr ⟨hu,p.prop⟩
  by_cases hz : (B:ZMod (p:ℕ)) = 0
  · exact Or.inl (mem_filter.mpr ⟨hp',hp,hz⟩)
  · have h₂ : 2 ≤ Cutoff.lower (small a) := Nat.le_self_pow (by positivity) _
    exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hp',hz⟩,Classical.byContradiction fun hs =>
      he (hd p (h₂.trans_lt hp) hs)⟩)

theorem point (B : ℤ) (hd : Detects χ Δ) (ha : 60 ≤ small a) (p : Nat.Primes) :
    paired χ (x (small a)) (y (small a)) p ≤
      2 * (((R (small a))⁻¹*weight (x (small a)) p +
        (R (small a))⁻¹*weight (x (small a)/2) p) +
        onSet (bad a B) p + onSet (splitters a B Δ) p) := by
  let b := small a
  have hx := xpos b
  have hl : 0 ≤ (R b)⁻¹*weight (x b) p :=
    mul_nonneg (inv_nonneg.mpr (pos b).le) (weight_nn _ _)
  have hu : 0 ≤ (R b)⁻¹*weight (x b/2) p :=
    mul_nonneg (inv_nonneg.mpr (pos b).le) (weight_nn _ _)
  have h₁ := on_nonneg (bad a B) p
  have h₂ := on_nonneg (splitters a B Δ) p
  unfold paired
  change (1+coeff χ p) * (weight (x b) p - weight (y b) p) ≤
    2 * (((R b)⁻¹*weight (x b) p + (R b)⁻¹*weight (x b/2) p) +
        onSet (bad a B) p + onSet (splitters a B Δ) p)
  by_cases hc : coeff χ p = -1
  · rw [hc,add_neg_cancel,zero_mul]
    linarith
  refine (mul_le_mul_of_nonneg_right
    (by linarith [(abs_le.mp (coeff_bound χ p)).2] : 1 + coeff χ p ≤ 2)
    (sub_nonneg.mpr (decreasing (xy b) p))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases hp : (p:ℕ) ≤ Cutoff.lower b
  · linarith [bottom hp]
  by_cases ht : (p:ℕ) ≤ upper b
  · have hw := (sub_le_self _ (weight_nn (y b) p)).trans (w_le hx.le p)
    rcases middle (B := B) hd (lt_of_not_ge hp) ht hc with he|he
    · rw [show onSet (bad a B) p = _ from ite_eq_left he]
      linarith
    · rw [show onSet (splitters a B Δ) p = _ from ite_eq_left he]
      linarith
  · linarith [top (b := b) ha (not_le.mp ht).le]

theorem upper_bound (B : ℤ) (hd : Detects χ Δ) (ha : 60 ≤ small a) :
    combined χ (x (small a)) (y (small a)) ≤
      2 * (((R (small a))⁻¹*W (x (small a)) +
        (R (small a))⁻¹*W (x (small a)/2)) +
        Sieve.total (bad a B) + Sieve.total (splitters a B Δ)) := by
  have hx := xpos (small a)
  have hy := ypos (small a)
  exact hasSum_le (point B hd ha) (has_paired χ hx hy)
    (((((ws hx).hasSum.mul_left _).add ((ws (half_pos hx)).hasSum.mul_left _)).add
      (has_on (bad_primes a B))).add (has_on (good_primes a B Δ)) |>.mul_left 2)

theorem conductor (ha : 1000000 ≤ a) (hd : Δ.natAbs ≤ 2^(2^(K*a))) :
    8*Δ.natAbs ≤ 2^(2^((K+1)*a)) := by
  refine (Nat.mul_le_mul_left _ hd).trans ?_
  rw [show (8:ℕ)=2^3 from rfl, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : 1 ≤ 2^(K*a) := Nat.one_le_pow _ _ (by decide)
  have h₂ := Scales.j_dom (by omega : 60 ≤ a)
  rw [add_mul,one_mul,pow_add]
  nlinarith

theorem mass (h : Input) (hc : Characters) : SplitMass := by
  intro M K
  obtain ⟨δ,hδ⟩ := suitable (K+1)
  filter_upwards [eventually_ge_atTop (1000000:ℕ),eventually_ge_atTop K,
    small_limit.eventually (ready M hδ.1)] with a ha hk hr
  intro B Δ hB hΔ hb hd
  obtain ⟨χ,he⟩ := hc Δ hΔ
  have hn := Int.natAbs_pos.mpr hΔ
  let _ : NeZero (8*Δ.natAbs) := ⟨by positivity⟩
  have hg := gain χ h (by omega) (conductor ha hd) hδ (xpos (small a)) (xy _)
    hr.small (size _)
  have hu := upper_bound B he hr.big
  have hv := bad_cost ha hk hB hb
  linarith only [hg,hu,hv,hr.left,hr.right,hr.enough]

theorem target_of_characters (h : Input) (hc : Characters) :
    Bounty.Statement :=
  Linked.target_of_splitting (mass h hc)

end

end PrimeMass
end Bounty

/-!
# Quadratic characters from Jacobi symbols

Use the periodicity theorem in the right argument of the Jacobi
symbol. Restrict to units modulo eight times the absolute value of
the discriminant, so that all representatives in use are odd.
-/

namespace Bounty

open PrimeMass Euler LogEst
namespace Symbol

noncomputable section
open Classical

variable {Δ : ℤ} {m n : ℕ}

theorem even_modulus (Δ : ℤ) : 2 ∣ 8*Δ.natAbs := dvd_mul_of_dvd_left (by decide) _

theorem odd (Δ : ℤ) (hn : n.Coprime (8*Δ.natAbs)) : Odd n :=
  (hn.of_dvd_right (even_modulus Δ)).odd_of_right

theorem reduce (Δ : ℤ) (hn : Odd n) :
    jacobiSym Δ (n % (8*Δ.natAbs)) = jacobiSym Δ n := by
  have ho : Odd (n % (8*Δ.natAbs)) := by
    rw [Nat.odd_iff,Nat.mod_mod_of_dvd _ (even_modulus Δ)]
    exact Nat.odd_iff.mp hn
  have hd : 4 * Δ.natAbs ∣ 8 * Δ.natAbs :=
    Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) _
  rw [jacobiSym.mod_right Δ ho,Nat.mod_mod_of_dvd _ hd]
  exact (jacobiSym.mod_right Δ hn).symm

theorem odd_val (h : Δ ≠ 0) {z : ZMod (8*Δ.natAbs)} (hz : IsUnit z) : Odd z.val := by
  have hp := Int.natAbs_pos.mpr h
  let _ : NeZero (8*Δ.natAbs) := ⟨by positivity⟩
  exact odd Δ ((ZMod.isUnit_iff_coprime _ _).mp (by rwa [ZMod.natCast_zmod_val]))

def val (Δ : ℤ) (z : ZMod (8*Δ.natAbs)) : ℂ :=
  if IsUnit z then (jacobiSym Δ z.val:ℂ) else 0

theorem val_one (h : Δ ≠ 0) : val Δ 1 = 1 := by
  have hp := Int.natAbs_pos.mpr h
  let _ : Fact (1 < 8*Δ.natAbs) := ⟨by omega⟩
  rw [val,ite_eq_left isUnit_one,ZMod.val_one,jacobiSym.one_right,Int.cast_one]

theorem val_mul (h : Δ ≠ 0) (z w : ZMod (8*Δ.natAbs)) :
    val Δ (z*w) = val Δ z * val Δ w := by
  by_cases hz : IsUnit z
  · by_cases hw : IsUnit w
    · have hs := odd_val h hz
      have ht := odd_val h hw
      rw [val,ite_eq_left (hz.mul hw),val,ite_eq_left hz,val,ite_eq_left hw,ZMod.val_mul,
        reduce Δ (hs.mul ht),jacobiSym.mul_right' Δ (by obtain ⟨_,he⟩ := hs;omega)
          (by obtain ⟨_,he⟩ := ht;omega),Int.cast_mul]
    · simp [val,IsUnit.mul_iff,hw]
  · simp [val,IsUnit.mul_iff,hz]

def character (h : Δ ≠ 0) : DirichletCharacter ℂ (8*Δ.natAbs) where
  toFun := val Δ
  map_one' := val_one h
  map_mul' := val_mul h
  map_nonunit' := fun _ hh => ite_eq_right hh

theorem char_value (h : Δ ≠ 0) (p : Nat.Primes) (hp : 2 < (p:ℕ))
    (hs : ¬ IsSquare (Δ:ZMod (p:ℕ))) : coeff (character h) p = -1 := by
  let _ : Fact (p:ℕ).Prime := ⟨p.prop⟩
  have hd : (p:ℕ).Coprime (8*Δ.natAbs) := by
    rw [p.prop.coprime_iff_not_dvd,p.prop.dvd_mul]
    rintro (hh|hh)
    · have ht := p.prop.dvd_of_dvd_pow (show (p:ℕ) ∣ 2^3 by exact hh)
      exact (not_lt_of_ge (Nat.le_of_dvd (by decide) ht)) hp
    · have he : ((p:ℕ):ℤ) ∣ Δ := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact hh
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
      exact hs (by rw [hz];exact IsSquare.zero)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hd
  have hj := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hs
  change (val Δ (p:ℕ)).re = -1
  rw [val,ite_eq_left hu,ZMod.val_natCast,reduce Δ (p.prop.odd_of_ne_two hp.ne'),hj]
  norm_num

theorem characters : Characters := fun _ h => ⟨character h,char_value h⟩

theorem conclusion (h : Input) : Bounty.Statement :=
  target_of_characters h characters

end

end Symbol
end Bounty

