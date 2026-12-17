import SharperArcs

namespace Bounty.StrongCurves

noncomputable section
open Finset Filter ConvexPrimes Scales Paths Collisions IntegralDet RankTest PlaneLists
  CurveCover Polys GraphReduction SieveSizes
open Classical
variable {q : ℕ → ℕ} {a i K H m p : ℕ} {X : Finset ℕ}

theorem envelope (ha : 1200 ≤ a) (hk : K+2 ≤ 2^small a) :
    10000*env a K ≤ 2^(a-a/16) := by
  have hh := j_dom (by omega : 60 ≤ a/4)
  unfold env
  rw [← mul_assoc]
  have ht : 10000*(K+2) ≤ 2^(a/4) := by
    refine (Nat.mul_le_mul (by norm_num : 10000 ≤ (2:ℕ)^14) hk).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold small;omega)
  refine le_trans (Nat.mul_le_mul ht (by omega : a ≤ 2^(a/4))) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem env_le (ha : 1200 ≤ a) (hk : K+2 ≤ 2^small a) :
    10000*env a K ≤ 2^a := (envelope ha hk).trans
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem mass_enough (ha : 1200 ≤ a) (hk : K+2 ≤ 2^small a) :
    (2^(env a K))^6 ≤ #(S (idx a)) := by
  obtain ⟨hi,hlo,hhi⟩ := idx_bounds ha
  have h₁ := env_le ha hk
  have h₂ := j_dom (by omega : 60 ≤ a)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 400*idx a)
  refine le_trans ?_ (mass_card hi)
  refine (Nat.mul_le_mul_right _ (show 400*idx a ≤ 2^(a+10) by rw [pow_add];omega)).trans ?_
  rw [Y,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_size (ha : 1200 ≤ a) (hk : K+2 ≤ 2^small a) :
    2*lossFactor a*((2^(env a K))^11 * Y (idx a)) ≤ width a := by
  have hh := env_le ha hk
  have h₁ := (idx_bounds ha).2.2
  have h₂ := j_dom (by omega : 60 ≤ a)
  have h₃ : 128*2^(a-a/16) ≤ 2^a := by
    rw [show 128 = 2^7 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [lossFactor,Y,width,← pow_succ',← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem graph_size (ha : 1200 ≤ a) (hk : K+2 ≤ 2^small a) :
    2*lossFactor a*2^(env a K) ≤ amp a := by
  have hh := envelope ha hk
  have hm : 2 * 2^(a-a/16) ≤ 2^(a-a/32) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^(a-a/16) := by positivity
  rw [lossFactor,amp,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem costs (ha : 1200 ≤ a) (hk : K+2 ≤ 2^small a) (hm : m ≤ 2^(K*a)) :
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
theorem restrict (ha : 1200 ≤ a) (hk : K+2 ≤ 2^small a) (hh : H ≤ a)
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


variable {u : ℕ}

theorem run_le (ha : 1000000 ≤ a) (hk : K+2 ≤ 2^small a) :
    2*Scales.Y (env a K) ≤ chunk a H := by
  have he := envelope (by omega : 1200 ≤ a) hk
  have hl : 2^(a-a/16) ≤ length a := Nat.pow_le_pow_right (by decide) (by omega)
  have hh := long ha
  rw [Scales.Y,← pow_succ',chunk]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 100 * env a K + 1 ≤ length a) (Nat.le_mul_of_pos_right _ (by omega))


open Bounty.Cycle Linked Records

theorem constant_run (h : Valid q) (w : Piece q i a H K X)
    (ha : 1000000 ≤ a) (hk : K+2 ≤ 2^small a) (hu : u ∈ X)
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

theorem linked (ha : 1000000 ≤ a) (hk : K+2 ≤ 2^small a) (hh : H ≤ a)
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
      (Linked.box h L w ha hh) w.inside
    · change (s:ℤ)*Slope q (i+u) d ≠ 0
      exact mul_ne_zero (by exact_mod_cast L.pos.ne') (by exact_mod_cast hc)
    · simpa only [family,Int.natAbs_mul,Int.natAbs_natCast] using hA


open Arcs LogEst

theorem curves (h : Input) : ∀ᶠ a : ℕ in atTop, ∀ H K : ℕ,
    priceOK (K+14) (small a) → 100*(H+20) ≤ small a → Restriction a H K := by
  filter_upwards [eventually_ge_atTop (1000000:ℕ), Cutoff.small_limit.eventually prepare]
    with a ha hr
  intro H K hp hs
  have hk : K+2 ≤ 2^small a := by have := hp.min;omega
  have hh : H ≤ a := by unfold small at hs;omega
  have hm : Abundant a (H+20) (K+13) := mass_bound h ha hp (hr (K+14) (H+20) hp hs)
  exact restrict (by omega) hk hh
    (Records.thin ha hh (linked ha hk hh hm))


end

end Bounty.StrongCurves
