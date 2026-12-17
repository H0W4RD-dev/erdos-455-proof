import Rate

namespace Bounty.Budget

noncomputable section
open Classical Finset Info ConvexPrimes Bounty.Cycle Rate
variable {n p B J C : ℕ} {q : ℕ → ℕ} {s : Finset ℕ} [NeZero n]

def expense (C : ℕ) : ℝ := Real.log (((C:ℝ)+1)*(16*(160000*C))) + 1

theorem sharp_lower (h : Valid q) (s : Finset ℕ) (hs : primes s)
    {C : ℕ} (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) (hm : modulus s ≤ n) :
    (n:ℝ) * (9999/10000 * Real.log (modulus s) - expense C) ≤ cost ⊤ (states q n s) := by
  let K := 160000*C
  let g := kept q n K
  have hp : 0 < n := NeZero.pos n
  have hk : 0 < K := by unfold K; omega
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  have hP : 0 < (modulus s : ℝ) := by exact_mod_cast mod_pos hs
  have hgc : (9999/10000:ℝ) * n ≤ #g := by
    have h₁ : n ≤ #g + gap q (n+n) / K * 16 := kept_card h hk
    have h₂ := (Nat.div_mul_le_self (gap q (n+n)) K).trans hd
    have h₃ : gap q (n+n) / K * 160000 ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ hc
      rw [Nat.mul_assoc, Nat.mul_comm n]
      exact h₂
    have h₄ : 9999*n ≤ 10000 * #g := by omega
    have h₅ : (9999:ℝ)*n ≤ 10000*#g := by exact_mod_cast h₄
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
  have hexpense : expense C = Real.log L + 1 := by unfold L K expense; push_cast; rfl
  rw [hexpense]
  linarith [mul_le_mul_of_nonneg_right hgc (Real.log_natCast_nonneg (modulus s)),
    mul_le_mul_of_nonneg_right hg (Real.log_nonneg hl')]

def slack (q : ℕ → ℕ) (n C : ℕ) [NeZero n] (s : Finset ℕ) : ℝ :=
  cost ⊤ (states q n s) - n * (9999/10000 * Real.log (modulus s) - expense C)

def reserve (q : ℕ → ℕ) (n C : ℕ) [NeZero n] (s : Finset ℕ) (b : ℕ) : ℝ :=
  slack q n C s / (b * Real.log b)

def observed (q : ℕ → ℕ) (n B J : ℕ) [NeZero n] (s : Finset ℕ) : ℝ :=
  (∑ t ∈ range B, cost (states q n s) (observation q n J t)) * (1252/1000 / (B * (J:ℝ)))

theorem extend_eq (q : ℕ → ℕ) (n : ℕ) [NeZero n] (s : Finset ℕ) (p : ℕ) :
    states q n (insert p s) = states q n s ⊓ Setoid.ker (state q p) := by
  rw [states,joint,inf_insert,inf_comm]
  rfl

theorem slack_step (hs : primes s) (hp : Nat.Prime p) (hps : p ∉ s) :
    slack q n C (insert p s) - slack q n C s =
      cost (states q n s) (Setoid.ker (state q p)) - n * (9999/10000 * Real.log p) := by
  have he : modulus (insert p s) = p * modulus s := prod_insert hps
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hs' : 0 < (modulus s:ℝ) := by exact_mod_cast mod_pos hs
  rw [slack,slack,he,Nat.cast_mul,Real.log_mul hp'.ne' hs'.ne',extend_eq,
    cost_chain,top_inf_eq]
  ring

theorem reserve_antitone (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (hs : primes s) (hm : modulus s ≤ n) {b d : ℕ} (hb : 1 < b) (hbd : b ≤ d) :
    reserve q n C s d ≤ reserve q n C s b := by
  have hh : 0 ≤ slack q n C s := sub_nonneg.mpr (sharp_lower h s hs hc hd hm)
  have ht : (1:ℝ) < b := by exact_mod_cast hb
  have hl := Real.log_pos ht
  apply div_le_div_of_nonneg_left hh (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr hbd) (Real.log_le_log (by positivity)
    (Nat.cast_le.mpr hbd)) hl.le (by positivity)

theorem step (h : Valid q) (hp : Nat.Prime p) (hpn : p < n)
    (hb : 0 < B) (hj : 0 < J) (hs : primes s) (hps : p ∉ s)
    (hl : 10000 * Real.log 2 ≤ Real.log p) :
    n * (888/10000) * (p:ℝ)⁻¹ ≤
      reserve q n C s p - reserve q n C (insert p s) p +
      (observed q n B J s - observed q n B J (insert p s)) +
      1089/1000 * (fails q n B J p : ℝ) * (p:ℝ)⁻¹ := by
  have ht := (trial h hp hpn hb hj).bound toll_nonneg (states q n s)
  rw [price_sum hp, ← extend_eq] at ht
  have he :
      (∑ t ∈ range B, (cost (states q n s) (observation q n J t) -
        cost (states q n (insert p s)) (observation q n J t))) * toll p B J =
      (observed q n B J s - observed q n B J (insert p s)) * (p * Real.log p) := by
    rw [sum_sub_distrib,toll,observed,observed]
    ring
  rw [he] at ht
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hpL := Real.log_pos hp'
  have hx := slack_step (q := q) (n := n) (C := C) hs hp hps
  apply le_of_mul_le_mul_right _ (mul_pos hp0 hpL)
  rw [reserve,reserve,add_mul,add_mul,sub_mul,div_mul_cancel₀ _ (by positivity),
    div_mul_cancel₀ _ (by positivity)]
  have cancel (x : ℝ) : x * (p:ℝ)⁻¹ * (p * Real.log p) = x * Real.log p := by
    rw [mul_assoc,inv_mul_cancel_left₀ hp0.ne']
  rw [cancel,cancel]
  linarith only [ht,hx,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]

def mass (F : Finset ℕ) : ℝ := ∑ p ∈ F, (p:ℝ)⁻¹

def errors (q : ℕ → ℕ) (n B J : ℕ) (F : Finset ℕ) :=
  ∑ p ∈ F, (fails q n B J p : ℝ) * (p:ℝ)⁻¹

/-- Carry the unused lower entropy bound through a whole interval of primes.
Discounting the reserve at the next prime loses nothing in the needed direction. -/
theorem interval (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (hB : 0 < B) (hJ : 0 < J) {b d : ℕ} {F : Finset ℕ} (hdn : d < n)
    (hb : 1 < b) (hbd : b ≤ d) (hs : primes s) (hsb : ∀ p ∈ s, p ≤ b)
    (hf : ∀ p ∈ F, Nat.Prime p ∧ b < p ∧ p ≤ d ∧ 10000 * Real.log 2 ≤ Real.log p)
    (hm : modulus (s ∪ F) ≤ n) :
    n * (888/10000) * mass F ≤
      reserve q n C s b - reserve q n C (s ∪ F) d +
      (observed q n B J s - observed q n B J (s ∪ F)) +
      1089/1000 * errors q n B J F := by
  induction F using induction_on_min generalizing s b with
  | empty =>
    rw [union_empty] at hm
    simpa only [union_empty,mass,errors,sum_empty,mul_zero,sub_self,add_zero,sub_nonneg]
      using reserve_antitone h hc hd hs hm hb hbd
  | insert p F hmin ih =>
    obtain ⟨hp,hbp,hpd,hl⟩ := hf p (mem_insert_self p F)
    have hpF : p ∉ F := fun hm => (lt_irrefl p) (hmin p hm)
    have hps : p ∉ s := fun hm => (not_lt_of_ge (hsb p hm)) hbp
    have hpr : primes (insert p s) := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact hp
      · exact hs a ha
    have hur : ∀ a ∈ insert p s, a ≤ p := by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact le_rfl
      · exact (hsb a ha).trans hbp.le
    have hsf : primes (s ∪ insert p F) := by
      intro a ha
      rcases mem_union.mp ha with ha|ha
      · exact hs a ha
      · exact (hf a ha).1
    have hms := (Nat.le_of_dvd (mod_pos hsf)
      (show modulus s ∣ modulus (s ∪ insert p F) from
        prod_dvd_prod_of_subset _ _ id subset_union_left)).trans hm
    have htail := ih hp.one_lt hpd hpr hur (fun a ha =>
      ⟨(hf a (mem_insert_of_mem ha)).1, hmin a ha, (hf a (mem_insert_of_mem ha)).2.2⟩)
      (by rwa [insert_union, ← union_insert])
    rw [insert_union, ← union_insert] at htail
    have hnow := step (C := C) h hp (hpd.trans_lt hdn) hB hJ hs hps hl
    have hmono := reserve_antitone h hc hd hs hms hb hbp.le
    rw [mass,sum_insert hpF,errors,sum_insert hpF]
    unfold mass errors at htail
    linarith only [htail,hnow,hmono]

open Bands

theorem transfer (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n)
    (hB : 0 < B) (hJ : 0 < J) (s u : Finset ℕ) :
    observed q n B J s - observed q n B J u ≤
      1252/1000 * (per (tape q n) (states q n s) J - per (tape q n) (states q n u) J) +
      11*n*overhead B C / J := by
  let V := (tape q n).word J
  let D := cost (states q n s) V - cost (states q n u) V
  have h₁ (t : ℕ) (ht : t ∈ range B) :
      cost (states q n s) (observation q n J t) - cost (states q n u) (observation q n J t)
        ≤ D + 2 * ((n:ℝ)*(4*overhead B C)) :=
    (Info.transport (travels h s t) (travels h u t) V).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (record_cost h (mem_range.mp ht) hc hd)
        (by norm_num)))
  rw [observed,observed,← sub_mul, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (sum_le_sum h₁) (by positivity :
    (0:ℝ) ≤ 1252/1000 / (B*(J:ℝ)))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range,per,per,← sub_div]
  have ho : 0 ≤ overhead B C :=
    add_nonneg (Real.log_nonneg (le_add_of_nonneg_left (by positivity))) zero_le_one
  change (B:ℝ) * (D + _) * _ ≤ _ * (D / J) + _
  field_simp
  linarith only [show (0:ℝ) ≤ n * overhead B C by positivity]

theorem letters (h : Valid q) (hc : 0 < C) (hd : gap q (n+n) ≤ C*n) :
    cost ⊤ ((tape q n).word 1) ≤ (n : ℝ) * (Real.log (C+1 : ℝ)+Real.log 2+2) := by
  rw [tape_one]
  refine (cost_pair ⊤ (curv q) wrap).trans ?_
  have h₁ := cast_cost _ C hc (curv_cost h hd)
  have h₂ := cast_cost _ 1 (by decide) (wrap_cost n (by decide))
  norm_num only [Nat.cast_one,one_add_one_eq_two] at h₂
  linarith



end

end Bounty.Budget
