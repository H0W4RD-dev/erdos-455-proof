import SharpCurves

namespace Bounty.Wide

noncomputable section
open Finset Filter ConvexPrimes Bounty.Cycle Scales Paths Intervals Sizes Encoding
  Collisions IntegralDet RankTest PlaneLists
open Classical
variable {q : ℕ → ℕ} {a i o j H K n C : ℕ} {A : ∀ p, Finset (Cell p)} {F : Finset ℕ}

def lo (j : ℕ) := Y j / 64
def band (j : ℕ) := (Ioc (lo j) (lo (j+1))).filter Nat.Prime

theorem mem {p : ℕ} : p ∈ band j ↔ p.Prime ∧ p ≤ lo (j+1) ∧ lo j < p := by
  simp only [band, mem_filter,mem_Ioc]
  tauto

theorem sub (j : ℕ) : S j ⊆ band j := by
  intro p hp
  obtain ⟨h,hu,hl⟩ := (S_iff _ _).mp hp
  refine mem.mpr ⟨h,?_,hl⟩
  have he : Y (j+1) = Y j * 2^100 := by rw [Y,Y,mul_add,mul_one,pow_add]
  rw [lo,he]
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.mul_le_mul hu (by norm_num))

def cap (j : ℕ) := 2^(100*j+100)

theorem cap_eq (j : ℕ) : cap j = Y (j+1) := by rw [cap,Y,mul_add,mul_one]

def slopesLimit (j : ℕ) := 100*2^(89*j+100)
def pointsLimit (j : ℕ) := 200*2^(179*j+100)

def test (j : ℕ) (F : Finset ℕ) : Plan :=
  ⟨F,cap j,B j,b j,J j,trials j,r j,W j,R j,L j,slopesLimit j,pointsLimit j⟩

structure Group (j : ℕ) (F : Finset ℕ) : Prop where
  large : 12000 ≤ j
  sub : F ⊆ band j
  enough : Y j ≤ 10^10*j*#F

theorem Group.primes (g : Group j F) : primes F :=
  fun _ hp => (mem.mp (g.sub hp)).1

theorem Group.high (g : Group j F) {p : ℕ} (hp : p ∈ F) : p ≤ cap j := by
  rw [cap_eq]
  exact (mem.mp (g.sub hp)).2.1.trans (Nat.div_le_self _ _)


theorem allowance_primes (g : Group j F) :
    2*(10^9)^2*slopesLimit j*(2*D j) ≤ #F := by
  have hj : 1200 ≤ j := by have := g.large;omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^10*j)
  refine le_trans ?_ (g.enough)
  have hg := grows hj
  calc
    _ ≤ 2^115*2^(j/20)*2^(89*j+100)*2^(10*j) := by
      unfold slopesLimit D
      have hx : (10^10*(2*(10^9)^2*100*2):ℕ) ≤ 2^115 := by norm_num
      have hz := Nat.mul_le_mul_right (2^(89*j+100)*2^(10*j)) (Nat.mul_le_mul hx
        (show j ≤ 2^(j/20) by omega))
      linarith only [hz]
    _ ≤ _ := by
      rw [Y,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem space (hj : 1200 ≤ j) (hk : K+1 ≤ 2^j) :
    L j*(2*(10^9)^2*slopesLimit j*runSize j K) ≤ B j := by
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
    _ ≤ L j*(2^80 * 2^(89*j+100)*2^(100*j*(K+1))) := by
      apply Nat.mul_le_mul_left
      rw [slopesLimit,runSize,Y,← mul_assoc 100 j]
      have hx : (2*(10^9)^2*100*2:ℕ) ≤ 2^80 := by norm_num
      linarith only [Nat.mul_le_mul_right (2^(89*j+100)*2^(100*j*(K+1))) hx]
    _ ≤ _ := by
      rw [L,B,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem slope_lists (g : Group j F) (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hk : 0 < K) (hk' : K+1 ≤ 2^j) (hc : C ≤ j)
    {X : Finset ℕ} (hx : ∀ u ∈ X, u < B j) (hlarge : B j ≤ L j * #X)
    (A : ∀ p : ℕ, Finset (ZMod p)) (ha : ∀ p ∈ F, #(A p) ≤ slopesLimit j) :
    10^9*pairs X F (fun u p => (Slope q o u:ZMod p) ∈ A p) ≤ #X*#F := by
  have hv : 4000*C ≤ B j := by
    have hh : 10000*j ≤ D j := (grows hj).trans
      (Nat.pow_le_pow_right (by decide) (by omega : j/20 ≤ 10*j))
    exact le_trans (by omega : 4000*C ≤ D j) Nat.lt_two_pow_self.le
  have hs : 2*(10^9)^2*slopesLimit j*runSize j K ≤ #X :=
    Nat.le_of_mul_le_mul_left ((space hj hk').trans hlarge) (by unfold L; positivity)
  refine linear_sieve (f := Slope q o) g.primes ?_ ?_ (allowance_primes g) hs A ha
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

theorem big_cut (g : Group j F) (a : ℕ) :
    2*(2*10^9)*(2+2*heightBits a)*Y j ≤ cut a j * #F := by
  have hj : 1200 ≤ j := by have := g.large;omega
  have hg := grows hj
  have hx : 10^24*j ≤ 2^(j/4) := by
    calc
      _ ≤ 2^80*2^(j/20) := Nat.mul_le_mul (by norm_num) (by omega)
      _ ≤ _ := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^a := by positivity
  have hl : 2*(2*10^9)*(2+2*heightBits a)*(10^10*j) ≤ cut a j := by
    rw [heightBits,cut,pow_add]
    have hh := Nat.mul_le_mul_left (2^a) hx
    linarith only [hh,Nat.mul_le_mul_left j hp]
  refine le_trans (Nat.mul_le_mul_left _ g.enough) ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hl

theorem small_lists (g : Group j F) (ha : ∀ p ∈ F, #(A p)*W j ≤ p^2) :
    Fit (Y j) (heightBits (j/10)) (cut (j/10) j) (2*10^9) F A := by
  have hj := g.large
  refine ⟨by unfold Y; positivity,by unfold cut; positivity,g.primes,big_cut g _,?_⟩
  intro p hp
  have hh : 2*(2*10^9)*(cut (j/10) j)^2*2^200 ≤ W j := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 2*(2*10^9) ≤ 2^32 by norm_num))).trans ?_
    rw [cut,W,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcap : cap j ^ 2 = (Y j)^2*2^200 := by
    rw [cap,Y,← pow_mul,← pow_mul,← pow_add]
    congr 1
    omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^200)
  refine le_trans ?_ ((ha _ hp).trans ((Nat.pow_le_pow_left (g.high hp) 2).trans_eq hcap))
  rw [mul_comm (2*(2*10^9)),mul_assoc, mul_assoc]
  simpa only [mul_assoc] using Nat.mul_le_mul_left (#(A p)) hh

theorem big_lists (g : Group j F) (ha : ∀ p ∈ F, #(A p) ≤ pointsLimit j) :
    Fit (Y j) (heightBits (10*j)) (cut (10*j) j) (2*10^9) (F) A := by
  have hj := g.large
  refine ⟨by unfold Y; positivity,by unfold cut; positivity,g.primes,
    big_cut g _,?_⟩
  intro p hp
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ha p hp))).trans ?_
  rw [pointsLimit,← mul_assoc (2*(2*10^9)) 200,mul_assoc]
  refine (Nat.mul_le_mul_right _ (show 2*(2*10^9)*200 ≤ 2^40 by norm_num)).trans ?_
  rw [cut,Y,← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem small_scale (g : Group j F) (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (j/10) (limit C) (exponent K)) :
    Short q o C (test j F) := by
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
  exact sieve' (small_lists (A := A) g ha) U x y (fun t ht => (hh t ht).1)
    (fun t ht => (hh t ht).2) hl hs

theorem point_lists (g : Group j F) (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (10*j) (limit C) (exponent K))
    {X : Finset ℕ} (hx : X ⊆ centers q o C (test j F)) (hl : B j ≤ L j*#X)
    (ha : ∀ p ∈ F, #(A p) ≤ pointsLimit j) :
    10^9*pairs X F (fun u p => point q o p u ∈ A p) ≤ #X*#F := by
  have hp := long_piece h hw hj hc hx
  have hp' : Piece q o (10*j) (limit C) (exponent K) (X.image id) := by
    rw [image_id]
    exact hp
  have hs := sparse_image h hp' hj (by omega) hr Function.injective_id (#X) (L j)
    (by unfold L;positivity) hl (large_factor hj)
  have hh := fun t (ht : t ∈ X) =>
    bit_bounds h hp (hH.trans (width_ge hj (by omega))) ht
  rw [pairs_rows]
  convert sieve (big_lists g ha) X id (Height q o) (fun t ht => (hh t ht).1)
    (fun t ht => (hh t ht).2) le_rfl hs using 1
  congr 1
  refine sum_congr rfl fun t _ => ?_
  unfold freq
  congr 2
theorem big_scale (g : Group j F) (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hk : 0 < K) (hk' : K+1 ≤ 2^j) (hH : limit C ≤ j)
    (hr : Restriction (10*j) (limit C) (exponent K)) :
    Long q o C (test j F) := by
  intro X hx hl D A ha
  have hv := slope_lists g h hw hj hk hk' hc (X := X)
    (fun _ hu => mem_range.mp (mem_filter.mp (hx hu)).1) hl D (fun p hp => (ha p hp).1)
  have hp := point_lists (A := A) g h hw hj hc hH hr hx hl (fun p hh => (ha p hh).2)
  exact union_bound hv hp


variable {p : ℕ}

theorem overlap_ (hj : 1200 ≤ j) (hp : p ∈ band j) : 100*(100*r j)*W j ≤ p := by
  have hz : Y j/64 < p := (mem.mp hp).2.2
  have he : 2^20 * r j * W j ≤ Y j := by
    rw [r,W,Y,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 64*(100*(100*r j)*W j) ≤ Y j :=
    le_trans (by linarith [Nat.zero_le (r j*W j)]) he
  omega

theorem numbers_ (g : Group j F) (hp : p ∈ F) :
    p.Prime ∧ J j < p ∧ p ≤ cap j := by
  have hj : 1200 ≤ j := by have := g.large;omega
  have h₁ : J j ≤ r j := Nat.pow_le_pow_right (by decide) (by omega : 11*j ≤ 91*j)
  have hu : 100*(100*r j) ≤ p :=
    (Nat.le_mul_of_pos_right _ (by unfold W; positivity)).trans (overlap_ hj (g.sub hp))
  have h₀ := J_pos j
  exact ⟨g.primes _ hp,by omega,g.high hp⟩

theorem slots_ (g : Group j F) (hC : limit C ≤ j) (hp : p ∈ F) :
    100*r j*(p*(10000*W j+100*(J j*(limit C*J j^2+1)))) ≤ slopesLimit j*R j ∧
    2*R j*(100*r j*(p*(10000*W j+100*(J j*(limit C*J j^2+1))))) ≤ pointsLimit j*(r j)^2 := by
  have hj : 1200 ≤ j := by have := g.large;omega
  have hs := Nat.mul_le_mul_left (100*r j)
    (Nat.mul_le_mul (numbers_ g hp).2.2 (volume hj hC))
  have hh : 100*r j*(cap j * 2^(34*j)) = 100*2^(225*j+100) := by
    rw [r,cap,Nat.mul_assoc,← pow_add,← pow_add]
    congr 2
    omega
  rw [hh] at hs
  constructor
  · refine hs.trans ?_
    rw [slopesLimit,R,Nat.mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · refine (Nat.mul_le_mul_left _ hs).trans ?_
    rw [pointsLimit,r,R,mul_mul_mul_comm,← pow_add,← pow_mul,Nat.mul_assoc 200,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem root_limit (hj : 1200 ≤ j) (hp : p ∈ band j) :
    1+(100*(r j:ℝ)) ≤ (p:ℝ)^(911/1000:ℝ) := by
  have hh : 2^(100*j-6) ≤ p := by
    have he : 64 * 2^(100*j-6) = Y j := by
      rw [show (64:ℕ) = 2^6 by norm_num,← pow_add,Y]
      congr 1
      omega
    have : Y j / 64 < p := (mem.mp hp).2.2
    omega
  have hu : 1 + 100*r j ≤ 2^(91*j+7) := by
    have h₁ : 0 < r j := by unfold r; positivity
    rw [pow_add,← r]
    omega
  calc
    _ ≤ (2:ℝ)^(91*j+7) := by exact_mod_cast hu
    _ ≤ ((2:ℝ)^(100*j-6))^(911/1000:ℝ) := by
      rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub (by omega : 6 ≤ 100*j)]
      push_cast
      have hj' : (1200:ℝ) ≤ j := by exact_mod_cast hj
      linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh) (by norm_num)


theorem adequate (g : Group j F) :
    100*(cap j:ℝ)^4 ≤ Real.exp ((trials j:ℝ)*(100*r j)/(1000000*cap j)) := by
  have hj := g.large
  have hy : 1200 ≤ j := by omega
  have hh : trials j * r j = 2^(j/20-100)*cap j := by
    rw [trials,r,cap,← pow_add,← pow_add]
    congr 1
    omega
  have hpow : 100000000*j ≤ 2^(j/20-100) := by
    have h₁ := grows (by omega : 1200 ≤ j/2)
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 15+j/2/20 ≤ j/20-100))
    rw [pow_add]
    omega
  have hlo : 100000000*(j:ℝ)*(cap j:ℝ) ≤ trials j * (r j:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (cap j) hpow).trans_eq hh.symm
  have hY : (0:ℝ) < cap j := by rw [cap_eq];exact_mod_cast (Y_pos (j+1) (by omega)).trans' (by decide : 0 < 1)
  have hlog : Real.log (cap j) ≤ 100*((j:ℝ)+1) := by
    rw [cap_eq]
    have hu := Y_log_le (j+1)
    push_cast at hu
    exact hu
  generalize (cap j : ℝ) = z at hY hlo hlog ⊢
  have hj' : (1200:ℝ) ≤ j := by exact_mod_cast hy
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  norm_num
  apply le_trans (b := 500*(j:ℝ))
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hY.le]


end

end Bounty.Wide
