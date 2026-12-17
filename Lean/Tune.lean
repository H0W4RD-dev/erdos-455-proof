import WideLists

namespace Bounty.Tune

noncomputable section
open Finset Samples Bounty.Geometry Encoding
open Classical
variable {b K p Y m : ℕ}

def stake (m p : ℕ) (a : ℕ) :=
  Real.exp ((9:ℝ)*m/(2560*p) - a*Real.log (256/255))

theorem stake_avg (hp : 0 < p) (f : Fin b → ℕ) (hf : Binary f)
    (hs : 90*b*m ≤ 100*p*∑ i, f i) :
    ∑ i, stake m p (f i) ≤ b := by
  let d := (9:ℝ)*m/(2560*p)
  have he (i : Fin b) : stake m p (f i) = Real.exp d * (1 - (f i:ℝ)/256) := by
    unfold stake
    rw [Real.exp_sub]
    change Real.exp d / _ = _
    have hi := hf i
    rcases (show f i = 0 ∨ f i = 1 by omega) with h | h
    · simp [h]
    · rw [h,Nat.cast_one,one_mul,Real.exp_log (by norm_num)]
      ring
  have hd : (b:ℝ)*d ≤ (∑ i, (f i:ℝ))/256 := by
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
    (hx : 200*p*total f x < 179*K*m) :
    Real.exp (K*(m:ℝ)/(1000000*Y)) ≤ ∏ j, stake m p (f (x j)) := by
  unfold stake
  rw [← Real.exp_sum,Real.exp_le_exp,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,← sum_mul,← Nat.cast_sum]
  have ht : 200*(p:ℝ)*total f x < 179*K*(m:ℝ) := by exact_mod_cast hx
  have hz : 0 < (Y:ℝ) := by exact_mod_cast hp.trans_le hy
  have hlo : (p:ℝ) ≤ Y := by exact_mod_cast hy
  change _ ≤ _ - (total f x:ℝ)*Real.log (256/255)
  have hlog : Real.log (256/255) ≤ 1/255 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 256/255)]
  have hh := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (α := ℝ) (total f x))
  calc
    _ ≤ (K:ℝ)*m/(1000000*p) := by gcongr
    _ ≤ _ := by
      rw [le_sub_iff_add_le,← mul_div_assoc]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) p),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (Nat.cast_nonneg (α := ℝ) m)]

def risk (K m p : ℕ) (f : Fin b → ℕ) : Finset (Draw b K) :=
  {x | 200*p*total f x < 179*K*m}

theorem risk_bound (f : Fin b → ℕ) (hf : Binary f) (hp : 0 < p) (hy : p ≤ Y)
    (hs : 90*b*m ≤ 100*p*∑ i, f i) :
    (#(risk K m p f):ℝ) * Real.exp (K*(m:ℝ)/(1000000*Y)) ≤ (b:ℝ)^K := by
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

/-- Choose the same sample for every test and charge only a factor 100/99
on a separate nonnegative cost. -/
theorem sample {ι : Type} (I : Finset ι) (f : ι → Fin b → ℕ) (P : ι → ℕ)
    (m Y K : ℕ) (g : Fin b → ℕ) (hb : 0 < b) (hp : ∀ i ∈ I, 0 < P i ∧ P i ≤ Y)
    (hf : ∀ i ∈ I, Binary (f i))
    (hs : 100*(#I : ℝ) ≤ Real.exp (K*(m:ℝ)/(1000000*Y))) :
    ∃ x : Draw b K, 99*b*total g x ≤ 100*K*∑ j, g j ∧
      ∀ i ∈ I, 90*b*m ≤ 100*P i*∑ j, f i j → 179*K*m ≤ 200*P i*total (f i) x := by
  let R := {i ∈ I | 90*b*m ≤ 100*P i*∑ j, f i j}
  let bad := R.biUnion (fun i => risk K m (P i) (f i))
  let M := Real.exp (K*(m:ℝ)/(1000000*Y))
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

variable {U S F : Finset ℕ} {actual : Action} {B L d e : ℕ}

theorem packing (hbig : 99*B ≤ 100*#U) (hB : 0 < B)
    (hs : F ⊆ S) (reg : ℕ → ℕ → Prop) (ok : ℕ → ℕ → Prop)
    (hreg : 1000000 * pairs U S (fun u p => ¬reg u p) ≤ B*#S)
    (hok : 1000000 * pairs U F (fun u p => reg u p ∧ ok u p) ≤ 2*B*#S)
    (hcost : 17721 * pairs U F (fun u p => ¬ok u p) ≤ 17400*B*#F) :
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

def short (x : ℕ → Draw b K) (f : Quiz b) (m : ℕ) : Rule :=
  fun u p g => 200*p*total (f u p g) (x u) < 179*K*m

theorem drawn (F : Finset ℕ) (f : Quiz b) (actual : Action) (K m Y : ℕ)
    (hb : 0 < b) (hp : ∀ p ∈ F, 0 < p ∧ p ≤ Y)
    (hf : ∀ u, ∀ p ∈ F, ∀ g, Binary (f u p g))
    (hs : 100*(Y:ℝ)^4 ≤ Real.exp (K*(m:ℝ)/(1000000*Y))) :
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
  have hc : 100 * (#I:ℝ) ≤ Real.exp (K*(m:ℝ)/(1000000*Y)) := by
    apply le_trans _ hs
    exact_mod_cast Nat.mul_le_mul_left 100 hsize
  choose x hx ha using fun u =>
    sample I (fun i => f u i.1 i.2) Sigma.fst m Y K (charge F f actual u) hb hpc (hfc u) hc
  refine ⟨x,hx,fun u p h g hz => ?_⟩
  exact lt_of_not_ge fun he => not_le_of_gt hz
    (ha u ⟨p,g⟩ (mem_sigma.mpr ⟨h,all_options p (hp p h).1 g⟩) he)

theorem empirical_cost (x : ℕ → Draw b K) (f : Quiz b)
    (hb : 0 < b) (hk : 0 < K) (hm : 0 < m)
    (hg : 100*(∑ u ∈ U, ∑ i, charge F f actual u i) ≤ 87*B*b*m*#F)
    (hx : ∀ u, 99*b*total (charge F f actual u) (x u) ≤ 100*K*∑ i, charge F f actual u i) :
    17721 * pairs U F (fun u p => ¬short x f m u p (actual p u)) ≤ 17400*B*#F := by
  have hle (u : ℕ) : 179*K*m * (∑ p ∈ F, if ¬short x f m u p (actual p u) then 1 else 0) ≤
      200 * total (charge F f actual u) (x u) := by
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
  linarith only [Nat.mul_le_mul_left (99*b) h₁,h₂,Nat.mul_le_mul_left (200*K) hg]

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
    (hsample : 100*(Y:ℝ)^4 ≤ Real.exp (K*(m:ℝ)/(1000000*Y)))
    (hg : 100*(∑ u ∈ U, ∑ i, charge F f actual u i) ≤ 87*B*b*m*#F)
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

open ConvexPrimes Bands Paths
variable {q : ℕ → ℕ} {J i H : ℕ}

def weak (q : ℕ → ℕ) (p B J : ℕ) {n : ℕ} (i : Fin n) :=
  {z ∈ pool p | ¬ (i.val+B+J ≤ n ∧ 87*B*J ≤ 100*p*trials q p B J (Cycle.index i) z)}

def FewHits (q : ℕ → ℕ) (B J p : ℕ) {n : ℕ} (i : Fin n) : Prop :=
  (1 : ℝ) + #(weak q p B J i) ≤ (p : ℝ) ^ (911/1000 : ℝ)

def Missed (q : ℕ → ℕ) (i B J p : ℕ) (l : Pt (ZMod p)) : Prop :=
  ∃ z ∈ pool p, residue p z = l ∧ 100*p*trials q p B J i z < 87*B*J

theorem one_miss [Fact p.Prime] (h : Valid q) (hj : J < p) (hj' : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    {l : Pt (ZMod p)} (hd : Missed q i B J p l)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    100*p*(∑ u ∈ U, if Protected q i p J H M l (u+r.val) then 1 else 0) ≤ 87*B := by
  obtain ⟨z,_,rfl,hz⟩ := hd
  rw [← card_filter]
  apply Nat.le_of_mul_le_mul_right _ hj'
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (protected_count h hj hm U hu r)).trans hz.le

theorem group_cost (h : Valid q) (hp : p.Prime) (hj : J < p) (hj' : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    (A : Family) (hd : ∀ l ∈ A p, Missed q i B J p l)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) (r : Fin b) :
    100 * (∑ u ∈ U, p * query q i b J H M A u p (move q i p u) r) ≤ 87*B * #(A p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← mul_sum,← mul_assoc]
  refine (Nat.mul_le_mul_left _ (sum_le_sum fun u (_hu : u ∈ U) => query_on h M A u r)).trans ?_
  rw [sum_comm,mul_sum,mul_comm (87*B),← smul_eq_mul (#(A p)) (87*B),← sum_const]
  exact sum_le_sum fun l hl => one_miss h hj hj' hm (hd l hl) U hu r

theorem total_cost (h : Valid q) {F : Finset ℕ} {m : ℕ}
    (hp : ∀ p ∈ F, p.Prime ∧ J < p) (hj : 0 < J)
    {M : ℕ → Prop} (hm : ∀ t, M t → Calm q (i+t) H J)
    (A : Family) (hd : ∀ p ∈ F, ∀ l ∈ A p, Missed q i B J p l) (ha : ∀ p ∈ F, #(A p) = m)
    (U : Finset ℕ) (hu : ∀ u ∈ U, J ≤ u ∧ u+b ≤ B) :
    100*(∑ u ∈ U, ∑ r, charge F (query q i b J H M A) (move q i) u r) ≤ 87*B*b*m*#F := by
  unfold charge
  rw [sum_comm,mul_sum]
  have hh (r : Fin b) :
      100*(∑ u ∈ U, ∑ p ∈ F, p * query q i b J H M A u p (move q i p u) r) ≤ #F*(87*B*m) := by
    rw [sum_comm,mul_sum,← smul_eq_mul,← sum_const]
    refine sum_le_sum fun p h' => ?_
    exact (group_cost h (hp p h').1 (hp p h').2 hj hm A (hd p h') U hu r).trans_eq
      (by rw [ha p h'])
  refine (sum_le_sum (fun r _ => hh r)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  ring

theorem query_encodable (h : Valid q) {U F : Finset ℕ} {K L m : ℕ}
    (M : ℕ → Prop) (A : Family) (hu : ∀ u ∈ U, Calm q (i+u) H b)
    (hl : 1000000*(lengthBound b H)^K ≤ L) :
    Encodable U F (query q i b J H M A) m K L := by
  refine encodable_of_table (table b H) (item q i b M) _
    (fun u hh r => item_mem h u M r (hu u hh))
    (fun u _ v _ r t he p _ g => item_determines he p J H A g) ?_
  simpa only [table,card_product,card_univ,card_range,Fintype.card_fin,Fintype.card_bool,
    lengthBound] using hl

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
  light : ∀ p ∈ P.band, 1+(100*(P.r:ℝ)) ≤ (p:ℝ)^(911/1000:ℝ)
  sample : 100*(P.Y:ℝ)^4 ≤ Real.exp (P.K*(100*P.r:ℝ)/(1000000*P.Y))
  coding : 1000000 * (lengthBound P.b H)^P.K ≤ P.L
theorem missed_few (h : Valid q) {P : Plan} (ok : Ready P H) (dis : Dispersed q i H P)
    {F : Finset ℕ} (hs : F ⊆ P.band) (A : Family)
    (ha : ∀ p ∈ F, #(A p) = 100*P.r) (hd : ∀ p ∈ F, ∀ l ∈ A p, Missed q i P.B P.J p l) :
    1000 * #F ≤ #P.band := by
  obtain ⟨U,M,hu,hbig,hU,hc,hm,hreg,hsp⟩ := dis
  have hp (p : ℕ) (h' : p ∈ F) := ok.numbers p (hs h')
  have hr : 0 < 100*P.r := Nat.mul_pos (by decide) ok.posr
  have hx : 100*(P.Y:ℝ)^4 ≤ Real.exp (P.K*((↑(100*P.r)):ℝ)/(1000000*P.Y)) := by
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
    1000 * #{p ∈ P.band | ¬ FewHits q P.B P.J p i} ≤ #P.band := by
  let F := {p ∈ P.band | ¬ FewHits q P.B P.J p i}
  let o := Bounty.Cycle.index i
  have hex (p : ℕ) (hp : p ∈ F) : ∃ a : Finset (Pt (ZMod p)),
      #a = 100*P.r ∧ ∀ l ∈ a, Missed q o P.B P.J p l := by
    · obtain ⟨hp',hf⟩ := mem_filter.mp hp
      have hne : 100*P.r ≤ #(weak q p P.B P.J i) := by
        by_contra! hlt
        apply hf
        unfold FewHits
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


open Intervals Wide Sizes Scales
variable {C j : ℕ}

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

theorem prepared (g : Group j F) (hC : limit C ≤ j) :
    Ready (test j F) (limit C) := by
  have hj : 1200 ≤ j := by have := g.large; omega
  exact ⟨B_pos j,by change 0 < b j; unfold b; positivity,J_pos j,
    by change 0 < Sizes.trials j; unfold Sizes.trials; positivity,
    by change 0 < r j; unfold r; positivity,
    by change 0 < R j; unfold R; positivity,
    by change 0 < L j; unfold L; positivity,
    fun _ hp => numbers_ g hp,ratio_large hj,fun _ hp => overlap_ hj (g.sub hp),
    fun _ hp => (slots_ g hC hp).1,fun _ hp => (slots_ g hC hp).2,
    fun _ hp => root_limit hj (g.sub hp),adequate g,code hj hC⟩

open PlaneLists Bounty.Cycle
variable {n : ℕ}

theorem fail_count (h : Valid q) (hc : 0 < C) (hcj : C ≤ j) (hC : limit C ≤ j)
    (ht : 12000 ≤ j) (hk : 0 < K) (hk' : K+1 ≤ 2^j)
    (hr : Restriction (j/10) (limit C) (exponent K))
    (hr' : Restriction (10*j) (limit C) (exponent K))
    (hn : start j ≤ n) (hu : n ≤ 2^((Scales.Y j)^K))
    (hf : q 0 ≤ n^3) (hd : gap q (n+n) ≤ C*n)
    (a : Fin n) (ha : ¬ BadOrigin q (Scales.B j) C a) :
    10^10*j*#{p ∈ band j | ¬ FewHits q (Scales.B j) (Scales.J j) p a} < Scales.Y j := by
  let T := {p ∈ band j | ¬ FewHits q (Scales.B j) (Scales.J j) p a}
  change 10^10*j*#T < Scales.Y j
  by_contra! hl
  have g : Group j T := ⟨ht, filter_subset _ _,hl⟩
  have hj : 1200 ≤ j := by omega
  have hb := (sizes hj).1
  obtain ⟨ha',hs⟩ := not_not.mp ha
  have hw : Window j K C n (index a) q :=
    ⟨hn,hu,hf,hd,Nat.le_add_right _ _,by unfold index; omega,hs⟩
  have hm := from_bounds h hc (prepared g hC) hb hs
    (small_scale g h hw hj hcj hC hr) (big_scale g h hw hj hcj hk hk' hC hr')
  have hh := local_count h (prepared g hC) a (by change a.val+Scales.B j+Scales.J j ≤ n;omega) hm
  change 1000*#{p ∈ T | ¬ FewHits q (Scales.B j) (Scales.J j) p a} ≤ #T at hh
  have he : {p ∈ T | ¬ FewHits q (Scales.B j) (Scales.J j) p a} = T :=
    filter_true_of_mem (fun _ hp => (mem_filter.mp hp).2)
  rw [he] at hh
  have ht' : #T = 0 := by omega
  rw [ht',mul_zero] at hl
  exact (not_lt_of_ge hl) (by unfold Scales.Y;positivity)


end

end Bounty.Tune
