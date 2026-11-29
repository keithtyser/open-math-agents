import EvenComponentBudget
import BinaryIndexBudget

/-!
# Five-charge on the prime-index halves

For a unitary-perfect number with 5 as the sole repeated odd prime, assume
its exponent e exceeds 2 and is 2 modulo 4. Write m for the number of
distinct primes dividing half the exponent of 2, and s for the shifted
five-adic contribution in its binary forest. Then (2m)^(2m) < 5^(s+m).

The two imported modules come unchanged from kaleidoKurt's research team,
commit 5d2749d54cfcb5b3ccac428993dadb0760e960d1, under research/erdos1052-five-classification.
They provide TwoSeed.split, the binary mass cap, and the exclusion of pure
halves. Four private arithmetic helpers from BinaryIndexBudget are copied
below. The small-index lemma is shared with the localized charge-bound proof.
The proof here allocates all prime-index halves at once, bounds their summed
mass errors, and applies the arithmetic–geometric mean inequality.

[Upstream sources](https://github.com/kaleidoKurt/open-math-agents/tree/5d2749d54cfcb5b3ccac428993dadb0760e960d1/research/erdos1052-five-classification)
-/


namespace OMA.EvenFiveGrowth

/-- An odd power of five and a positive power of two differ by at least one. -/
private theorem separation {h t : ℕ} (hh : 0 < h) :
    (1 : ℚ) / 2^h ≤ |(5:ℚ)^t/2^h-1| := by
  have odd5 : Odd ((5:ℕ)^t) := (by decide : Odd (5:ℕ)).pow
  have even2 : Even ((2:ℕ)^h) := (even_two.pow_of_ne_zero hh.ne')
  have ne : (5:ℕ)^t ≠ 2^h := by
    obtain ⟨a, ha⟩ := odd5
    obtain ⟨b, hb⟩ := even2
    omega
  have denom : 0 < (2:ℚ)^h := by positivity
  rw [div_sub_one (by positivity : (2:ℚ)^h ≠ 0), abs_div, abs_of_pos denom]
  apply div_le_div_of_nonneg_right _ denom.le
  rcases lt_or_gt_of_ne ne with l | g
  · have h : (5:ℚ)^t+1 ≤ 2^h := by exact_mod_cast (show (5:ℕ)^t+1 ≤ 2^h by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : (2:ℚ)^h+1 ≤ 5^t := by exact_mod_cast (show (2:ℕ)^h+1 ≤ 5^t by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- A positive five-charge forces a gap from a dyadic rational. -/
theorem charge_gap {A f : ℚ} {q i t : ℕ}
    (hA : 1 ≤ A) (cap : A ≤ 13/8) (lo : 31/32 ≤ f) (hi : f ≤ 17/16)
    (ht : 0 < t) (balance : A*f*2^q=2^i*5^t) :
    (1:ℚ)/5^t ≤ (32/31)*((A-1)+(13/8)*|f-1|) := by
  have hp : 0 < A := by linarith
  have fp : 0 < f := by linarith
  have prodlo : 31/32 ≤ A*f :=
    le_trans lo (by nlinarith [mul_nonneg (sub_nonneg.mpr hA) fp.le])
  have produp : A*f < 2 := by
    have u := mul_le_mul cap hi fp.le (by norm_num : (0:ℚ) ≤ 13/8)
    linarith
  have il : i < q := by
    by_contra! le
    have hl := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) le
    have tl : (5:ℚ) ≤ 5^t := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 5) ht : (5:ℚ)^1 ≤ 5^t)
    have lower := mul_le_mul hl tl (by norm_num : (0:ℚ) ≤ 5) (by positivity)
    nlinarith [mul_pos (sub_pos.mpr produp) (by positivity : 0 < (2:ℚ)^q)]
  obtain ⟨h, heq⟩ := Nat.exists_eq_add_of_le il.le
  have hpos : 0 < h := by omega
  have eqn : A*f = (5:ℚ)^t/2^h := by
    apply (eq_div_iff (by positivity : (2:ℚ)^h≠0)).mpr
    rw [heq, pow_add] at balance
    exact mul_left_cancel₀ (by positivity : (2:ℚ)^i≠0) (by linarith only [balance])
  have sg := separation (t:=t) hpos
  rw [←eqn] at sg
  have equ : A*f*((1:ℚ)/5^t) = 1/2^h := by
    rw [eqn]
    field_simp
  have low := mul_le_mul_of_nonneg_right prodlo (by positivity : 0≤(1:ℚ)/5^t)
  rw [equ] at low
  have tri : |A*f-1| ≤ (A-1)+(13/8)*|f-1| := by
    rw [show A*f-1=(A-1)+A*(f-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hA), abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_right cap (abs_nonneg (f-1))]
  linarith

private theorem excess_le_product {ι : Type*} (S : Finset ι) (A : ι → ℚ)
    (one : ∀ i ∈ S, 1 ≤ A i) :
    1 + ∑ i ∈ S, (A i-1) ≤ ∏ i ∈ S, A i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T ht ih =>
    have ai := one i (Finset.mem_insert_self _ _)
    have ot := fun j (hj : j∈T) => one j (Finset.mem_insert_of_mem hj)
    have prod := Finset.one_le_prod ot
    rw [Finset.sum_insert ht, Finset.prod_insert ht]
    linarith [ih ot, mul_nonneg (sub_nonneg.mpr ai) (sub_nonneg.mpr prod)]

/-- Bound the reciprocal five-powers for disjoint halves. Each full half
has normalized size f, ordinary mass A and adjusted five-charge t. -/
theorem sum_five_inverse {ι : Type*} (S : Finset ι) (A f : ι → ℚ) (q i t : ι → ℕ)
    (one : ∀ j∈S, 1 ≤ A j) (cap : ∏ j∈S, A j ≤ 13/8)
    (lo : ∀ j∈S, 31/32 ≤ f j) (hi : ∀ j∈S, f j ≤ 17/16)
    (ht : ∀ j∈S, 0 < t j)
    (balance : ∀ j∈S, A j*f j*2^(q j)=2^(i j)*5^(t j))
    (error : ∑ j∈S, |f j-1| ≤ 1/8) :
    ∑ j∈S, (1:ℚ)/5^(t j) ≤ 53/62 := by
  classical
  have excess := excess_le_product S A one
  have individual (j : ι) (hj : j∈S) : A j ≤ 13/8 := by
    have sub := Finset.prod_le_prod_of_subset_of_one_le
      (f:=A) (Finset.singleton_subset_iff.mpr hj)
      (fun b hb => le_trans zero_le_one <| one b <| (Finset.mem_singleton.mp hb) ▸ hj)
      (fun b hb _ => one b hb)
    simpa using (sub.trans cap)
  have sum := Finset.sum_le_sum (fun j hj =>
    charge_gap (one j hj) (individual j hj) (lo j hj) (hi j hj) (ht j hj) (balance j hj))
  rw [←Finset.mul_sum, Finset.sum_add_distrib, ←Finset.mul_sum] at sum
  linarith

end OMA.EvenFiveGrowth

namespace OMA.EvenFiveGrowth

/-- The full Sophie Germain half divided by 2^(2k+1). -/
def normalizedHalf (k : ℕ) (plus : Bool) : ℚ :=
  1 + (if plus then 1 else -1) / (2:ℚ)^k + 1/(2*((2:ℚ)^k)^2)

theorem full_half_ratio (k : ℕ) (plus : Bool) :
    (if plus then 1+2^(k+1)*(2^k+1) else 1+2^(k+1)*(2^k-1) : ℕ) =
      normalizedHalf k plus * (2:ℚ)^(2*k+1) := by
  have one : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have power : (2:ℚ)^(2*k+1) = 2*((2:ℚ)^k)^2 := by
    rw [pow_succ, Nat.mul_comm 2 k, pow_mul]; ring
  cases plus <;> simp only [Bool.false_eq_true, if_false, if_true, normalizedHalf,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sub one, pow_succ, power]
  all_goals field_simp; ring

private theorem inv_bound {k : ℕ} (large : 5 ≤ k) :
    0 < (1:ℚ)/2^k ∧ (1:ℚ)/2^k ≤ 1/32 := by
  constructor
  · positivity
  · have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) large
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num at h
    linarith

theorem normalized_bounds {k : ℕ} (h : 5 ≤ k) (b : Bool) :
    31/32 ≤ normalizedHalf k b ∧ normalizedHalf k b ≤ 17/16 := by
  obtain ⟨xp, xl⟩ := inv_bound h
  have halfsq : (1:ℚ)/(2*((2:ℚ)^k)^2) = (1/2)*((1:ℚ)/2^k)^2 := by
    field_simp
  have prod := mul_nonneg (sub_nonneg.mpr xl) xp.le
  cases b <;> simp only [normalizedHalf, Bool.false_eq_true, if_false, if_true, halfsq, neg_div]
  all_goals constructor <;> nlinarith only [xp, xl, prod, sq_nonneg ((1:ℚ)/2^k)]

theorem paired_error (k : ℕ) :
    |normalizedHalf k false-1| + |normalizedHalf k true-1| = 2*(1/2:ℚ)^k := by
  let x : ℚ := (1:ℚ)/2^k
  have xp : 0 < x := by dsimp [x]; positivity
  have x1 : x ≤ 1 := by
    dsimp [x]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1:ℚ)≤2))
  have lo : normalizedHalf k false - 1 = -x+x^2/2 := by
    simp [normalizedHalf,x]; field_simp; ring
  have hi : normalizedHalf k true - 1 = x+x^2/2 := by
    simp [normalizedHalf,x]; field_simp; ring
  rw [lo,hi,abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr x1) xp.le]),
    abs_of_nonneg (by positivity), show (1/2:ℚ)^k = x by dsimp [x]; rw [div_pow,one_pow]]
  change -(-x+x^2/2)+(x+x^2/2)=2*x
  ring

theorem total_error (K : Finset ℕ) (large : ∀ k∈K,5≤k) :
    ∑ k∈K, (|normalizedHalf k false-1|+|normalizedHalf k true-1|) ≤ 1/8 := by
  simp_rw [paired_error]
  rw [← Finset.mul_sum]
  let n := K.sup id + 6
  have hr : K ⊆ Finset.Ico 5 n := by
    intro k hk
    have h : k ≤ K.sup id := Finset.le_sup (f:=id) hk
    exact Finset.mem_Ico.mpr ⟨large k hk, by dsimp [n]; omega⟩
  have inc := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) hr
    (fun k _ _ => by positivity)
  rw [geom_sum_Ico' (by norm_num : (1/2:ℚ) ≠ 1) (show 5 ≤ n by dsimp [n];omega)] at inc
  have pos : 0 ≤ (1/2:ℚ)^n := by positivity
  norm_num at inc
  linarith

theorem total_error_product (K : Finset ℕ) (large : ∀ k∈K,5≤k) :
    ∑ j ∈ K ×ˢ (Finset.univ : Finset Bool), |normalizedHalf j.1 j.2 - 1| ≤ 1/8 := by
  rw [Finset.sum_product]
  simpa only [Fintype.sum_bool, add_comm] using total_error K large

end OMA.EvenFiveGrowth

namespace OMA.EvenFiveGrowth

theorem packing_bound {ι : Type*} (S : Finset ι) (t : ι → ℕ) (hS : S.Nonempty)
    (h : (∑ i ∈ S, (1 : ℚ) / 5 ^ t i) < 1) :
    S.card ^ S.card < 5 ^ (∑ i ∈ S, t i) := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hreal : (∑ i ∈ S, (1 : ℝ) / 5 ^ t i) < 1 := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one]
      using (Rat.cast_lt (K := ℝ)).mpr h
  have hscaled : (∑ i ∈ S, (S.card : ℝ) / 5 ^ t i) < S.card := by
    simpa only [Finset.mul_sum, mul_one_div, mul_one] using
      mul_lt_mul_of_pos_left hreal hc
  have hlog : (∑ i ∈ S, (Real.log S.card - (t i : ℝ) * Real.log 5)) ≤
      ∑ i ∈ S, ((S.card : ℝ) / 5 ^ t i - 1) := by
    apply Finset.sum_le_sum
    intro i _
    have hpos : (0 : ℝ) < 5 ^ t i := by positivity
    simpa only [Real.log_div hc.ne' hpos.ne', Real.log_pow] using
      Real.log_le_sub_one_of_pos (div_pos hc hpos)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_mul, ← Nat.cast_sum] at hlog
  have hpow : (S.card : ℝ) ^ S.card < (5 : ℝ) ^ (∑ i ∈ S, t i) := by
    apply (Real.log_lt_log_iff (pow_pos hc _) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    linarith
  exact_mod_cast hpow

theorem packing_bound_of_card_eq_twice {ι : Type*} (S : Finset ι) (t : ι → ℕ)
    {s m : ℕ} (hm : 0 < m) (hcard : S.card = 2 * m)
    (hsum : (∑ i ∈ S, t i) ≤ s + m) (h : (∑ i ∈ S, (1 : ℚ) / 5 ^ t i) < 1) :
    (2 * m) ^ (2 * m) < 5 ^ (s + m) := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := packing_bound S t hS h
  rw [hcard] at hbound
  exact hbound.trans_le (Nat.pow_le_pow_right (by decide) hsum)

end OMA.EvenFiveGrowth

namespace OMA.EvenFiveGrowth

open TwoSeed

/-- Allocate divisors to disjoint parts of the forest, keeping their five-exponents
and their masses within the original totals. Uses the split theorem of @kaleidoKurt. -/
theorem allocate_divisors {ι : Type*} (H : Finset ι) (d : ι → ℕ) {F : Finset ℕ}
    {R a s : ℕ} (ps : ∀ p ∈ F, p.Prime ∧ p ≠ 2) (dv : (∏ j ∈ H, d j) ∣ R)
    (eqn : R * up F = 2^a * 5^s * down F) :
    ∃ (T : ι → Finset ℕ) (u t : ι → ℕ),
      (∀ j ∈ H, T j ⊆ F ∧ d j * up (T j) = 2^(u j) * 5^(t j) * down (T j)) ∧
      (∑ j ∈ H, t j) ≤ s ∧ (∏ j ∈ H, mass (T j)) ≤ mass F ∧
      ∀ j ∈ H, ∀ k ∈ H, j ≠ k → Disjoint (T j) (T k) := by
  classical
  induction H using Finset.induction_on generalizing F R a s with
  | empty =>
    have one : 1 ≤ mass F := by simpa [mass] using submass (Finset.empty_subset F)
    exact ⟨fun _ => ∅, fun _ => 0, fun _ => 0, by simp [one]⟩
  | @insert j H hj ih =>
    obtain ⟨v, hv⟩ := dv
    rw [Finset.prod_insert hj] at hv
    have ee : d j * ((∏ k ∈ H, d k) * v) * up F = 2^a * 5^s * down F := by
      simpa only [hv, Nat.mul_assoc] using eqn
    obtain ⟨A, B, X, Y, dis, cover, ex, ey, xy⟩ := split F ps _ _ _ ee
    obtain ⟨i, b, rfl⟩ := smooth (xy ▸ dvd_mul_right X Y : X ∣ 2^a*5^s)
    obtain ⟨l, c, rfl⟩ := smooth (xy ▸ dvd_mul_left Y (2^i*5^b) : Y ∣ 2^a*5^s)
    have eq : 2^(i+l)*5^(b+c) = 2^a*5^s := by
      simpa [pow_add, mul_mul_mul_comm] using xy
    have charges := congrArg (fun n : ℕ => n.factorization 5) eq
    simp only [v5] at charges
    have sa : A ⊆ F := cover ▸ Finset.subset_union_left
    have sb : B ⊆ F := cover ▸ Finset.subset_union_right
    obtain ⟨T, u, t, balance, total, weight, pairwise⟩ := ih (fun p hp => ps p (sb hp))
      (dvd_mul_right (∏ k ∈ H, d k) v) ey
    refine ⟨Function.update T j A, Function.update u j i, Function.update t j b, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa using And.intro sa ex
      · have ne : k ≠ j := fun h => hj (h ▸ hk)
        simpa only [Function.update_of_ne ne] using
          And.intro ((balance k hk).1.trans sb) (balance k hk).2
    · rw [Finset.sum_insert hj, Function.update_self, Finset.sum_update_of_notMem hj]
      omega
    · rw [Finset.prod_insert hj, Function.update_self]
      have same : (∏ k ∈ H, mass (Function.update T j A k)) = ∏ k ∈ H, mass (T k) := by
        apply Finset.prod_congr rfl
        intro k hk
        have kn : k ≠ j := fun e => hj (e ▸ hk)
        rw [Function.update_of_ne kn]
      rw [same, ← cover]
      change mass A * _ ≤ ∏ p ∈ A ∪ B, wt p
      rw [Finset.prod_union dis]
      have one : 1 ≤ mass A := by simpa [mass] using submass (Finset.empty_subset A)
      exact mul_le_mul_of_nonneg_left weight ((by decide : (0:ℚ) ≤ 1).trans one)
    · intro k hk l hl ne
      rcases Finset.mem_insert.mp hk with rfl | kH
      · have hl' := Finset.mem_of_mem_insert_of_ne hl ne.symm
        simpa only [Function.update_self, Function.update_of_ne ne.symm] using
          dis.mono_right (balance l hl').1
      · have kn : k ≠ j := fun e => hj (e ▸ kH)
        rcases Finset.mem_insert.mp hl with rfl | lH
        · simpa only [Function.update_self, Function.update_of_ne kn] using
            (dis.mono_right (balance k kH).1).symm
        · have ln : l ≠ j := fun e => hj (e ▸ lH)
          simpa only [Function.update_of_ne kn, Function.update_of_ne ln] using pairwise k kH l lH ne

end OMA.EvenFiveGrowth

namespace OMA.EvenFiveGrowth

/-- All halves of distinct prime indices. The exponent index stored in K
is k=(q-1)/2. A is the mass of its descendant forest, and t counts
shifted fives plus the one virtual five on the divided half of each pair. -/
theorem half_charge_growth (K : Finset ℕ) (A : ℕ × Bool → ℚ) (i t : ℕ × Bool → ℕ)
    (s : ℕ) (hne : K.Nonempty) (large : ∀k∈K, 5 ≤ k)
    (one : ∀ j ∈ K ×ˢ (Finset.univ : Finset Bool), 1 ≤ A j)
    (cap : ∏ j∈K ×ˢ (Finset.univ : Finset Bool), A j ≤ 13/8)
    (pos : ∀ j ∈ K ×ˢ (Finset.univ : Finset Bool), 0 < t j)
    (balance : ∀ j ∈ K ×ˢ (Finset.univ : Finset Bool),
      A j*normalizedHalf j.1 j.2*2^(2*j.1+1)=2^(i j)*5^(t j))
    (charges : (∑ j∈K ×ˢ (Finset.univ : Finset Bool), t j) ≤ s+K.card) :
    (2*K.card)^(2*K.card) < 5^(s+K.card) := by
  let S : Finset (ℕ × Bool) := K ×ˢ (Finset.univ : Finset Bool)
  have get (j : ℕ × Bool) (hj : j∈S) : 5 ≤ j.1 := by
    apply large j.1
    exact (Finset.mem_product.mp (show j∈K ×ˢ (Finset.univ : Finset Bool) from hj)).1
  have est := sum_five_inverse S A (fun j => normalizedHalf j.1 j.2)
    (fun j => 2*j.1+1) i t one cap
    (fun j hj => (normalized_bounds (get j hj) _).1)
    (fun j hj => (normalized_bounds (get j hj) _).2)
    pos balance (total_error_product K large)
  have count : S.card=2*K.card := by
    change (K ×ˢ (Finset.univ : Finset Bool)).card = 2*K.card
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.mul_comm]
  exact packing_bound_of_card_eq_twice S t (Finset.card_pos.mpr hne) count charges
    (lt_of_le_of_lt est (by norm_num))

end OMA.EvenFiveGrowth

namespace OMA.EvenFiveGrowth
open TwoSeed AurifPure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Restated from BinaryIndexBudget at the pinned commit above.
private def primitivePart (p : ℕ) := (4^p+1)/5

private theorem part_eq {p : ℕ} (po : Odd p) : primitivePart p*5=4^p+1 :=
  Nat.div_mul_cancel (by simpa using po.nat_add_dvd_pow_add_pow (x:=4) (y:=1))

private theorem no_five_part {p : ℕ} (prime : p.Prime) (large : 23 ≤ p) : ¬5∣primitivePart p := by
  intro dv
  have p5 : ¬5∣p := fun f => (by omega : p≠5) ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp f).symm
  have po := prime.odd_of_ne_two (by omega)
  have odd := Nat.odd_iff.mp po
  have d25 : 25∣4^p+1 := by rw [←part_eq po];exact mul_dvd_mul dv (dvd_refl 5)
  have period : (4:ℕ)^p ≡ 4^(p%10) [MOD 25] := by
    calc 4^p = 4^(p%10)*(4^10)^(p/10) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
         _ ≡ 4^(p%10)*1^(p/10) [MOD 25] := (Nat.ModEq.refl _).mul ((by decide : (4:ℕ)^10 ≡ 1 [MOD 25]).pow _)
         _ = _ := by simp
  change 4^p%25=4^(p%10)%25 at period
  have cs : p%10=1 ∨ p%10=3 ∨ p%10=7 ∨ p%10=9 := by omega
  rcases cs with e|e|e|e <;> rw [e] at period <;> norm_num at period <;> omega

private theorem parts_coprime {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (pl : 23 ≤ p)
    (ql : 23 ≤ q) (ne : p≠q) : (primitivePart p).Coprime (primitivePart q) := by
  by_contra nc
  obtain ⟨c,cp,dp,dq⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have first (u : ℕ) (uo : Odd u) : primitivePart u∣4^u+1 := by rw [←part_eq uo];exact dvd_mul_right _ _
  have lift (u : ℕ) (uo : Odd u) (dv : c∣primitivePart u) : c∣16^u-1 := by
    apply (dv.trans (first u uo)).trans
    have pos : 1≤4^u := Nat.one_le_pow _ 4 (by decide)
    have eq : 16^u=(4^u)^2 := by rw [show (16:ℕ)=4^2 by decide,←pow_mul,Nat.mul_comm 2,pow_mul]
    rw [eq];refine ⟨4^u-1,?_⟩
    have sub := Nat.sub_add_cancel pos
    have pow := Nat.sub_add_cancel (Nat.one_le_pow 2 _ (by positivity : 0<4^u))
    nlinarith [show 4^u*(4^u-1+1)=4^u*4^u by rw [sub]]
  have h := Nat.dvd_gcd (lift p (pp.odd_of_ne_two (by omega)) dp) (lift q (qq.odd_of_ne_two (by omega)) dq)
  rw [Nat.pow_sub_one_gcd_pow_sub_one,((Nat.coprime_primes pp qq).mpr ne).gcd_eq_one] at h
  change c∣3*5 at h
  rcases cp.dvd_mul.mp h with c3|c5
  · have eq := (Nat.prime_dvd_prime_iff_eq cp (by decide)).mp c3
    subst c
    have d := dp.trans (first p (pp.odd_of_ne_two (by omega)))
    have m := ((by decide : 4 ≡ 1 [MOD 3]).pow p)
    simp only [one_pow] at m
    change 4^p%3=1 at m
    omega
  · have eq := (Nat.prime_dvd_prime_iff_eq cp (by decide)).mp c5
    exact no_five_part pp pl (eq ▸ dp)


-- Shared with the localized prime-index floor.
theorem small_index_excluded {n p : ℕ} {F G : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (el : 2<n.factorization 5)
    (he : n.factorization 5%4=2) (b : Budget n F G) (hp : p.Prime)
    (d : p∣padicValNat 2 n/2) : 23≤p := by
  by_contra! bad
  let a := padicValNat 2 n
  let e := n.factorization 5
  have ha : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have odd := Nat.odd_iff.mpr (by omega : (a/2)%2=1)
  obtain ⟨ps,_,E⟩ := setup hn hs
  obtain ⟨_,_,uniq,exclusive,_,sqSucc,_,_⟩ := facts ps (hK5 e) E
  have abs13 : 13 ∉ F := fun h => Finset.disjoint_left.mp b.partition.dis h (groups ps b.partition he (by simp))
  have abs7 : 7 ∉ F := fun h => Finset.disjoint_left.mp b.partition.dis h (groups ps b.partition he (by simp))
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have pf (r : ℕ) (hr : r∈F) := ps r (sub hr)
  have big : 4^p+1 ∣ 2^a+1 := by
    have eq : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
    rw [←eq]
    obtain ⟨k,hk⟩ := d
    change a/2=p*k at hk
    have ko := (Nat.odd_mul.mp (hk ▸ odd)).2
    rw [hk,pow_mul]
    simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (4^p) 1
  have born (r : ℕ) (pr : r.Prime) (r2 : r≠2) (r5 : r≠5) (div : r∣4^p+1) : r∈F :=
    (belongs pf b.partition.left pr r2 r5).mp ((div.trans big).mul_right _)
  have seven (r : ℕ) (hr : r∈F) (sev : 7∣r+1) : False :=
    abs7 ((belongs pf b.partition.left (by decide : Nat.Prime 7) (by decide) (by decide)).mp
      ((sev.trans (Finset.dvd_prod_of_mem (fun q => q+1) hr)).mul_left _))
  have table : ∀ i : Fin 23, i.val.Prime → i.val∈([2,3,5,7,11,13,17,19]:List ℕ) := by decide +kernel
  have ss : p∈([2,3,5,7,11,13,17,19]:List ℕ) := table ⟨p,bad⟩ hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ss
  rcases ss with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 2∣a/2 at d;omega
  · exact abs13 (born 13 (by decide) (by decide) (by decide) (by decide))
  · exact seven 41 (born 41 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · have eq := uniq 3 (by decide) (by decide) (by decide) 29
      (sub (born 29 (by decide) (by decide) (by decide) (by decide))) 113
      (sub (born 113 (by decide) (by decide) (by decide) (by decide))) (by decide) (by decide)
    omega
  · exact seven 2113 (born 2113 (by decide +kernel) (by decide) (by decide) (by decide)) (by decide)
  · exact sqSucc 3 (by decide) (by decide) (by decide) 53
      (sub (born 53 (by decide) (by decide) (by decide) (by decide))) (by decide)
  · have eq := uniq 3 (by decide) (by decide) (by decide) 137
      (sub (born 137 (by decide) (by decide) (by decide) (by decide))) 953
      (sub (born 953 (by decide +kernel) (by decide) (by decide) (by decide))) (by decide) (by decide)
    omega
  · exact exclusive 229 (by decide +kernel) (by decide) (by decide) ((show 229∣4^19+1 by decide).trans big) 457
      (sub (born 457 (by decide +kernel) (by decide) (by decide) (by decide))) (by decide)


end OMA.EvenFiveGrowth

namespace OMA.EvenFiveGrowth
open TwoSeed AurifPure

private theorem half_as_ratio (k : ℕ) (b : Bool) :
    (half k b : ℚ) = normalizedHalf k b * 2^(2*k+1) := by
  simpa [half,term] using full_half_ratio k b

/-- Allocate each full sign at once. Adding one virtual five per index to
the seed with its original five removed allows the indexed product to divide it. -/
theorem forest_half_growth {F K : Finset ℕ} {u i s : ℕ}
    (odd : Odd u) (ps : ∀ p∈F, p.Prime ∧ p≠2) (cap : mass F ≤ 13/8)
    (E : (4^u+1)*up F = 2^i*5^(s+1)*down F) (ne : K.Nonempty)
    (good : ∀ k∈K, (2*k+1).Prime ∧ 23 ≤ 2*k+1 ∧ 2*k+1 ∣ u) :
    (2*K.card)^(2*K.card) < 5^(s+K.card) := by
  classical
  let pp := fun k => primitivePart (2*k+1)
  have kp (k : ℕ) : Odd (2*k+1) := ⟨k,rfl⟩
  have prdiv (k : ℕ) (hk : k∈K) : pp k ∣ 4^u+1 := by
    have od := Nat.odd_iff.mp odd
    have idx := (good k hk).2.2
    have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z:=4) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_odd idx od)
    apply (show pp k ∣ 4^(2*k+1)+1 by rw [←part_eq (kp k)];exact dvd_mul_right _ _).trans
    simpa only [Nat.add_comm] using lift
  have dv := Finset.prod_dvd_of_isRelPrime (t:=K) (s:=pp)
    (fun k hk l hl ne => Nat.coprime_iff_isRelPrime.mp
      (parts_coprime (good k hk).1 (good l hl).1 (good k hk).2.1 (good l hl).2.1 (by omega)))
    prdiv
  have cp : Nat.Coprime 5 (∏k∈K, pp k) := Nat.coprime_prod_right_iff.mpr
    (fun k hk => Nat.prime_five.coprime_iff_not_dvd.mpr (no_five_part (good k hk).1 (good k hk).2.1))
  have five : 5 ∣ 4^u+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=4) (y:=1)
  obtain ⟨V, hV⟩ := five
  have split := cp.mul_dvd_of_dvd_of_dvd (show 5 ∣ 4^u+1 from ⟨V,hV⟩) dv
  rw [hV] at split E
  have rem := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) split
  have without : V*up F=2^i*5^s*down F := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using E
  let S := K ×ˢ (Finset.univ : Finset Bool)
  let d : ℕ × Bool → ℕ := fun j => half j.1 j.2
  have full : (∏ j∈S, d j) = 5^K.card*(∏k∈K, pp k) := by
    change (∏ j∈K ×ˢ (Finset.univ : Finset Bool), half j.1 j.2) = _
    rw [Finset.prod_product]
    simp only [Fintype.prod_bool, mul_comm (half _ true), half_product, ← part_eq (kp _),
      Finset.prod_mul_distrib, Finset.prod_const]
    simp [pp, Nat.mul_comm]
  have allocate : (∏ j∈S, d j) ∣ 5^K.card*V := full ▸ Nat.mul_dvd_mul_left _ rem
  have eqn : (5^K.card*V)*up F = 2^i*5^(s+K.card)*down F := by
    calc
      _ = 5^K.card*(V*up F) := by ring
      _ = _ := by rw [without,pow_add];ring
  obtain ⟨T, b, t, assigned, sum, prod, _⟩ := allocate_divisors S d ps allocate eqn
  apply half_charge_growth K (fun j => mass (T j)) b t s ne (fun k hk => by have := (good k hk).2.1;omega)
    (fun j _ => by simpa [mass] using submass (Finset.empty_subset (T j))) (prod.trans cap) _ _ sum
  · intro j hj
    obtain ⟨incl, act⟩ := assigned j hj
    have hlarge := (good j.1 (Finset.mem_product.mp hj).1).2.1
    by_contra! z
    have tz : t j = 0 := by omega
    apply pure_half_impossible (by omega : 10 ≤ j.1) (fun p hp => ps p (incl hp))
      ((submass incl).trans cap) j.2
    simpa [d,tz] using act
  · intro j hj
    obtain ⟨incl, act⟩ := assigned j hj
    have spos (p : ℕ) (hp : p∈T j) := (ps p (incl hp)).1.pos
    have hdn : (down (T j) : ℚ) ≠ 0 := by exact_mod_cast (pos_down spos).ne'
    have natQ : (d j:ℚ)*(up (T j):ℚ)=2^(b j)*5^(t j)*(down (T j):ℚ) := by exact_mod_cast act
    rw [show mass (T j)*normalizedHalf j.1 j.2*2^(2*j.1+1)=
      mass (T j)*(d j:ℚ) by rw [mul_assoc,←half_as_ratio], mass_eq spos]
    field_simp
    linarith

/-- The same inequality for all prime factors in the rough H2 branch. The
budget and the lower bound on prime factors are the only external inputs. -/
theorem unitary_prime_factor_growth {n : ℕ} {F G : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2)
    (b : Budget n F G) (nontrivial : 1 < padicValNat 2 n / 2)
    (rough : ∀ q, q.Prime → q ∣ padicValNat 2 n/2 → 23 ≤ q) :
    let m := (padicValNat 2 n/2).primeFactors.card
    (2*m)^(2*m) < 5^(units 5 F+m) := by
  classical
  let u := padicValNat 2 n/2
  let K := u.primeFactors.image (fun p => p/2)
  have un : u ≠ 0 := by dsimp [u];omega
  have hp (p : ℕ) (pm : p∈u.primeFactors) := Nat.mem_primeFactors.mp pm
  have oddP (p : ℕ) (pm : p∈u.primeFactors) : p%2=1 := by
    have high := rough p (hp p pm).1 (hp p pm).2.1
    exact Nat.odd_iff.mp ((hp p pm).1.odd_of_ne_two (by omega))
  have count : K.card = u.primeFactors.card := Finset.card_image_of_injOn (by
    intro i hi j hj eq
    have := oddP i hi
    have := oddP j hj
    change i/2=j/2 at eq
    omega)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show u≠1 by dsimp [u];omega)
  have ne : K.Nonempty := ⟨q/2,Finset.mem_image_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq,qd,un⟩)⟩
  have gf (k : ℕ) (hk : k∈K) : (2*k+1).Prime ∧ 23 ≤ 2*k+1 ∧ 2*k+1 ∣ u := by
    obtain ⟨p,pm,rfl⟩ := Finset.mem_image.mp hk
    have oi := oddP p pm
    rw [show 2*(p/2)+1=p by omega]
    exact ⟨(hp p pm).1, rough p (hp p pm).1 (hp p pm).2.1, (hp p pm).2.1⟩
  obtain ⟨ps,no5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  let a := padicValNat 2 n
  let e := n.factorization 5
  have ha : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have PF (p : ℕ) (pm : p∈F) := ps p (sub pm)
  obtain ⟨i,j,eq⟩ := b.partition.left
  have val := value (fun q hq => ⟨(PF q hq).1, fun (h:q=5) => no5 (sub (h ▸ hq))⟩)
    (by decide : Nat.Prime 5) (by positivity) (by positivity : 0<2^i*5^j) eq
  rw [v5,(seed_units ps E ha he).1] at val
  have base : 4^u=2^a := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*u=a by change 2*(a/2)=a;omega]
  have ou : Odd u := Nat.odd_iff.mpr (by change (a/2)%2=1;omega)
  have main := forest_half_growth (F:=F) (K:=K) (i:=i) (s:=units 5 F) ou PF
    (binary_cap ps b.partition he) (by rw [base,show units 5 F+1=j by omega];exact eq) ne gf
  rw [count] at main
  exact main

end OMA.EvenFiveGrowth

namespace OMA.EvenFiveGrowth
open TwoSeed

theorem actual_binary_charge {n : ℕ} {F G : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2)
    (b : Budget n F G) : let m := (padicValNat 2 n/2).primeFactors.card
      (2*m)^(2*m) < 5^(units 5 F+m) := by
  by_cases h : 1 < padicValNat 2 n/2
  · exact unitary_prime_factor_growth hn hs el he b h
      (fun p hp hd => small_index_excluded hn hs el he b hp hd)
  · have small : padicValNat 2 n/2=0 ∨ padicValNat 2 n/2=1 := by omega
    have es : (padicValNat 2 n/2).primeFactors=∅ := by rcases small with z|z <;> simp [z]
    have pos := b.binary_five_units
    simp only [es,Finset.card_empty,Nat.mul_zero,pow_zero,Nat.add_zero]
    exact one_lt_pow₀ (by decide) (by omega)

theorem actual_five_exponent {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2) :
    let m := (padicValNat 2 n/2).primeFactors.card
    (2*m)^(2*m) < 5^(n.factorization 5-1+m) := by
  obtain ⟨F,G,b⟩ := of_unitaryPerfect hn hs el he
  have bound := actual_binary_charge hn hs el he b
  have ledger := b.five_total
  exact bound.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end OMA.EvenFiveGrowth
