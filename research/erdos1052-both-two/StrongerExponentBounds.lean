import ExponentBounds

/-! Further exclusions for the prime divisors of half the exponents of two and five.

On the catalogue branch with both exponents two modulo four, the exponent of
two is at least 5314 and the exponent of five is at least 1202.

The preceding ExponentBounds module proves the lower bound 2003.
The witnesses here come from a local modular search and FactorDB. Lean
checks each divisibility, primality certificate and the full interval.
The closure and squarefree-successor theorems are due to the authors
credited in ExponentBounds. The Lucas verifier is from mse-4756846.R1.
-/

namespace BinaryIndexExtension
open FiveHalfExtended (conditions exclude_direct)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d) :
    let modPower (a n m : ℕ) : ℕ := Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
      (fun b _ t => (if b then a * (t * t) else t * t) % m) n
    modPower a (N - 1) N = 1 →
      (∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) → N.Prime := by
  let modPower (a n m : ℕ) : ℕ := Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
      (fun b _ t => (if b then a * (t * t) else t * t) % m) n
  change modPower a (N - 1) N = 1 → (∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) → N.Prime
  intro hfirst hrest
  have cast_modPower (a n m : ℕ) :
      (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [modPower, ZMod.natCast_mod]
    | bit b n ih =>
      unfold modPower
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % m) * (1 % m)) % m = 1 % m
        simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
      change (((if b then a * (modPower a n m * modPower a n m)
        else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
        (a : ZMod m) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ hm
    | bit b n _ =>
      unfold modPower
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % m) * (1 % m)) % m = 1 % m
        simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
      exact Nat.mod_lt _ hm
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1427 : Nat.Prime 1427 := by
  refine prime_from_factors 1427 2 [2, 23, 31]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1621 : Nat.Prime 1621 := by
  refine prime_from_factors 1621 2 [2, 2, 3, 3, 3, 3, 5]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2137 : Nat.Prime 2137 := by
  refine prime_from_factors 2137 10 [2, 2, 2, 3, 89]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2153 : Nat.Prime 2153 := by
  refine prime_from_factors 2153 3 [2, 2, 2, 269]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2251 : Nat.Prime 2251 := by
  refine prime_from_factors 2251 7 [2, 3, 3, 5, 5, 5]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2267 : Nat.Prime 2267 := by
  refine prime_from_factors 2267 2 [2, 11, 103]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2273 : Nat.Prime 2273 := by
  refine prime_from_factors 2273 3 [2, 2, 2, 2, 2, 71]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2281 : Nat.Prime 2281 := by
  refine prime_from_factors 2281 7 [2, 2, 2, 3, 5, 19]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2297 : Nat.Prime 2297 := by
  refine prime_from_factors 2297 5 [2, 2, 2, 7, 41]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2339 : Nat.Prime 2339 := by
  refine prime_from_factors 2339 2 [2, 7, 167]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2393 : Nat.Prime 2393 := by
  refine prime_from_factors 2393 3 [2, 2, 2, 13, 23]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2441 : Nat.Prime 2441 := by
  refine prime_from_factors 2441 6 [2, 2, 2, 5, 61]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2467 : Nat.Prime 2467 := by
  refine prime_from_factors 2467 2 [2, 3, 3, 137]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2521 : Nat.Prime 2521 := by
  refine prime_from_factors 2521 17 [2, 2, 2, 3, 3, 5, 7]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_3769 : Nat.Prime 3769 := by
  refine prime_from_factors 3769 7 [2, 2, 2, 3, 157]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_6329 : Nat.Prime 6329 := by
  refine prime_from_factors 6329 3 [2, 2, 2, 7, 113]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_10067 : Nat.Prime 10067 := by
  refine prime_from_factors 10067 2 [2, 7, 719]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_28069 : Nat.Prime 28069 := by
  refine prime_from_factors 28069 7 [2, 2, 3, 2339]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first | exact prime_2339 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_28579 : Nat.Prime 28579 := by
  refine prime_from_factors 28579 2 [2, 3, 11, 433]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_51673 : Nat.Prime 51673 := by
  refine prime_from_factors 51673 7 [2, 2, 2, 3, 2153]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2153 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_88813 : Nat.Prime 88813 := by
  refine prime_from_factors 88813 5 [2, 2, 3, 3, 2467]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2467 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_164233 : Nat.Prime 164233 := by
  refine prime_from_factors 164233 5 [2, 2, 2, 3, 3, 2281]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2281 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_272761 : Nat.Prime 272761 := by
  refine prime_from_factors 272761 21 [2, 2, 2, 3, 5, 2273]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2273 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_503351 : Nat.Prime 503351 := by
  refine prime_from_factors 503351 7 [2, 5, 5, 10067]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first | exact prime_10067 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_641101 : Nat.Prime 641101 := by
  refine prime_from_factors 641101 6 [2, 2, 3, 5, 5, 2137]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2137 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_837373 : Nat.Prime 837373 := by
  refine prime_from_factors 837373 5 [2, 2, 3, 31, 2251]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2251 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1559797 : Nat.Prime 1559797 := by
  refine prime_from_factors 1559797 2 [2, 2, 3, 7, 31, 599]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_268327373 : Nat.Prime 268327373 := by
  refine prime_from_factors 268327373 2 [2, 2, 29, 1427, 1621]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_1427 | exact prime_1621 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_411786409 : Nat.Prime 411786409 := by
  refine prime_from_factors 411786409 13 [2, 2, 2, 3, 11, 1559797]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_1559797 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_536654747 : Nat.Prime 536654747 := by
  refine prime_from_factors 536654747 2 [2, 268327373]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  all_goals first | exact prime_268327373 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_1121268487 : Nat.Prime 1121268487 := by
  refine prime_from_factors 1121268487 3 [2, 3, 13, 503, 28579]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_28579 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_32581404001 : Nat.Prime 32581404001 := by
  refine prime_from_factors 32581404001 23 [2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 359, 2521]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2521 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_193195708921 : Nat.Prime 193195708921 := by
  refine prime_from_factors 193195708921 21 [2, 2, 2, 3, 3, 5, 536654747]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_536654747 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_209187495773 : Nat.Prime 209187495773 := by
  refine prime_from_factors 209187495773 2 [2, 2, 127, 411786409]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  all_goals first | exact prime_411786409 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2928624940823 : Nat.Prime 2928624940823 := by
  refine prime_from_factors 2928624940823 5 [2, 7, 209187495773]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals first | exact prime_209187495773 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_2087496636113790049 : Nat.Prime 2087496636113790049 := by
  refine prime_from_factors 2087496636113790049 19 [2, 2, 2, 2, 2, 3, 7, 7, 2297, 193195708921]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2297 | exact prime_193195708921 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_434417855820434767471513 : Nat.Prime 434417855820434767471513 := by
  refine prime_from_factors 434417855820434767471513 5 [2, 2, 2, 3, 7, 43, 47, 2267, 503351, 1121268487]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2267 | exact prime_503351 | exact prime_1121268487 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
private theorem prime_28560168011064685473913587072588901 : Nat.Prime 28560168011064685473913587072588901 := by
  refine prime_from_factors 28560168011064685473913587072588901 26 [2, 2, 3, 3, 3, 3, 3, 5, 5, 31, 223, 997, 2441, 3769, 6329, 2928624940823]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime_2441 | exact prime_3769 | exact prime_6329 | exact prime_2928624940823 | decide +kernel

def direct : List (ℕ × ℕ) := [
  (2003, 250739578049),
  (2011, 8749216180904912806133443465072809581),
  (2017, 8069),
  (2027, 16217),
  (2081, 41621),
  (2083, 5082521),
  (2089, 83561),
  (2099, 92357),
  (2113, 1216494706859915129),
  (2129, 451991976928000319496195197770521473),
  (2131, 33584561),
  (2161, 14170964957),
  (2179, 409199473997),
  (2203, 379808347181),
  (2243, 71777),
  (2347, 628997),
  (2371, 493169),
  (2377, 237701),
  (2393, 20464937),
  (2411, 18233804717),
  (2417, 48341),
  (2459, 4150793),
  (2473, 30018999965790886153076440284533),
  (2531, 20249),
  (2539, 101561),
  (2579, 1482128893649),
  (2593, 19115597),
  (2609, 52181),
  (2617, 73277),
  (2633, 32059409)]

def special : List ℕ := [2137, 2153, 2251, 2267, 2273, 2281, 2297, 2339, 2441, 2467, 2521]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma direct_sound {q D : ℕ} (h : (q,D) ∈ direct) :
    D%2=1 ∧ D%3=2 ∧ D%5≠0 ∧ D ∣ 4^q+1 := by
  have valid : direct.all (fun x => decide (x.2%2=1 ∧ x.2%3=2 ∧ x.2%5≠0 ∧ x.2 ∣ 4^x.1+1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp valid _ h)

lemma excluded {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) :
    q ∉ direct.map Prod.fst ++ special := by
  obtain ⟨_, topDiv, top⟩ := conditions hn hs he ha ha12 hq hqu
  intro hl
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨⟨i,D⟩,hi,heq⟩ := List.mem_map.mp h
    change i=q at heq
    subst i
    obtain ⟨ho,hm,hf,hd⟩ := direct_sound hi
    exact exclude_direct top D ho hm hf hd
  · obtain ⟨hP, _, E⟩ := setup hn hs
    obtain ⟨close,mem,uniq,_,_,square,seed,reserved⟩ := facts hP (hK5 _) E
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ))
    have born (p : ℕ) (hp : p.Prime) (h : p ≠ 2 ∧ p ≠ 5) (hd : p ∣ 4^q+1) : p ∈ P :=
      mem p hp h.1 (by simpa using h.2) (hd.trans topDiv)
    have d13 : 13 ∣ 1 + 5^(n.factorization 5) :=
      (show 13 ∣ 1+5^2 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=5) he)
    have bad13 (p : ℕ) (hp : p ∈ P) (hd : 13 ∣ p+1) : False :=
      reserved 13 (by decide) (by decide) (by decide) d13 p hp hd
    have bad7 (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p+1) (hne : p ≠ 13) : False :=
      hne (uniq 7 (by decide) (by decide) (by decide) p hp 13
        (seed 13 (by decide) (by decide) (by decide) d13) hd (by decide))
    simp only [special,List.mem_cons,List.not_mem_nil,or_false] at h

    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

    · have hp := born 641101 prime_641101 (by decide) (by decide +kernel)

      exact bad7 641101 hp (by decide) (by decide)

    · have hp := born 51673 prime_51673 (by decide) (by decide +kernel)

      exact bad7 51673 hp (by decide) (by decide)

    · have hp := born 837373 prime_837373 (by decide) (by decide +kernel)

      have hr := close 71 (by decide +kernel) (by decide) (by decide) 837373 hp (by decide)

      exact square 3 (by decide +kernel) (by decide) (by decide) 71 hr (by decide)

    · have hp := born 434417855820434767471513 prime_434417855820434767471513 (by decide) (by decide +kernel)

      have hr := close 2393 prime_2393 (by decide) (by decide) 434417855820434767471513 hp (by decide)

      exact square 3 (by decide +kernel) (by decide) (by decide) 2393 hr (by decide)

    · have hp := born 272761 prime_272761 (by decide) (by decide +kernel)

      exact bad7 272761 hp (by decide) (by decide)

    · have hp := born 164233 prime_164233 (by decide) (by decide +kernel)

      exact bad7 164233 hp (by decide) (by decide)

    · have hp := born 2087496636113790049 prime_2087496636113790049 (by decide) (by decide +kernel)

      have hr := close 647 (by decide +kernel) (by decide) (by decide) 2087496636113790049 hp (by decide)

      exact square 3 (by decide +kernel) (by decide) (by decide) 647 hr (by decide)

    · have hp := born 28069 prime_28069 (by decide) (by decide +kernel)

      exact bad7 28069 hp (by decide) (by decide)

    · have hp := born 28560168011064685473913587072588901 prime_28560168011064685473913587072588901 (by decide) (by decide +kernel)

      exact bad13 28560168011064685473913587072588901 hp (by decide)

    · have hp := born 88813 prime_88813 (by decide) (by decide +kernel)

      exact square 11 (by decide +kernel) (by decide) (by decide) 88813 hp (by decide)

    · have hp := born 32581404001 prime_32581404001 (by decide) (by decide +kernel)

      exact bad7 32581404001 hp (by decide) (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma contiguous {q : ℕ} (hq : q.Prime) (hr : q%8=1 ∨ q%8=3) (lo : 2003 ≤ q) (hi : q < 2657) :
    q ∈ direct.map Prod.fst ++ special := by
  let covered (z : ℕ) := z < 2003 ∨ 2657 ≤ z ∨ z ∈ direct.map Prod.fst ++ special ∨ ¬ z.Prime
  have t : ∀ i : Fin 83, covered (8*(250+i.val)+1) ∧ covered (8*(250+i.val)+3) := by
    dsimp only [covered]
    decide +kernel
  have hb : q/8-250 < 83 := by omega
  have h := t ⟨q/8-250, hb⟩
  change covered (8*(250+(q/8-250))+1) ∧ covered (8*(250+(q/8-250))+3) at h
  have hq' : covered q := by
    rcases hr with hr | hr
    · have h1 : 8*(250+(q/8-250))+1=q := by omega
      exact h1 ▸ h.1
    · have h3 : 8*(250+(q/8-250))+3=q := by omega
      exact h3 ▸ h.2
  rcases hq' with hlt | hge | ok | bad
  · omega
  · omega
  · exact ok
  · exact (bad hq).elim

theorem prime_index_at_least {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) : 2657 ≤ q := by
  by_contra! hi
  have lo := FiveHalfExtended.prime_index_at_least hn hs he ha ha12 hq hqu
  have hr := (conditions hn hs he ha ha12 hq hqu).1
  exact excluded hn hs he ha ha12 hq hqu (contiguous hq hr lo hi)

theorem exponent_at_least {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) : 5314 ≤ padicValNat 2 n := by
  have hu := FiveHalfIndex.half_not_one hn hs he ha
  obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd (by omega : padicValNat 2 n / 2 ≠ 1)
  have hl := Nat.le_of_dvd (by omega : 0 < padicValNat 2 n / 2) hqu
  have hb := prime_index_at_least hn hs he ha ha12 hq hqu
  omega

theorem index_bound {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) : 2657 ≤ q :=
  prime_index_at_least hn hs he ha (FiveHalfExtended.no_six hn hs he) hq hqu

theorem exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    5314 ≤ padicValNat 2 n :=
  exponent_at_least hn hs he ha (FiveHalfExtended.no_six hn hs he)

end BinaryIndexExtension



namespace FiveIndexExtension

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open FiveHalfIndex


set_option maxRecDepth 4096 in
theorem pr141495545881 : Nat.Prime 141495545881 := by
  refine lucas_primality 141495545881 (33 : ZMod 141495545881) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 141495545881-1 = ([2^3, 3^2, 5^1, 13^1, 509^1, 59399^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr663172673 : Nat.Prime 663172673 := by
  refine lucas_primality 663172673 (3 : ZMod 663172673) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 663172673-1 = ([2^6, 151^1, 163^1, 421^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr23874216229 : Nat.Prime 23874216229 := by
  refine lucas_primality 23874216229 (7 : ZMod 23874216229) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 23874216229-1 = ([2^2, 3^2, 663172673^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr663172673).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr2537447197683037 : Nat.Prime 2537447197683037 := by
  refine lucas_primality 2537447197683037 (6 : ZMod 2537447197683037) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2537447197683037-1 = ([2^2, 3^1, 17^1, 521^1, 23874216229^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr23874216229).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr1268723598841519 : Nat.Prime 1268723598841519 := by
  refine lucas_primality 1268723598841519 (3 : ZMod 1268723598841519) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 1268723598841519-1 = ([2^1, 3^1, 17^1, 521^1, 23874216229^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr23874216229).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr5369489 : Nat.Prime 5369489 := by
  refine lucas_primality 5369489 (3 : ZMod 5369489) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 5369489-1 = ([2^4, 23^1, 14591^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr1415354344489 : Nat.Prime 1415354344489 := by
  refine lucas_primality 1415354344489 (13 : ZMod 1415354344489) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 1415354344489-1 = ([2^3, 3^2, 7^1, 523^1, 5369489^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr5369489).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr3955362930914531 : Nat.Prime 3955362930914531 := by
  refine lucas_primality 3955362930914531 (2 : ZMod 3955362930914531) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 3955362930914531-1 = ([2^1, 5^1, 23^1, 67^1, 541^1, 571^1, 883^1, 941^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr348220010887160444382517 : Nat.Prime 348220010887160444382517 := by
  refine lucas_primality 348220010887160444382517 (2 : ZMod 348220010887160444382517) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 348220010887160444382517-1 = ([2^2, 3^1, 83^1, 157^1, 563^1, 3955362930914531^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr3955362930914531).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option maxRecDepth 4096 in
theorem pr2362489 : Nat.Prime 2362489 := by
  refine lucas_primality 2362489 (7 : ZMod 2362489) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2362489-1 = ([2^3, 3^1, 173^1, 569^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

set_option exponentiation.threshold 1200 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem large_prime_divisor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (small : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2*d) ≠ d)
    (res : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+5^(n.factorization 5) → p%3=1)
    (h2 : n.factorization 5 % 4 = 2) (qp : q.Prime) (qd : q ∣ n.factorization 5 / 2) :
    601 ≤ q := by
  have lower := FiveHalfIndex.large_prime_divisor hn hs small res h2 qp qd
  let e := n.factorization 5
  change e%4=2 at h2
  change q ∣ e/2 at qd
  have rem : (e/2) % (2*q) = q := mod_of_dvd_odd qd (by omega)
  have cls : e % (2*(2*q)) = 2*q := by
    calc e % (2*(2*q)) = (2*(e/2)) % (2*(2*q)) := by congr 1; omega
         _ = 2*q := by rw [Nat.mul_mod_mul_left, rem]
  by_contra! small_q
  have hd : 1 + 5^(2*q) ∣ 1 + 5^e := one_add_pow_dvd_of_odd_mul cls
  have direct (m : ℕ) (m2 : ¬2∣m) (m3 : m%3=2) (d : m ∣ 1+5^(2*q)) : False := by
    obtain ⟨p, hp, hm, hr⟩ := exists_prime_mod3 m m3
    have hp2 : p ≠ 2 := fun h => m2 (h ▸ hm)
    have := res p hp hp2 (hm.trans (d.trans hd))
    omega
  obtain ⟨hP, _, E⟩ := setup hn hs
  obtain ⟨nextP, _, unique, _, _, square, seed, overlap⟩ := facts hP (hK5 e) E
  have d13 : 13 ∣ 1+5^e := (show 13∣1+5^2 by decide).trans (one_add_pow_dvd_of_odd_mul h2)
  have P13 := seed 13 (by norm_num) (by decide) (by decide) d13
  have list : ∀ j : Fin 99, Nat.Prime (502+j.val) → (502+j.val) ∈ ([503,509,521,523,541,547,557,563,569,571,577,587,593,599] : List ℕ) := by decide +kernel
  have qval : 502+(q-502)=q := by omega
  have in_list := list ⟨q-502, by omega⟩ (by simpa [qval] using qp)
  change (502+(q-502)) ∈ ([503,509,521,523,541,547,557,563,569,571,577,587,593,599] : List ℕ) at in_list
  rw [qval] at in_list
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at in_list
  rcases in_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have P162973 := seed 162973 (by norm_num) (by decide) (by decide) ((show 162973∣1+5^(1006:ℕ) by decide +kernel).trans hd)
    exact square 7 (by norm_num) (by decide) (by decide) 162973 P162973 (by decide)
  · have P141495545881 := seed 141495545881 pr141495545881 (by decide) (by decide) ((show 141495545881∣1+5^(1018:ℕ) by decide +kernel).trans hd)
    have P967 := nextP 967 (by norm_num) (by decide) (by decide) 141495545881 P141495545881 (by decide)
    exact square 11 (by norm_num) (by decide) (by decide) 967 P967 (by decide)
  · have P2537447197683037 := seed 2537447197683037 pr2537447197683037 (by decide) (by decide) ((show 2537447197683037∣1+5^(1042:ℕ) by decide +kernel).trans hd)
    have P1268723598841519 := nextP 1268723598841519 pr1268723598841519 (by decide) (by decide) 2537447197683037 P2537447197683037 (by decide)
    have P857 := nextP 857 (by norm_num) (by decide) (by decide) 1268723598841519 P1268723598841519 (by decide)
    exact overlap 13 (by decide) (by decide) (by decide) d13 857 P857 (by decide)
  · have P1415354344489 := seed 1415354344489 pr1415354344489 (by decide) (by decide) ((show 1415354344489∣1+5^(1046:ℕ) by decide +kernel).trans hd)
    have P431 := nextP 431 (by norm_num) (by decide) (by decide) 1415354344489 P1415354344489 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 431 P431 (by decide)
  · exact direct 707519801 (by decide) (by decide) (by decide +kernel)
  · exact direct 894893 (by decide) (by decide) (by decide +kernel)
  · exact direct 1090806876992433252522053 (by decide) (by decide) (by decide +kernel)
  · have P348220010887160444382517 := seed 348220010887160444382517 pr348220010887160444382517 (by decide) (by decide) ((show 348220010887160444382517∣1+5^(1126:ℕ) by decide +kernel).trans hd)
    exact (by decide : 348220010887160444382517≠13) (unique 7 (by norm_num) (by decide) (by decide) 348220010887160444382517 P348220010887160444382517 13 P13 (by decide) (by decide))
  · have P2362489 := seed 2362489 pr2362489 (by decide) (by decide) ((show 2362489∣1+5^(1138:ℕ) by decide +kernel).trans hd)
    exact overlap 13 (by decide) (by decide) (by decide) d13 2362489 P2362489 (by decide)
  · exact direct 621011031621235241837 (by decide) (by decide) (by decide +kernel)
  · exact direct 43853 (by decide) (by decide) (by decide +kernel)
  · exact direct 842891637881 (by decide) (by decide) (by decide +kernel)
  · exact direct 1226058484131401 (by decide) (by decide) (by decide +kernel)
  · exact direct 20943437 (by decide) (by decide) (by decide +kernel)

theorem five_exponent_lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : 283 < n.factorization 5)
    (small : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2*d) ≠ d)
    (res : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+5^(n.factorization 5) → p%3=1)
    (h2 : n.factorization 5 % 4 = 2) : 1202 ≤ n.factorization 5 := by
  let u := n.factorization 5 / 2
  have hu : 1 < u := by dsimp [u]; omega
  have prime := Nat.minFac_prime (by omega : u ≠ 1)
  have hd := Nat.minFac_dvd u
  have lower := large_prime_divisor hn hs small res h2 prime hd
  have ub := Nat.le_of_dvd (by omega : 0 < u) hd
  have lower_u : 601 ≤ u := le_trans lower ub
  dsimp [u] at lower_u
  omega

end FiveIndexExtension

namespace BothTwoExponentBounds

theorem stronger_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (large : 283 < n.factorization 5)
    (sieve : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2*d) ≠ d)
    (roots : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+5^(n.factorization 5) → p%3=1)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    5314 ≤ padicValNat 2 n ∧ 1202 ≤ n.factorization 5 ∧
    (∀ q, q.Prime → q ∣ padicValNat 2 n / 2 → 2657 ≤ q) ∧
    (∀ q, q.Prime → q ∣ n.factorization 5 / 2 → 601 ≤ q) := by
  exact ⟨BinaryIndexExtension.exponent_bound hn hs he ha,
    FiveIndexExtension.five_exponent_lower hn hs large sieve roots he,
    fun _ hq hd => BinaryIndexExtension.index_bound hn hs he ha hq hd,
    fun _ hq hd => FiveIndexExtension.large_prime_divisor hn hs sieve roots he hq hd⟩

end BothTwoExponentBounds
