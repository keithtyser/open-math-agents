import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.BinaryRec

/-! Lower bounds for the binary and quinary exponents in the both-two branch of Erdős 1052.
Masselorc's desk note 260458 excluded binary prime indices below 251. The certificates
below extend that check, using the Cunningham tables, public factor records, and direct
integer searches. The five-exponent proof credits earlier exclusions in its own section.
The binary bounds apply whenever the two exponents are 2 modulo 4 and 5 is the sole
repeated odd prime. The five-exponent bounds use the additional hypotheses of the step. -/

/- Index sieve using the Cunningham Project's Table 2LM (November 2026). -/

namespace EvenTwoLucas

-- The binary-power verifier and its Lucas criterion are from mse-4756846.R1.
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
theorem lucasPrime_1069 : Nat.Prime 1069 := by
  refine prime_from_factors 1069 6 [2, 2, 3, 89]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1231 : Nat.Prime 1231 := by
  refine prime_from_factors 1231 3 [2, 3, 5, 41]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1297 : Nat.Prime 1297 := by
  refine prime_from_factors 1297 10 [2, 2, 2, 2, 3, 3, 3, 3]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1423 : Nat.Prime 1423 := by
  refine prime_from_factors 1423 3 [2, 3, 3, 79]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1567 : Nat.Prime 1567 := by
  refine prime_from_factors 1567 3 [2, 3, 3, 3, 29]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1987 : Nat.Prime 1987 := by
  refine prime_from_factors 1987 2 [2, 3, 331]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2113 : Nat.Prime 2113 := by
  refine prime_from_factors 2113 5 [2, 2, 2, 2, 2, 2, 3, 11]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2887 : Nat.Prime 2887 := by
  refine prime_from_factors 2887 5 [2, 3, 13, 37]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4549 : Nat.Prime 4549 := by
  refine prime_from_factors 4549 6 [2, 2, 3, 379]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_4889 : Nat.Prime 4889 := by
  refine prime_from_factors 4889 3 [2, 2, 2, 13, 47]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_9283 : Nat.Prime 9283 := by
  refine prime_from_factors 9283 2 [2, 3, 7, 13, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_15271 : Nat.Prime 15271 := by
  refine prime_from_factors 15271 11 [2, 3, 5, 509]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_15671 : Nat.Prime 15671 := by
  refine prime_from_factors 15671 13 [2, 5, 1567]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | exact lucasPrime_1567 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_23633 : Nat.Prime 23633 := by
  refine prime_from_factors 23633 5 [2, 2, 2, 2, 7, 211]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_58309 : Nat.Prime 58309 := by
  refine prime_from_factors 58309 6 [2, 2, 3, 43, 113]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_86171 : Nat.Prime 86171 := by
  refine prime_from_factors 86171 7 [2, 5, 7, 1231]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1231 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_94531 : Nat.Prime 94531 := by
  refine prime_from_factors 94531 10 [2, 3, 5, 23, 137]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_122921 : Nat.Prime 122921 := by
  refine prime_from_factors 122921 3 [2, 2, 2, 5, 7, 439]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_189061 : Nat.Prime 189061 := by
  refine prime_from_factors 189061 10 [2, 2, 3, 5, 23, 137]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1681003 : Nat.Prime 1681003 := by
  refine prime_from_factors 1681003 11 [2, 3, 3, 47, 1987]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1987 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_7416361 : Nat.Prime 7416361 := by
  refine prime_from_factors 7416361 11 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 109]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_47392381 : Nat.Prime 47392381 := by
  refine prime_from_factors 47392381 6 [2, 2, 3, 3, 5, 7, 29, 1297]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1297 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_35273039401 : Nat.Prime 35273039401 := by
  refine prime_from_factors 35273039401 7 [2, 2, 2, 3, 3, 5, 5, 47, 293, 1423]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_1423 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_111349165273 : Nat.Prime 111349165273 := by
  refine prime_from_factors 111349165273 5 [2, 2, 2, 3, 47, 61, 331, 4889]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_4889 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_165768537521 : Nat.Prime 165768537521 := by
  refine prime_from_factors 165768537521 3 [2, 2, 2, 2, 5, 47, 2887, 15271]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_2887 | exact lucasPrime_15271 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_773339215189 : Nat.Prime 773339215189 := by
  refine prime_from_factors 773339215189 6 [2, 2, 3, 443, 9283, 15671]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_9283 | exact lucasPrime_15671 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  refine prime_from_factors 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 [2, 2, 3, 3, 3, 5, 11, 29, 31, 41, 43, 71, 113, 127, 281, 283, 86171, 122921, 1681003, 7416361, 47392381, 35273039401, 111349165273, 165768537521]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact lucasPrime_86171 | exact lucasPrime_122921 | exact lucasPrime_1681003 | exact lucasPrime_7416361 | exact lucasPrime_47392381 | exact lucasPrime_35273039401 | exact lucasPrime_111349165273 | exact lucasPrime_165768537521 | decide +kernel


set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1531 : Nat.Prime 1531 := by
  refine prime_from_factors 1531 2 [2, 3, 3, 5, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1609 : Nat.Prime 1609 := by
  refine prime_from_factors 1609 7 [2, 2, 2, 3, 67]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1723 : Nat.Prime 1723 := by
  refine prime_from_factors 1723 3 [2, 3, 7, 41]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1871 : Nat.Prime 1871 := by
  refine prime_from_factors 1871 14 [2, 5, 11, 17]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1873 : Nat.Prime 1873 := by
  refine prime_from_factors 1873 10 [2, 2, 2, 2, 3, 3, 13]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1901 : Nat.Prime 1901 := by
  refine prime_from_factors 1901 2 [2, 2, 5, 5, 19]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1931 : Nat.Prime 1931 := by
  refine prime_from_factors 1931 2 [2, 5, 193]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_1979 : Nat.Prime 1979 := by
  refine prime_from_factors 1979 2 [2, 23, 43]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_3803 : Nat.Prime 3803 := by
  refine prime_from_factors 3803 2 [2, 1901]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_1901 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_5153 : Nat.Prime 5153 := by
  refine prime_from_factors 5153 5 [2, 2, 2, 2, 2, 7, 23]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_7607 : Nat.Prime 7607 := by
  refine prime_from_factors 7607 5 [2, 3803]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_3803 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_44953 : Nat.Prime 44953 := by
  refine prime_from_factors 44953 5 [2, 2, 2, 3, 1873]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_1873 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_55117 : Nat.Prime 55117 := by
  refine prime_from_factors 55117 5 [2, 2, 3, 3, 1531]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_1531 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_2915509 : Nat.Prime 2915509 := by
  refine prime_from_factors 2915509 6 [2, 2, 3, 151, 1609]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_1609 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_8550469 : Nat.Prime 8550469 := by
  refine prime_from_factors 8550469 10 [2, 2, 3, 3, 3, 41, 1931]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_1931 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_28136152951 : Nat.Prime 28136152951 := by
  refine prime_from_factors 28136152951 3 [2, 3, 5, 5, 89, 409, 5153]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_5153 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_136992911173 : Nat.Prime 136992911173 := by
  refine prime_from_factors 136992911173 6 [2, 2, 3, 13, 67, 1723, 7607]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_7607 | exact EvenTwoLucas.lucasPrime_1723 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_6415042872829 : Nat.Prime 6415042872829 := by
  refine prime_from_factors 6415042872829 2 [2, 2, 3, 19, 28136152951]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_28136152951 | decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem lucasPrime_252587078442657646537 : Nat.Prime 252587078442657646537 := by
  refine prime_from_factors 252587078442657646537 7 [2, 2, 2, 3, 829, 1979, 6415042872829]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact EvenTwoLucas.lucasPrime_1979 | exact EvenTwoLucas.lucasPrime_6415042872829 | decide +kernel

end EvenTwoLucas


namespace FiveHalfIndex
open EvenTwoLucas
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3 (constraints divisor_residue)

def direct : List (ℕ × ℕ) := [
  (17, 137),
  (41, 10169),
  (43, 173),
  (59, 1181),
  (67, 269),
  (73, 293),
  (83, 46202197673),
  (97, 389),
  (107, 857),
  (131, 269665073),
  (139, 557),
  (163, 653),
  (179, 31815461),
  (193, 773),
  (211, 95110361),
  (227, 83132849),
  (233, 3108221),
  (241, 15594629),
  (251, 5021),
  (257, 360197837),
  (281, 91568909),
  (307, 1229),
  (313, 42569),
  (331, 589181),
  (337, 5393),
  (347, 2777),
  (353, 541028249071570661),
  (401, 3209),
  (409, 1637),
  (419, 53633),
  (433, 1733),
  (449, 3593),
  (457, 6196333979234679466021864314534473),
  (467, 13453337),
  (491, 3929),
  (499, 1997),
  (521, 16673),
  (523, 8369),
  (547, 67887077),
  (563, 51797),
  (569, 257189),
  (571, 94600997),
  (577, 2309),
  (587, 2434616217281),
  (593, 23360190343863455255753897),
  (601, 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709),
  (617, 86381),
  (619, 2477),
  (641, 62248793),
  (643, 5926025872693688636842717229),
  (659, 5273),
  (673, 2693),
  (683, 4247404264818657138999305956174050798533446150193040233),
  (691, 11057),
  (739, 2957),
  (761, 1567661),
  (769, 1508116661),
  (787, 14121929),
  (809, 6473),
  (811, 5336381),
  (827, 36389),
  (857, 6871169125116761),
  (859, 18970157),
  (881, 292493),
  (883, 3533),
  (907, 267301538121080056247956934369),
  (929, 7433),
  (937, 802073),
  (947, 189401),
  (953, 2809306768001),
  (971, 19421),
  (977, 415313933724293297909),
  (1009, 1291942943772106529500099325194662891337468227487983754043873),
  (1019, 223030353552686687144432969),
  (1033, 4133),
  (1049, 4640777),
  (1051, 92489),
  (1091, 2070456161),
  (1097, 114089),
  (1123, 4493),
  (1129, 4517),
  (1153, 109361035361),
  (1163, 37217),
  (1171, 2384970647060589977),
  (1187, 9497),
  (1193, 55665356141),
  (1201, 2786321),
  (1217, 101979207156581),
  (1249, 529577),
  (1259, 28277141),
  (1283, 790966569629),
  (1289, 10313),
  (1291, 5024694586458429351986046167371826130316951956646312584533),
  (1297, 5189),
  (1307, 684869),
  (1321, 57179215517),
  (1361, 157877),
  (1409, 11273),
  (1427, 713501),
  (1433, 44461655778705001209464244077),
  (1451, 133493),
  (1459, 30277164043193),
  (1481, 3424073),
  (1483, 88843448429056637),
  (1489, 59561),
  (1499, 36123396542237915182866917)]

def exceptions : List ℕ := [11, 19, 89, 113, 137, 283, 379, 443]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma direct_sound {q D : ℕ} (h : (q,D) ∈ direct) :
    D % 2 = 1 ∧ D % 3 = 2 ∧ D % 5 ≠ 0 ∧ D ∣ 4 ^ q + 1 := by
  have ok : direct.all (fun x => decide
      (x.2 % 2 = 1 ∧ x.2 % 3 = 2 ∧ x.2 % 5 ≠ 0 ∧ x.2 ∣ 4 ^ x.1 + 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok _ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma covered {q : ℕ} (hq : q.Prime) (h3 : q ≠ 3) (hr : q % 8 = 1 ∨ q % 8 = 3)
    (hl : q < 1500) : q ∈ exceptions ∨ q ∈ direct.map Prod.fst := by
  let good (x : ℕ) := (x ∈ exceptions ∨ x ∈ direct.map Prod.fst) ∨ x = 1 ∨ x = 3 ∨
    (∃ p ∈ ([3,5,7,11,13,17,19,23,29,31,37] : List ℕ), 1 < p ∧ p < x ∧ p ∣ x)
  have table : ∀ i : Fin 188, good (8*i.val+1) ∧ good (8*i.val+3) := by
    dsimp only [good]
    decide +kernel
  have hi : q / 8 < 188 := by omega
  have h := table ⟨q / 8, hi⟩
  change good (8*(q/8)+1) ∧ good (8*(q/8)+3) at h
  have hg : good q := by
    rcases hr with hr | hr
    · have he : 8*(q/8)+1 = q := by omega
      exact he ▸ h.1
    · have he : 8*(q/8)+3 = q := by omega
      exact he ▸ h.2
  rcases hg with h | h | h | ⟨p, _, h1, hlt, hd⟩
  · exact h
  · exact (hq.ne_one h).elim
  · exact (h3 h).elim
  · rcases hq.eq_one_or_self_of_dvd p hd with hh | hh <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
lemma index_lower {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) :
    1500 < q := by
  by_contra! hl
  have hlt : q < 1500 := by
    by_contra! hh
    have h : q = 1500 := by omega
    exact (by decide : ¬ Nat.Prime 1500) (h ▸ hq)
  let a := padicValNat 2 n
  change q ∣ a/2 at hqu
  change a%4=2 at ha
  have half : 2*(a/2) = a := by omega
  have hu : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have fourPow : 4^(a/2) = 2^a := by rw [show (4:ℕ)=2^2 by decide, ← pow_mul, half]
  obtain ⟨hn3, _, top⟩ := constraints hn hs he ha ha12
  have top4 (p : ℕ) (hp : p.Prime) (hdp : p ∣ 4^(a/2)+1) (hr : p%3 = 2) : p=5 := by
    have hd' : p ∣ 2^a+1 := fourPow ▸ hdp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp hd')
    exact top p hp hp2 hd' hr
  have hres := divisor_residue (a/2) hu top4 q hqu
  have h3 : q ≠ 3 := fun h => hn3 (h ▸ hqu)
  have seedDiv : 4^q+1 ∣ 2^a+1 := by
    rw [← fourPow]
    obtain ⟨k, hk⟩ := hqu
    have hod : Odd k := (Nat.odd_mul.mp (hk ▸ hu)).2
    rw [hk, pow_mul]
    simpa only [one_pow] using hod.nat_add_dvd_pow_add_pow (4^q) 1
  rcases covered hq h3 hres hlt with hlist | hlist
  · obtain ⟨hP, _, E⟩ := setup hn hs
    obtain ⟨close, mem, uniq, exclusive, _, sqSucc, seed5, _⟩ := facts hP (hK5 _) E
    have seedD (p : ℕ) (h : p ∣ 4^q+1) := h.trans seedDiv
    let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5}:Finset ℕ))
    have born (p : ℕ) (hp : p.Prime) (hnp : p ≠ 2 ∧ p ≠ 5) (hd : p ∣ 4^q+1) : p ∈ P :=
      mem p hp hnp.1 (by simpa using hnp.2) (seedD p hd)
    have down (p r : ℕ) (hp : p ∈ P) (hr : r.Prime) (hne : r ≠ 2 ∧ r ≠ 5) (hd : r ∣ p+1) : r ∈ P :=
      close r hr hne.1 (by simpa using hne.2) p hp hd
    have conflict7 (p : ℕ) (hp : p ∈ P) (hpn : p ≠ 13) (hd : 7 ∣ p+1) : False := by
      have mem13 := seed5 13 (by decide) (by decide) (by decide)
        ((show 13 ∣ 1+5^2 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=5) he))
      exact hpn (uniq 7 (by decide) (by decide) (by decide) p hp 13 mem13 hd (by decide))
    have square (r p : ℕ) (hr : r.Prime) (hnr : r ≠ 2 ∧ r ≠ 5)
        (hp : p ∈ P) (hd : r*r ∣ p+1) : False := sqSucc r hr hnr.1 (by simpa using hnr.2) p hp hd
    simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := born 2113 lucasPrime_2113 (by decide) (by decide +kernel)
      exact conflict7 2113 h0 (by decide) (by decide)
    · have h0 := born 457 (by decide) (by decide) (by decide +kernel)
      exact exclusive 229 (by decide) (by decide) (by decide) (seedD 229 (by decide +kernel)) 457 h0 (by decide)
    · have h0 := born 1069 lucasPrime_1069 (by decide) (by decide +kernel)
      have h1 := down 1069 107 h0 (by decide) (by decide) (by decide +kernel)
      exact square 3 107 (by decide) (by decide) h1 (by decide)
    · have h0 := born 58309 lucasPrime_58309 (by decide) (by decide +kernel)
      exact square 7 58309 (by decide) (by decide) h0 (by decide)
    · have h0 := born 189061 lucasPrime_189061 (by decide) (by decide +kernel)
      have h1 := down 189061 94531 h0 lucasPrime_94531 (by decide) (by decide +kernel)
      have h2 := down 94531 23633 h1 lucasPrime_23633 (by decide) (by decide +kernel)
      exact square 3 23633 (by decide) (by decide) h2 (by decide)
    · have h0 := born 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 lucasPrime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide) (by decide +kernel)
      have h1 := down 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 449 h0 (by decide) (by decide) (by decide +kernel)
      exact square 3 449 (by decide) (by decide) h1 (by decide)
    · have h0 := born 4549 lucasPrime_4549 (by decide) (by decide +kernel)
      exact conflict7 4549 h0 (by decide) (by decide)
    · have h0 := born 773339215189 lucasPrime_773339215189 (by decide) (by decide +kernel)
      exact square 37 773339215189 (by decide) (by decide) h0 (by decide)

  · obtain ⟨⟨k, D⟩, hr, hk⟩ := List.mem_map.mp hlist
    change k=q at hk
    subst k
    obtain ⟨hodd,hmod,hfive,hd⟩ := direct_sound hr
    obtain ⟨r, hr, hrd, hrm⟩ := exists_prime_mod3 D hmod
    have hro : r ≠ 2 := by rintro rfl; omega
    have hrf : r ≠ 5 := by rintro rfl; omega
    exact hrf (top r hr hro (hrd.trans (hd.trans seedDiv)) hrm)

end FiveHalfIndex

namespace FiveHalfIndex

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3 (constraints divisor_residue)

lemma prime_gap {q : ℕ} (hq : q.Prime) (hl : 1500 < q) (hr : q % 8 = 1 ∨ q % 8 = 3) :
    1523 ≤ q := by
  by_contra! h
  have t : ∀ i : Fin 22, (1501+i.val) % 8 = 1 ∨ (1501+i.val) % 8 = 3 →
      ¬ Nat.Prime (1501+i.val) := by decide +kernel
  have hqeq : 1501 + (q-1501) = q := by omega
  have hbad := t ⟨q-1501, by omega⟩
  change (1501+(q-1501)) % 8 = 1 ∨ (1501+(q-1501)) % 8 = 3 → ¬ Nat.Prime (1501+(q-1501)) at hbad
  rw [hqeq] at hbad
  exact hbad hr hq

lemma prime_index_at_least {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) :
    1523 ≤ q := by
  apply prime_gap hq (index_lower hn hs he ha ha12 hq hqu)
  let a := padicValNat 2 n
  change q ∣ a/2 at hqu
  change a%4=2 at ha
  have half : 2*(a/2) = a := by omega
  have hu : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have fourPow : 4^(a/2) = 2^a := by rw [show (4:ℕ)=2^2 by decide, ← pow_mul, half]
  obtain ⟨_, _, top⟩ := constraints hn hs he ha ha12
  refine divisor_residue (a/2) hu ?_ q hqu
  intro p hp hd hr
  have hd' : p ∣ 2^a+1 := fourPow ▸ hd
  apply top p hp _ hd' hr
  rintro rfl
  exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp hd')

lemma half_not_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    1 < padicValNat 2 n / 2 := by
  by_contra! hsmall
  have htwo : padicValNat 2 n = 2 := by omega
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, _, E⟩ := setup hn hs
  obtain ⟨close, _, _, _, _, _, core, _⟩ := facts hP (hK5 _) E
  have h13 := core 13 (by decide) (by decide) (by decide)
    ((show 13 ∣ 1+5^2 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=5) he))
  have h7 : 7 ∈ P := close 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h8 : 8 ∣ ∏ p ∈ P, (p+1) := Finset.dvd_prod_of_mem (fun p => p+1) h7
  have hodd : Odd (5 ^ e : ℕ) := (by decide : Odd (5 : ℕ)).pow
  have h2 : 2 ∣ 1 + 5 ^ e := by have := Nat.odd_iff.mp hodd; omega
  have h16 : 8 * 2 ∣ (2 ^ 2 + 1) * (1 + 5^e) * ∏ p ∈ P, (p+1) := by
    rw [mul_assoc]
    exact (mul_dvd_mul h2 h8).mul_left _
  rw [htwo] at E
  change (2 ^ 2 + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
    2 ^ (2 + 1) * 5 ^ e * ∏ p ∈ P, p at E
  rw [E, mul_assoc] at h16
  have hbad : 2 ∣ 5 ^ e * ∏ p ∈ P, p :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) h16
  rcases Nat.prime_two.dvd_mul.mp hbad with h5 | hPr
  · have := Nat.prime_two.dvd_of_dvd_pow h5
    omega
  · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hPr
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm

theorem exponent_at_least_3046 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) : 3046 ≤ padicValNat 2 n := by
  have hu := half_not_one hn hs he ha
  obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (by omega : padicValNat 2 n / 2 ≠ 1)
  have hsmall := Nat.le_of_dvd (by omega : 0 < padicValNat 2 n / 2) hqu
  have hlarge := prime_index_at_least hn hs he ha ha12 hq hqu
  omega

end FiveHalfIndex

namespace FiveHalfExtended
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3 (constraints divisor_residue)

lemma exclude_direct {q : ℕ} (top : ∀ p : ℕ, p.Prime → p ∣ 4^q+1 → p%3=2 → p=5)
    (D : ℕ) (_ho : D%2=1) (hm : D%3=2) (hf : D%5≠0) (hd : D ∣ 4^q+1) : False := by
  obtain ⟨p,hp,hD,hr⟩ := exists_prime_mod3 D hm
  have h5 := top p hp (hD.trans hd) hr
  subst p
  exact hf (Nat.mod_eq_zero_of_dvd hD)

def direct : List (ℕ × ℕ) := [
  (1523, 108020109149),
  (1553, 16733127737),
  (1571, 691241),
  (1579, 6317),
  (1601, 12809),
  (1619, 12953),
  (1627, 45557),
  (1657, 26513),
  (1667, 38180969),
  (1697, 13577),
  (1699, 67961),
  (1721, 96377),
  (1747, 27953),
  (1753, 7013),
  (1777, 7109),
  (1787, 264375929),
  (1801, 23233706849),
  (1811, 14489),
  (1867, 4382669950152869),
  (1889, 30979601),
  (1907, 948679334770882116578007929),
  (1913, 1591150987961),
  (1987, 7949),
  (1993, 1299437)]

def special : List ℕ := [1531, 1609, 1723, 1873, 1931, 1979]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma direct_sound {q D : ℕ} (h : (q,D) ∈ direct) :
    D%2=1 ∧ D%3=2 ∧ D%5≠0 ∧ D ∣ 4^q+1 := by
  have valid : direct.all (fun x => decide (x.2%2=1 ∧ x.2%3=2 ∧ x.2%5≠0 ∧ x.2 ∣ 4^x.1+1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp valid _ h)

lemma conditions {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) :
    (q % 8 = 1 ∨ q % 8 = 3) ∧ (4^q+1 ∣ 2^(padicValNat 2 n)+1) ∧
    (∀ p : ℕ, p.Prime → p ∣ 4^q+1 → p%3=2 → p=5) := by
  let a := padicValNat 2 n
  change q ∣ a/2 at hqu
  change a%4=2 at ha
  have half : 2*(a/2) = a := by omega
  have hu : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have fourPow : 4^(a/2) = 2^a := by rw [show (4:ℕ)=2^2 by decide, ← pow_mul, half]
  obtain ⟨_, _, top⟩ := constraints hn hs he ha ha12
  have top4 (p : ℕ) (hp : p.Prime) (h : p ∣ 4^(a/2)+1) (hr : p%3=2) : p=5 := by
    have h' : p ∣ 2^a+1 := fourPow ▸ h
    apply top p hp _ h' hr
    rintro rfl
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp h')
  have sd : 4^q+1 ∣ 4^(a/2)+1 := by
    obtain ⟨k,hk⟩ := hqu
    have hod : Odd k := (Nat.odd_mul.mp (hk ▸ hu)).2
    rw [hk, pow_mul]
    simpa only [one_pow] using hod.nat_add_dvd_pow_add_pow (4^q) 1
  exact ⟨divisor_residue _ hu top4 q hqu, fourPow ▸ sd, fun p hp hd hr => top4 p hp (hd.trans sd) hr⟩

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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · have hp := born 55117 EvenTwoLucas.lucasPrime_55117 (by decide) (by decide +kernel)
      exact bad7 55117 hp (by decide) (by decide)
    · have hp := born 2915509 EvenTwoLucas.lucasPrime_2915509 (by decide) (by decide +kernel)
      exact bad13 2915509 hp (by decide)
    · have hp := born 136992911173 EvenTwoLucas.lucasPrime_136992911173 (by decide) (by decide +kernel)
      exact bad7 136992911173 hp (by decide) (by decide)
    · have hp := born 44953 EvenTwoLucas.lucasPrime_44953 (by decide) (by decide +kernel)
      exact bad13 44953 hp (by decide)
    · have hp := born 8550469 EvenTwoLucas.lucasPrime_8550469 (by decide) (by decide +kernel)
      have hr := close 1871 EvenTwoLucas.lucasPrime_1871 (by decide) (by decide) 8550469 hp (by decide)
      exact square 3 (by decide +kernel) (by decide) (by decide) 1871 hr (by decide)
    · have hp := born 252587078442657646537 EvenTwoLucas.lucasPrime_252587078442657646537 (by decide) (by decide +kernel)
      have hr := close 197 (by decide +kernel) (by decide) (by decide) 252587078442657646537 hp (by decide)
      exact square 3 (by decide +kernel) (by decide) (by decide) 197 hr (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma contiguous {q : ℕ} (hq : q.Prime) (hr : q%8=1 ∨ q%8=3) (lo : 1523 ≤ q) (hi : q < 2003) :
    q ∈ direct.map Prod.fst ++ special := by
  let covered (z : ℕ) := z < 1523 ∨ 2003 ≤ z ∨ z ∈ direct.map Prod.fst ++ special ∨ ¬ z.Prime
  have t : ∀ i : Fin 61, covered (8*(190+i.val)+1) ∧ covered (8*(190+i.val)+3) := by
    dsimp only [covered]
    decide +kernel
  have hb : q/8-190 < 61 := by omega
  have h := t ⟨q/8-190, hb⟩
  change covered (8*(190+(q/8-190))+1) ∧ covered (8*(190+(q/8-190))+3) at h
  have hq' : covered q := by
    rcases hr with hr | hr
    · have h1 : 8*(190+(q/8-190))+1=q := by omega
      exact h1 ▸ h.1
    · have h3 : 8*(190+(q/8-190))+3=q := by omega
      exact h3 ▸ h.2
  rcases hq' with hlt | hge | ok | bad
  · omega
  · omega
  · exact ok
  · exact (bad hq).elim

theorem prime_index_at_least {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) : 2003 ≤ q := by
  by_contra! hi
  have lo := FiveHalfIndex.prime_index_at_least hn hs he ha ha12 hq hqu
  have hr := (conditions hn hs he ha ha12 hq hqu).1
  exact excluded hn hs he ha ha12 hq hqu (contiguous hq hr lo hi)

theorem exponent_at_least {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (ha12 : padicValNat 2 n % 12 ≠ 6) : 4006 ≤ padicValNat 2 n := by
  have hu := FiveHalfIndex.half_not_one hn hs he ha
  obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd (by omega : padicValNat 2 n / 2 ≠ 1)
  have hl := Nat.le_of_dvd (by omega : 0 < padicValNat 2 n / 2) hqu
  have hb := prime_index_at_least hn hs he ha ha12 hq hqu
  omega

end FiveHalfExtended

namespace FiveHalfExtended

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- A common factor 13 in the two power sums would occur twice in the unitary divisor product. -/
theorem no_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) : padicValNat 2 n % 12 ≠ 6 := by
  intro ha
  obtain ⟨hP, _, E⟩ := setup hn hs
  have hd := one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 2) he
  have ha13 := (show 13 ∣ 2 ^ 6 + 1 by decide).trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.tpd (d := 6) ha)
  have he13 := (show 13 ∣ 1 + 5 ^ 2 by decide).trans hd
  exact S_sq hP (hK5 _) E (by decide : Nat.Prime 13) (by decide) (by decide)
    ((mul_dvd_mul ha13 he13).mul_right _)

theorem index_bound {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (hq : q.Prime) (hqu : q ∣ padicValNat 2 n / 2) : 2003 ≤ q :=
  prime_index_at_least hn hs he ha (no_six hn hs he) hq hqu

theorem exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    4006 ≤ padicValNat 2 n :=
  exponent_at_least hn hs he ha (no_six hn hs he)

end FiveHalfExtended

/- The prime divisors of half the exponent of five are at least 503.
The residue witnesses for exponents below 600 come from Cunningham Table 5+.
The remaining witnesses come from FactorDB or direct modular search.
The seed and collision arguments use the reductions of adammcarter and PianothShaveck.
The earlier 207-class sieve is PR 46065. MacChan1203 proved the exponent-334 exclusion.
-/

namespace FiveHalfIndex

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem pr33785736526908173 : Nat.Prime 33785736526908173 := by
  refine lucas_primality 33785736526908173 (2 : ZMod 33785736526908173) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 33785736526908173-1 = ([2^2, 17^1, 28927^1, 65629^1, 261713^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr49701926718842398034917 : Nat.Prime 49701926718842398034917 := by
  refine lucas_primality 49701926718842398034917 (2 : ZMod 49701926718842398034917) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 49701926718842398034917-1 = ([2^2, 3^1, 7^1, 83^1, 211^1, 33785736526908173^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr33785736526908173).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr951997 : Nat.Prime 951997 := by
  refine lucas_primality 951997 (2 : ZMod 951997) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 951997-1 = ([2^2, 3^1, 79333^1] : List ℕ).prod by decide] at hd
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

theorem pr27788792431 : Nat.Prime 27788792431 := by
  refine lucas_primality 27788792431 (3 : ZMod 27788792431) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 27788792431-1 = ([2^1, 3^1, 5^1, 7^1, 139^1, 951997^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr951997).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr267185900167 : Nat.Prime 267185900167 := by
  refine lucas_primality 267185900167 (3 : ZMod 267185900167) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 267185900167-1 = ([2^1, 3^1, 138869^1, 320669^1] : List ℕ).prod by decide] at hd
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

theorem pr166730714170299504155099513 : Nat.Prime 166730714170299504155099513 := by
  refine lucas_primality 166730714170299504155099513 (3 : ZMod 166730714170299504155099513) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 166730714170299504155099513-1 = ([2^3, 7^1, 401^1, 27788792431^1, 267185900167^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr27788792431).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr267185900167).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr16682721313249361967072668559607434769 : Nat.Prime 16682721313249361967072668559607434769 := by
  refine lucas_primality 16682721313249361967072668559607434769 (17 : ZMod 16682721313249361967072668559607434769) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 16682721313249361967072668559607434769-1 = ([2^4, 3^2, 7^1, 31^1, 83^1, 173^1, 223^1, 166730714170299504155099513^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr166730714170299504155099513).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr884003 : Nat.Prime 884003 := by
  refine lucas_primality 884003 (2 : ZMod 884003) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 884003-1 = ([2^1, 7^1, 233^1, 271^1] : List ℕ).prod by decide] at hd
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

theorem pr75382921 : Nat.Prime 75382921 := by
  refine lucas_primality 75382921 (14 : ZMod 75382921) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 75382921-1 = ([2^3, 3^3, 5^1, 223^1, 313^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr106053317 : Nat.Prime 106053317 := by
  refine lucas_primality 106053317 (2 : ZMod 106053317) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 106053317-1 = ([2^2, 1061^1, 24989^1] : List ℕ).prod by decide] at hd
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

theorem pr127623647 : Nat.Prime 127623647 := by
  refine lucas_primality 127623647 (5 : ZMod 127623647) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 127623647-1 = ([2^1, 19^1, 839^1, 4003^1] : List ℕ).prod by decide] at hd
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

theorem pr5615440469 : Nat.Prime 5615440469 := by
  refine lucas_primality 5615440469 (2 : ZMod 5615440469) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 5615440469-1 = ([2^2, 11^1, 127623647^1] : List ℕ).prod by decide] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr127623647).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr505981162067068145908227086733253 : Nat.Prime 505981162067068145908227086733253 := by
  refine lucas_primality 505981162067068145908227086733253 (2 : ZMod 505981162067068145908227086733253) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 505981162067068145908227086733253-1 = ([2^2, 3^1, 337^1, 547^1, 1549^1, 247957^1, 106053317^1, 5615440469^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr106053317).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr5615440469).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr72670906717 : Nat.Prime 72670906717 := by
  refine lucas_primality 72670906717 (2 : ZMod 72670906717) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 72670906717-1 = ([2^2, 3^1, 19^1, 229^1, 359^1, 3877^1] : List ℕ).prod by decide] at hd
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

theorem pr92462329 : Nat.Prime 92462329 := by
  refine lucas_primality 92462329 (13 : ZMod 92462329) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 92462329-1 = ([2^3, 3^2, 7^1, 383^1, 479^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr9246233 : Nat.Prime 9246233 := by
  refine lucas_primality 9246233 (3 : ZMod 9246233) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 9246233-1 = ([2^3, 17^1, 67987^1] : List ℕ).prod by decide] at hd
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

theorem pr701791 : Nat.Prime 701791 := by
  refine lucas_primality 701791 (12 : ZMod 701791) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 701791-1 = ([2^1, 3^1, 5^1, 149^1, 157^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr10888989157 : Nat.Prime 10888989157 := by
  refine lucas_primality 10888989157 (2 : ZMod 10888989157) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 10888989157-1 = ([2^2, 3^2, 431^1, 701791^1] : List ℕ).prod by decide] at hd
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
  · rw [(Nat.prime_dvd_prime_iff_eq hq pr701791).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem pr107542081 : Nat.Prime 107542081 := by
  refine lucas_primality 107542081 (14 : ZMod 107542081) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 107542081-1 = ([2^6, 3^6, 5^1, 461^1] : List ℕ).prod by decide] at hd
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

set_option exponentiation.threshold 1100 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem large_prime_divisor {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (small : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2*d) ≠ d)
    (res : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+5^(n.factorization 5) → p%3=1)
    (h2 : n.factorization 5 % 4 = 2) (qp : q.Prime) (qd : q ∣ n.factorization 5 / 2) :
    503 ≤ q := by
  let e := n.factorization 5
  change e%4=2 at h2
  change q ∣ e/2 at qd
  have rem : (e/2) % (2*q) = q := mod_of_dvd_odd qd (by omega)
  have cls : e % (2*(2*q)) = 2*q := by
    calc e % (2*(2*q)) = (2*(e/2)) % (2*(2*q)) := by congr 1; omega
         _ = 2*q := by rw [Nat.mul_mod_mul_left, rem]
  have not_two : q ≠ 2 := by rintro rfl; omega
  have lo := qp.two_le
  by_contra! small_q
  by_cases low : q ≤ 141
  · exact small (2*q) (by omega) (by omega) (by omega) cls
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
  have list : ∀ j : Fin 503, 141 < j.val → Nat.Prime j.val → j.val ∈ ([149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ) := by decide +kernel
  have in_list := list ⟨q, by omega⟩ (by simpa using Nat.lt_of_not_ge low) qp
  change q ∈ ([149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ) at in_list
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at in_list
  rcases in_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact direct 52509417634810887468425272956814828347615306977561 (by decide) (by decide) (by decide +kernel)
  · exact direct 7853 (by decide) (by decide) (by decide +kernel)
  · exact direct 2728963224457842822106715175371794633135479952758694827622631951336401498830595178459933 (by decide) (by decide) (by decide +kernel)
  · exact direct 653 (by decide) (by decide) (by decide +kernel)
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3.no_odd_multiple_334 res cls
  · exact direct 3379037 (by decide) (by decide) (by decide +kernel)
  · exact direct 12227975198457533 (by decide) (by decide) (by decide +kernel)
  · exact direct 2533277 (by decide) (by decide) (by decide +kernel)
  · exact direct 1053557 (by decide) (by decide) (by decide +kernel)
  · exact direct 773 (by decide) (by decide) (by decide +kernel)
  · exact direct 168565108839546843599332960034300611817889542621431425201409954169 (by decide) (by decide) (by decide +kernel)
  · exact direct 797 (by decide) (by decide) (by decide +kernel)
  · have P49701926718842398034917 := seed 49701926718842398034917 pr49701926718842398034917 (by decide) (by decide) ((show 49701926718842398034917∣1+5^(422:ℕ) by decide +kernel).trans hd)
    exact overlap 13 (by decide) (by decide) (by decide) d13 49701926718842398034917 P49701926718842398034917 (by decide)
  · have P16682721313249361967072668559607434769 := seed 16682721313249361967072668559607434769 pr16682721313249361967072668559607434769 (by decide) (by decide) ((show 16682721313249361967072668559607434769∣1+5^(446:ℕ) by decide +kernel).trans hd)
    have P884003 := nextP 884003 pr884003 (by decide) (by decide) 16682721313249361967072668559607434769 P16682721313249361967072668559607434769 (by decide)
    have P11 := nextP 11 (by norm_num) (by decide) (by decide) 884003 P884003 (by decide)
    exact (by decide : 11≠884003) (unique 3 (by norm_num) (by decide) (by decide) 11 P11 884003 P884003 (by decide) (by decide))
  · exact direct 28223162330477 (by decide) (by decide) (by decide +kernel)
  · exact direct 58478290641569 (by decide) (by decide) (by decide +kernel)
  · exact direct 402540984648503528488454011551383318201 (by decide) (by decide) (by decide +kernel)
  · exact direct 267916133 (by decide) (by decide) (by decide +kernel)
  · exact direct 934844161474657373 (by decide) (by decide) (by decide +kernel)
  · exact direct 32225721612033377081 (by decide) (by decide) (by decide +kernel)
  · exact direct 957628423318361 (by decide) (by decide) (by decide +kernel)
  · exact direct 24978689 (by decide) (by decide) (by decide +kernel)
  · exact direct 721997 (by decide) (by decide) (by decide +kernel)
  · have P139837 := seed 139837 (by norm_num) (by decide) (by decide) ((show 139837∣1+5^(542:ℕ) by decide +kernel).trans hd)
    have P2411 := nextP 2411 (by norm_num) (by decide) (by decide) 139837 P139837 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 2411 P2411 (by decide)
  · exact direct 39443693 (by decide) (by decide) (by decide +kernel)
  · exact direct 272009 (by decide) (by decide) (by decide +kernel)
  · exact direct 13231340117 (by decide) (by decide) (by decide +kernel)
  · exact direct 306024437 (by decide) (by decide) (by decide +kernel)
  · exact direct 21817877 (by decide) (by decide) (by decide +kernel)
  · exact direct 446597 (by decide) (by decide) (by decide +kernel)
  · have P75382921 := seed 75382921 pr75382921 (by decide) (by decide) ((show 75382921∣1+5^(626:ℕ) by decide +kernel).trans hd)
    have P240073 := nextP 240073 (by norm_num) (by decide) (by decide) 75382921 P75382921 (by decide)
    have P17 := nextP 17 (by norm_num) (by decide) (by decide) 240073 P240073 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 17 P17 (by decide)
  · exact direct 147089 (by decide) (by decide) (by decide +kernel)
  · exact direct 13241 (by decide) (by decide) (by decide +kernel)
  · have P505981162067068145908227086733253 := seed 505981162067068145908227086733253 pr505981162067068145908227086733253 (by decide) (by decide) ((show 505981162067068145908227086733253∣1+5^(674:ℕ) by decide +kernel).trans hd)
    have P65719 := nextP 65719 (by norm_num) (by decide) (by decide) 505981162067068145908227086733253 P505981162067068145908227086733253 (by decide)
    have P53 := nextP 53 (by norm_num) (by decide) (by decide) 65719 P65719 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 53 P53 (by decide)
  · exact direct 27843281 (by decide) (by decide) (by decide +kernel)
  · exact direct 1534325453 (by decide) (by decide) (by decide +kernel)
  · exact direct 236074365365859253218295757 (by decide) (by decide) (by decide +kernel)
  · have P72670906717 := seed 72670906717 pr72670906717 (by decide) (by decide) ((show 72670906717∣1+5^(718:ℕ) by decide +kernel).trans hd)
    have P647 := nextP 647 (by norm_num) (by decide) (by decide) 72670906717 P72670906717 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 647 P647 (by decide)
  · have P44041 := seed 44041 (by norm_num) (by decide) (by decide) ((show 44041∣1+5^(734:ℕ) by decide +kernel).trans hd)
    exact square 19 (by norm_num) (by decide) (by decide) 44041 P44041 (by decide)
  · exact direct 1493 (by decide) (by decide) (by decide +kernel)
  · exact direct 1118454773 (by decide) (by decide) (by decide +kernel)
  · have P92462329 := seed 92462329 pr92462329 (by decide) (by decide) ((show 92462329∣1+5^(766:ℕ) by decide +kernel).trans hd)
    have P9246233 := nextP 9246233 pr9246233 (by decide) (by decide) 92462329 P92462329 (by decide)
    have P97 := nextP 97 (by norm_num) (by decide) (by decide) 9246233 P9246233 (by decide)
    exact square 7 (by norm_num) (by decide) (by decide) 97 P97 (by decide)
  · exact direct 50860525086303468764440444518260539013 (by decide) (by decide) (by decide +kernel)
  · exact direct 62578065863077049 (by decide) (by decide) (by decide +kernel)
  · exact direct 388169 (by decide) (by decide) (by decide +kernel)
  · exact direct 1637 (by decide) (by decide) (by decide +kernel)
  · exact direct 33521 (by decide) (by decide) (by decide +kernel)
  · exact direct 123851733321169284029933 (by decide) (by decide) (by decide +kernel)
  · have P10888989157 := seed 10888989157 pr10888989157 (by decide) (by decide) ((show 10888989157∣1+5^(862:ℕ) by decide +kernel).trans hd)
    have P17 := nextP 17 (by norm_num) (by decide) (by decide) 10888989157 P10888989157 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 17 P17 (by decide)
  · exact direct 1733 (by decide) (by decide) (by decide +kernel)
  · exact direct 483689714630305409 (by decide) (by decide) (by decide +kernel)
  · exact direct 24809 (by decide) (by decide) (by decide +kernel)
  · exact direct 844121 (by decide) (by decide) (by decide +kernel)
  · exact direct 582084557 (by decide) (by decide) (by decide +kernel)
  · have P107542081 := seed 107542081 pr107542081 (by decide) (by decide) ((show 107542081∣1+5^(922:ℕ) by decide +kernel).trans hd)
    have P89 := nextP 89 (by norm_num) (by decide) (by decide) 107542081 P107542081 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 89 P89 (by decide)
  · exact direct 246317 (by decide) (by decide) (by decide +kernel)
  · exact direct 765881 (by decide) (by decide) (by decide +kernel)
  · exact direct 5705849 (by decide) (by decide) (by decide +kernel)
  · exact direct 37013 (by decide) (by decide) (by decide +kernel)
  · exact direct 3929 (by decide) (by decide) (by decide +kernel)
  · exact direct 1997 (by decide) (by decide) (by decide +kernel)

theorem five_exponent_lower {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : 283 < n.factorization 5)
    (small : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2*d) ≠ d)
    (res : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+5^(n.factorization 5) → p%3=1)
    (h2 : n.factorization 5 % 4 = 2) : 1006 ≤ n.factorization 5 := by
  let u := n.factorization 5 / 2
  have hu : 1 < u := by dsimp [u]; omega
  have prime := Nat.minFac_prime (by omega : u ≠ 1)
  have hd := Nat.minFac_dvd u
  have lower := large_prime_divisor hn hs small res h2 prime hd
  have ub := Nat.le_of_dvd (by omega : 0 < u) hd
  have lower_u : 503 ≤ u := le_trans lower ub
  dsimp [u] at lower_u
  omega

end FiveHalfIndex

namespace BothTwoExponentBounds

theorem bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (large : 283 < n.factorization 5)
    (sieve : ∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2*d) ≠ d)
    (roots : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+5^(n.factorization 5) → p%3=1)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    4006 ≤ padicValNat 2 n ∧ 1006 ≤ n.factorization 5 ∧
    (∀ q, q.Prime → q ∣ padicValNat 2 n / 2 → 2003 ≤ q) ∧
    (∀ q, q.Prime → q ∣ n.factorization 5 / 2 → 503 ≤ q) := by
  exact ⟨FiveHalfExtended.exponent_bound hn hs he ha,
    FiveHalfIndex.five_exponent_lower hn hs large sieve roots he,
    fun _ hq hd => FiveHalfExtended.index_bound hn hs he ha hq hd,
    fun _ hq hd => FiveHalfIndex.large_prime_divisor hn hs sieve roots he hq hd⟩

end BothTwoExponentBounds
