import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.BinaryRec

/-! Odd divisors of half the binary exponent can be excluded at composite indices.
The modulo-three seed obstruction is from MacChan1203's reduction. The modular
power verifier uses the binary recursion in the project's mse-4756846.R1 proof. -/

namespace OMA.CompositeIndex1052

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3 (constraints)

private theorem no_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) : padicValNat 2 n % 12 ≠ 6 := by
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 in
  intro ha
  obtain ⟨hP, _, E⟩ := setup hn hs
  have hd := one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) he
  have ha13 := (show 13 ∣ 2^6+1 by decide).trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.tpd (d:=6) ha)
  have he13 := (show 13 ∣ 1+5^2 by decide).trans hd
  exact S_sq hP (hK5 _) E (by decide : Nat.Prime 13) (by decide) (by decide)
    ((mul_dvd_mul ha13 he13).mul_right _)

theorem excluded_divisor {n d D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (h3 : D%3=2) (h5 : D%5≠0) (hd : D ∣ 4^d+1) : ¬d ∣ padicValNat 2 n/2 := by
  intro hu
  let a := padicValNat 2 n
  change d ∣ a/2 at hu
  change a%4=2 at ha
  obtain ⟨v,hv⟩ := hu
  have odd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have ov := (Nat.odd_mul.mp (hv ▸ odd)).2
  have lift : 4^d+1 ∣ 2^a+1 := by
    have ea : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide, ←pow_mul,show 2*(a/2)=a by omega]
    rw [←ea,hv,pow_mul]
    simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (4^d) 1
  obtain ⟨p,hp,dp,pm⟩ := exists_prime_mod3 D h3
  have born := (dp.trans hd).trans lift
  have ne : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp born)
  have eq := (constraints hn hs he ha (no_six hn hs he)).2.2 p hp ne born pm
  exact h5 (Nat.mod_eq_zero_of_dvd (eq ▸ dp))

/-- When d is odd and 4d+1 is prime, 4d+1 divides 4^d+1 by the quadratic character of 2. -/
theorem prime_linear_factor {d : ℕ} (ho : Odd d) (hp : Nat.Prime (4*d+1)) :
    4*d+1 ∣ 4^d+1 := by
  let p := 4*d+1
  let : Fact p.Prime := ⟨hp⟩
  have odd := Nat.odd_iff.mp ho
  have h8 : p%8=5 := by dsimp [p]; omega
  have nqr : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show p%2=1 by omega,h8]
  have half : (2:ZMod p)^(p/2)= -1 := by
    have h := legendreSym.eq_pow p (2:ℤ)
    rw [nqr] at h
    exact_mod_cast h.symm
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  rw [show (4 : ZMod p)=2^2 by norm_num,←pow_mul,show 2*d=p/2 by dsimp [p]; omega,half]
  simp

theorem forbidden_prime_linear {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2)
    (h1 : 1<d) (ho : Odd d) (h3 : d%3=1) (hp : Nat.Prime (4*d+1)) :
    ¬d ∣ padicValNat 2 n/2 := by
  apply excluded_divisor hn hs he ha (D:=4*d+1) (by omega) _ (prime_linear_factor ho hp)
  intro h
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h)
  omega

private def modPower (a n m : ℕ) : ℕ := Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
  (fun b _ t => (if b then a * (t*t) else t*t) % m) n

private theorem cast_modPower (a n m : ℕ) : (modPower a n m : ZMod m) = (a:ZMod m)^n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower,ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1%m)*(1%m))%m=1%m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a*(modPower a n m * modPower a n m) else modPower a n m * modPower a n m)%m : ℕ) : ZMod m) = (a:ZMod m)^(n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit,two_mul,pow_add,ih]
    · simp [Nat.bit,pow_add,ih,mul_comm,pow_mul,pow_two]

private theorem check_factor {d m : ℕ} (eq : modPower 4 d m + 1 = m) : m ∣ 4^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ m).mp
  have h := congrArg (fun x : ℕ => (x:ZMod m)) eq
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,
    ZMod.natCast_self,cast_modPower] using h

theorem square_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    ¬2657^2 ∣ padicValNat 2 n/2 ∧ ¬2659^2 ∣ padicValNat 2 n/2 :=
  ⟨excluded_divisor hn hs he ha (D:=28238597) (by decide) (by decide) (check_factor (by decide +kernel)),
   excluded_divisor hn hs he ha (D:=1640305193) (by decide) (by decide) (check_factor (by decide +kernel))⟩

theorem multiplicity_at_most_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    (padicValNat 2 n/2).factorization 2657 ≤ 1 ∧
    (padicValNat 2 n/2).factorization 2659 ≤ 1 := by
  have small (q : ℕ) (pr : q.Prime) (sq : ¬ q^2 ∣ padicValNat 2 n/2) :
      (padicValNat 2 n/2).factorization q ≤ 1 := by
    by_contra! h
    exact sq ((pr.pow_dvd_iff_le_factorization (by omega : padicValNat 2 n/2 ≠ 0)).mpr h)
  obtain ⟨s,t⟩ := square_exclusions hn hs he ha
  exact ⟨small _ (by decide +kernel) s,small _ (by decide +kernel) t⟩

end OMA.CompositeIndex1052
