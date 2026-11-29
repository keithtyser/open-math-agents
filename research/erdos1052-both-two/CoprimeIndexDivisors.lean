import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R2

/-!
# Coprimality of the two half-indices and their seed factors

The odd-prime square lift also appears as `UnitaryExponent.common_prime_square`
in the registered sibling ending H1.R1.H2.R2. Here we use the quotient
congruence of @adammcarter to keep the proof in the H2 ancestor. The
exclusion of 5 from the binary index uses the 13/41 collision of the sibling
ending H1.R3.
-/

namespace OMA.HalfIndexCoprime
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_quot_mod one_add_pow_dvd_of_odd_mul prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

theorem odd_prime_square {p b k : ℕ} (hp : p.Prime) (odd : Odd p)
    (pk : p ∣ k) (hd : p ∣ b^k+1) : p^2 ∣ b^k+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,rfl⟩ := pk
  rw [Nat.mul_comm p j,pow_mul] at hd ⊢
  let x := b^j
  change p ∣ x^p+1 at hd
  change p^2 ∣ x^p+1
  have hz := (ZMod.natCast_eq_zero_iff (x^p+1) p).mpr hd
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have hx : p ∣ x+1 := (ZMod.natCast_eq_zero_iff (x+1) p).mp (by push_cast; exact hz)
  obtain ⟨Q,hQ,mQ⟩ := exists_quot_mod (z:=x) odd
  have modp : Q ≡ p [MOD p] := Nat.ModEq.of_dvd hx mQ
  change Q % p = p % p at modp
  have pq : p ∣ Q := Nat.dvd_of_mod_eq_zero (by simpa only [Nat.mod_self] using modp)
  rw [Nat.add_comm, hQ,pow_two]
  exact Nat.mul_dvd_mul hx pq

theorem common_seed_prime {n b k p : ℕ}
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5)
    (seed : b^k+1 ∣ 2*n) (hp : p.Prime) (p2 : p≠2)
    (pk : p ∣ k) (pd : p ∣ b^k+1) : p=5 := by
  have hodd := hp.odd_of_ne_two p2
  have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr p2).pow_left 2
  exact (hs p).mp ⟨hp,p2,cop.dvd_of_dvd_mul_left ((odd_prime_square hp hodd pk pd).trans seed)⟩

theorem component_seed_dvd {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : b ∈ n.primeFactors) : b^(n.factorization b)+1 ∣ 2*n := by
  rw [←prod_eq_two_mul hn, Nat.add_comm]
  exact Finset.dvd_prod_of_mem (fun q => 1+q^(n.factorization q)) mem

theorem binary_common {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5) (hp : p.Prime)
    (pa : p ∣ padicValNat 2 n) (pd : p ∣ 2^(padicValNat 2 n)+1) : p=5 := by
  have d2 := two_dvd_of_isUnitaryPerfect hn
  have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' d2
  rw [Nat.factorization_def n Nat.prime_two] at pos
  have h2 : p≠2 := by
    intro eq
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 2 pos.ne')).mpr (eq ▸ pd))
  have seed := component_seed_dvd hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn.2.ne'⟩)
  rw [Nat.factorization_def n Nat.prime_two] at seed
  exact common_seed_prime hs seed hp h2 pa pd

theorem binary_half {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    (padicValNat 2 n / 2).Coprime (4^(padicValNat 2 n / 2)+1) := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  change a%4=2 at ha
  change e%4=2 at he
  have exp : 4^(a/2)=2^a := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  change (a/2).Coprime (4^(a/2)+1)
  apply Nat.coprime_of_dvd
  intro p hp half divides
  have ap : p ∣ a := half.trans (show a/2 ∣ a from ⟨2,by omega⟩)
  rw [exp] at divides
  obtain rfl := binary_common hn hs hp ap divides
  obtain ⟨ps,_,E⟩ := setup hn hs
  obtain ⟨_,binary,unique,_,_,_,quinary,_⟩ := facts ps (hK5 e) E
  have ha10 : a%20=10 := by omega
  have d41 : 41 ∣ 2^a+1 := (by decide : 41 ∣ 1+2^10).trans
    (by simpa only [Nat.add_comm] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=10) ha10)
  have d13 : 13 ∣ 1+5^e := (by decide : 13 ∣ 1+5^2).trans (one_add_pow_dvd_of_odd_mul he)
  have p41 := binary 41 (by decide) (by decide) (by decide) d41
  have p13 := quinary 13 (by decide) (by decide) (by decide) d13
  exact (by decide : 41≠13) (unique 7 (by decide) (by decide) (by decide) 41 p41 13 p13 (by decide) (by decide))

theorem quinary_half {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5)
    (he : n.factorization 5 % 4 = 2) :
    (n.factorization 5 / 2).Coprime (25^(n.factorization 5 / 2)+1) := by
  let e := n.factorization 5
  change e%4=2 at he
  change (e/2).Coprime (25^(e/2)+1)
  have exp : 25^(e/2)=5^e := by
    rw [show (25:ℕ)=5^2 by decide,←pow_mul,show 2*(e/2)=e by omega]
  have d5 : 5 ∣ n := (dvd_pow_self 5 (by decide : (2:ℕ) ≠ 0)).trans ((hs 5).mpr rfl).2.2
  have seed := component_seed_dvd hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_five,d5,hn.2.ne'⟩)
  apply Nat.coprime_of_dvd
  intro p hp half divides
  have pe : p ∣ e := half.trans (show e/2 ∣ e from ⟨2,by omega⟩)
  have p2 : p ≠ 2 := by rintro rfl; omega
  rw [exp] at divides
  obtain rfl := common_seed_prime hs seed hp p2 pe divides
  exact Nat.prime_five.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 5 (by omega : e≠0))).mpr divides)

theorem quinary_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5) :
    (n.factorization 5).Coprime ((5^(n.factorization 5)+1)/2) := by
  let e := n.factorization 5
  change e.Coprime ((5^e+1)/2)
  have d5 : 5 ∣ n := (dvd_pow_self 5 (by decide : (2:ℕ) ≠ 0)).trans ((hs 5).mpr rfl).2.2
  have pos : 0<e := Nat.prime_five.factorization_pos_of_dvd hn.2.ne' d5
  have seed := component_seed_dvd hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_five,d5,hn.2.ne'⟩)
  have mud : 5^e ≡ 1 [MOD 4] := by
    simpa only [one_pow] using (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
  change 5^e % 4 = 1 at mud
  apply Nat.coprime_of_dvd
  intro p hp pe pq
  have p2 : p≠2 := by rintro rfl; omega
  have dv : p∣5^e+1 := pq.trans ⟨2,by omega⟩
  obtain rfl := common_seed_prime hs seed hp p2 pe dv
  exact Nat.prime_five.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 5 pos.ne')).mpr dv)

theorem divisor_pair {b u d t : ℕ} (hu : Odd u) (base : u.Coprime (b^u+1))
    (hd : d ∣ u) (ht : t ∣ u) : d.Coprime (b^t+1) := by
  obtain ⟨j,hj⟩ := ht
  have jo : Odd j := (Nat.odd_mul.mp (hj ▸ hu)).2
  have stem : b^t+1 ∣ b^u+1 := by
    rw [hj,pow_mul]
    simpa only [one_pow] using jo.nat_add_dvd_pow_add_pow (b^t) 1
  exact (base.coprime_dvd_left hd).coprime_dvd_right stem

theorem both_divisor_pairs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    (∀ d t : ℕ, d ∣ padicValNat 2 n / 2 → t ∣ padicValNat 2 n / 2 → d.Coprime (4^t+1)) ∧
    (∀ d t : ℕ, d ∣ n.factorization 5 / 2 → t ∣ n.factorization 5 / 2 → d.Coprime (25^t+1)) := by
  exact ⟨fun _ _ hd ht => divisor_pair (Nat.odd_iff.mpr (by omega)) (binary_half hn hs he ha) hd ht,
    fun _ _ hd ht => divisor_pair (Nat.odd_iff.mpr (by omega)) (quinary_half hn hs he) hd ht⟩

-- Reuses the modular power check from mse-4756846.R1 via CompositeIndex1052.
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

theorem explicit_binary_pair {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5)
    (he : n.factorization 5 % 4 = 2) (ha : padicValNat 2 n % 4 = 2) :
    ¬ (968147 ∣ padicValNat 2 n / 2 ∧ 46471057 ∣ padicValNat 2 n / 2) := by
  rintro ⟨h1,h2⟩
  have cop := (both_divisor_pairs hn hs he ha).1 _ _ h2 h1
  have seed : (46471057 : ℕ) ∣ 4^968147+1 := check_factor (by decide +kernel)
  have bad : Nat.Coprime 46471057 46471057 := cop.coprime_dvd_right seed
  exact (by decide : ¬ Nat.Coprime 46471057 46471057) bad

theorem lift_binary_divisor {a d : ℕ} (ha : a%4=2) (hd : d∣a/2) : 4^d+1 ∣ 2^a+1 := by
  obtain ⟨v,hv⟩ := hd
  have odd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have ov := (Nat.odd_mul.mp (hv ▸ odd)).2
  have ea : 4^(a/2)=2^a := by
    rw [show (4:ℕ)=2^2 by decide, ←pow_mul,show 2*(a/2)=a by omega]
  rw [←ea,hv,pow_mul]
  simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (4^d) 1
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 60000 in
theorem exclude_7649 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2 ∣ n ↔ q=5) (ha : padicValNat 2 n % 4 = 2) :
    ¬ 7649 ∣ padicValNat 2 n / 2 := by
  intro hd
  have sd : (183577 : ℕ) ∣ 4^7649+1 := check_factor (by decide +kernel)
  have long := sd.trans (lift_binary_divisor ha hd)
  obtain ⟨ps,_,E⟩ := setup hn hs
  obtain ⟨close,binary,uniq,_⟩ := facts ps (hK5 (n.factorization 5)) E
  have p1 := binary 183577 (by norm_num1) (by decide) (by decide) long
  have p2 := close 4831 (by norm_num1) (by decide) (by decide) _ p1 (by decide)
  have p3 := close 151 (by norm_num1) (by decide) (by decide) _ p2 (by decide)
  exact (by decide : 183577≠151) (uniq 19 (by decide) (by decide) (by decide) _ p1 _ p3 (by decide) (by decide))

end OMA.HalfIndexCoprime

#print axioms OMA.HalfIndexCoprime.common_seed_prime
#print axioms OMA.HalfIndexCoprime.binary_common
#print axioms OMA.HalfIndexCoprime.binary_half
#print axioms OMA.HalfIndexCoprime.quinary_half
#print axioms OMA.HalfIndexCoprime.both_divisor_pairs
#print axioms OMA.HalfIndexCoprime.quinary_odd_part
#print axioms OMA.HalfIndexCoprime.explicit_binary_pair
#print axioms OMA.HalfIndexCoprime.exclude_7649
