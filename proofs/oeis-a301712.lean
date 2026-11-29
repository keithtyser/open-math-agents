import OMAStatements.S_oeis_a301712

open OMA.S_oeis_a301712 PowerSeries

lemma OMAh.m4 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((4 : PowerSeries ℚ) * φ) = 4 * coeff n φ := by
  rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat _ 4).symm, coeff_C_mul]

lemma OMAh.m5 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((5 : PowerSeries ℚ) * φ) = 5 * coeff n φ := by
  rw [show (5 : PowerSeries ℚ) = C (5 : ℚ) from (map_ofNat _ 5).symm, coeff_C_mul]

lemma OMAh.m6 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((6 : PowerSeries ℚ) * φ) = 6 * coeff n φ := by
  rw [show (6 : PowerSeries ℚ) = C (6 : ℚ) from (map_ofNat _ 6).symm, coeff_C_mul]

lemma OMAh.m7 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((7 : PowerSeries ℚ) * φ) = 7 * coeff n φ := by
  rw [show (7 : PowerSeries ℚ) = C (7 : ℚ) from (map_ofNat _ 7).symm, coeff_C_mul]

lemma OMAh.m8 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((8 : PowerSeries ℚ) * φ) = 8 * coeff n φ := by
  rw [show (8 : PowerSeries ℚ) = C (8 : ℚ) from (map_ofNat _ 8).symm, coeff_C_mul]

lemma OMAh.k4 (n : ℕ) : coeff n (4 : PowerSeries ℚ) = if n = 0 then 4 else 0 := by
  rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat _ 4).symm, coeff_C]

lemma OMAh.k4' : constantCoeff (4 : PowerSeries ℚ) = 4 := by
  rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat _ 4).symm, constantCoeff_C]

noncomputable def OMAh.N : PowerSeries ℚ :=
  X ^ 10 + 4 * X ^ 9 + 5 * X ^ 8 + 6 * X ^ 7 + 7 * X ^ 6 + 8 * X ^ 5 + 7 * X ^ 4 +
    6 * X ^ 3 + 5 * X ^ 2 + 4 * X + 1

noncomputable def OMAh.A : PowerSeries ℚ :=
  OMAh.N * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1)⁻¹

lemma OMAh.a_eq (n : ℕ) : a n = coeff n OMAh.A := rfl

lemma OMAh.hId : OMAh.A = OMAh.N + OMAh.A * X ^ 1 - OMAh.A * X ^ 4 + OMAh.A * X ^ 5
    + OMAh.A * X ^ 5 - OMAh.A * X ^ 6 + OMAh.A * X ^ 9 - OMAh.A * X ^ 10 := by
  have hD : constantCoeff (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1 : PowerSeries ℚ) ≠ 0 := by
    simp
  have hAD : OMAh.A * (X ^ 10 - X ^ 9 + X ^ 6 - 2 * X ^ 5 + X ^ 4 - X + 1) = OMAh.N := by
    unfold OMAh.A
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
  linear_combination hAD

lemma OMAh.rec (n : ℕ) : coeff n OMAh.A = coeff n OMAh.N
    + (if 1 ≤ n then coeff (n - 1) OMAh.A else 0)
    - (if 4 ≤ n then coeff (n - 4) OMAh.A else 0)
    + (if 5 ≤ n then coeff (n - 5) OMAh.A else 0)
    + (if 5 ≤ n then coeff (n - 5) OMAh.A else 0)
    - (if 6 ≤ n then coeff (n - 6) OMAh.A else 0)
    + (if 9 ≤ n then coeff (n - 9) OMAh.A else 0)
    - (if 10 ≤ n then coeff (n - 10) OMAh.A else 0) := by
  have h := congrArg (coeff n) OMAh.hId
  simpa only [map_add, map_sub, coeff_mul_X_pow'] using h

lemma OMAh.rec11 (m : ℕ) :
    coeff (m + 11) OMAh.A = coeff (m + 10) OMAh.A - coeff (m + 7) OMAh.A + 2 * coeff (m + 6) OMAh.A
      - coeff (m + 5) OMAh.A + coeff (m + 2) OMAh.A - coeff (m + 1) OMAh.A := by
  have hN : coeff (m + 11) OMAh.N = 0 := by
    simp [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow,
      coeff_one, coeff_X]
  rw [OMAh.rec (m + 11), hN]
  have e1 : m + 11 - 1 = m + 10 := by omega
  have e4 : m + 11 - 4 = m + 7 := by omega
  have e5 : m + 11 - 5 = m + 6 := by omega
  have e6 : m + 11 - 6 = m + 5 := by omega
  have e9 : m + 11 - 9 = m + 2 := by omega
  have e10 : m + 11 - 10 = m + 1 := by omega
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
    if_pos (by omega), if_pos (by omega), e1, e4, e5, e6, e9, e10]
  ring

lemma OMAh.vals : coeff 1 OMAh.A = 5 ∧ coeff 2 OMAh.A = 10 ∧ coeff 3 OMAh.A = 16 ∧
    coeff 4 OMAh.A = 22 ∧ coeff 5 OMAh.A = 27 ∧ coeff 6 OMAh.A = 33 ∧ coeff 7 OMAh.A = 38 ∧
    coeff 8 OMAh.A = 43 ∧ coeff 9 OMAh.A = 49 ∧ coeff 10 OMAh.A = 53 := by
  have v0 : coeff 0 OMAh.A = 1 := by
    rw [OMAh.rec 0]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X]
  have v1 : coeff 1 OMAh.A = 5 := by
    rw [OMAh.rec 1]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0]
  have v2 : coeff 2 OMAh.A = 10 := by
    rw [OMAh.rec 2]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1]
  have v3 : coeff 3 OMAh.A = 16 := by
    rw [OMAh.rec 3]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2]
  have v4 : coeff 4 OMAh.A = 22 := by
    rw [OMAh.rec 4]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3]
  have v5 : coeff 5 OMAh.A = 27 := by
    rw [OMAh.rec 5]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4]
  have v6 : coeff 6 OMAh.A = 33 := by
    rw [OMAh.rec 6]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5]
  have v7 : coeff 7 OMAh.A = 38 := by
    rw [OMAh.rec 7]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6]
  have v8 : coeff 8 OMAh.A = 43 := by
    rw [OMAh.rec 8]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7]
  have v9 : coeff 9 OMAh.A = 49 := by
    rw [OMAh.rec 9]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7, v8]
  have v10 : coeff 10 OMAh.A = 53 := by
    rw [OMAh.rec 10]
    norm_num [OMAh.N, OMAh.m4, OMAh.m5, OMAh.m6, OMAh.m7, OMAh.m8, OMAh.k4, OMAh.k4', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩

def OMAh.c (n : ℕ) : ℤ := A014017 ((n : ℤ) - 2)

lemma OMAh.b5 (k : ℕ) : b (k + 5) = b k := by
  unfold b
  split_ifs <;> omega

lemma OMAh.s4 (z : ℤ) : A014017 (z + 4) = -A014017 z := by
  unfold A014017
  split_ifs <;> omega

lemma OMAh.c4 (k : ℕ) : OMAh.c (k + 4) = -OMAh.c k := by
  unfold OMAh.c
  rw [show ((k + 4 : ℕ) : ℤ) - 2 = ((k : ℤ) - 2) + 4 by push_cast; ring]
  exact OMAh.s4 _

lemma OMAh.key : ∀ n : ℕ, 0 < n →
    5 * coeff n OMAh.A = 27 * (n : ℚ) - ((b n : ℤ) : ℚ) - 5 * ((OMAh.c n : ℤ) : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h11 : n < 11
    · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := OMAh.vals
      interval_cases n <;> simp only [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;>
        norm_num [b, OMAh.c, A014017]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have h10 := ih (m + 10) (by omega) (by omega)
      have h7 := ih (m + 7) (by omega) (by omega)
      have h6 := ih (m + 6) (by omega) (by omega)
      have h5 := ih (m + 5) (by omega) (by omega)
      have h2 := ih (m + 2) (by omega) (by omega)
      have h1 := ih (m + 1) (by omega) (by omega)
      have b6 : b (m + 6) = b (m + 1) := OMAh.b5 (m + 1)
      have b7 : b (m + 7) = b (m + 2) := OMAh.b5 (m + 2)
      have b10 : b (m + 10) = b (m + 5) := OMAh.b5 (m + 5)
      have b11 : b (m + 11) = b (m + 6) := OMAh.b5 (m + 6)
      have c5 : OMAh.c (m + 5) = -OMAh.c (m + 1) := OMAh.c4 (m + 1)
      have c6 : OMAh.c (m + 6) = -OMAh.c (m + 2) := OMAh.c4 (m + 2)
      have c7 : OMAh.c (m + 7) = -OMAh.c (m + 3) := OMAh.c4 (m + 3)
      have c10 : OMAh.c (m + 10) = -OMAh.c (m + 6) := OMAh.c4 (m + 6)
      have c11 : OMAh.c (m + 11) = -OMAh.c (m + 7) := OMAh.c4 (m + 7)
      rw [OMAh.rec11 m, b11, b6, c11, c7]
      rw [b10, c10, c6] at h10
      rw [b7, c7] at h7
      rw [b6, c6] at h6
      rw [c5] at h5
      push_cast at h10 h7 h6 h5 h2 h1 ⊢
      linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a301712.main := by
  intro n hn
  rw [OMAh.a_eq]
  exact OMAh.key n hn
