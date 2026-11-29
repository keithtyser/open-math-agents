import OMAStatements.S_oeis_a301680

open OMA.S_oeis_a301680 PowerSeries

lemma OMAg.c3 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((3 : PowerSeries ℚ) * φ) = 3 * coeff n φ := by
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat _ 3).symm, coeff_C_mul]

lemma OMAg.c5 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((5 : PowerSeries ℚ) * φ) = 5 * coeff n φ := by
  rw [show (5 : PowerSeries ℚ) = C (5 : ℚ) from (map_ofNat _ 5).symm, coeff_C_mul]

lemma OMAg.c6 (φ : PowerSeries ℚ) (n : ℕ) : coeff n ((6 : PowerSeries ℚ) * φ) = 6 * coeff n φ := by
  rw [show (6 : PowerSeries ℚ) = C (6 : ℚ) from (map_ofNat _ 6).symm, coeff_C_mul]

lemma OMAg.k3 (n : ℕ) : coeff n (3 : PowerSeries ℚ) = if n = 0 then 3 else 0 := by
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat _ 3).symm, coeff_C]

lemma OMAg.k3' : constantCoeff (3 : PowerSeries ℚ) = 3 := by
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat _ 3).symm, constantCoeff_C]

noncomputable def OMAg.N : PowerSeries ℚ :=
  1 + 3 * X + 5 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + 6 * X ^ 5 + 6 * X ^ 6 + 3 * X ^ 7 +
    X ^ 8 + X ^ 9 - X ^ 11

noncomputable def OMAg.A : PowerSeries ℚ := OMAg.N * (X ^ 8 - X ^ 7 - X + 1)⁻¹

lemma OMAg.a_eq (n : ℕ) : a n = coeff n OMAg.A := rfl

lemma OMAg.hId : OMAg.A = OMAg.N + OMAg.A * X ^ 1 + OMAg.A * X ^ 7 - OMAg.A * X ^ 8 := by
  have hD : constantCoeff (X ^ 8 - X ^ 7 - X + 1 : PowerSeries ℚ) ≠ 0 := by simp
  have hAD : OMAg.A * (X ^ 8 - X ^ 7 - X + 1) = OMAg.N := by
    unfold OMAg.A
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
  linear_combination hAD

lemma OMAg.rec (n : ℕ) : coeff n OMAg.A = coeff n OMAg.N
    + (if 1 ≤ n then coeff (n - 1) OMAg.A else 0)
    + (if 7 ≤ n then coeff (n - 7) OMAg.A else 0)
    - (if 8 ≤ n then coeff (n - 8) OMAg.A else 0) := by
  have h := congrArg (coeff n) OMAg.hId
  simpa only [map_add, map_sub, coeff_mul_X_pow'] using h

lemma OMAg.rec12 (m : ℕ) :
    coeff (m + 12) OMAg.A = coeff (m + 11) OMAg.A + coeff (m + 5) OMAg.A - coeff (m + 4) OMAg.A := by
  have hN : coeff (m + 12) OMAg.N = 0 := by
    simp [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X]
  rw [OMAg.rec (m + 12), hN]
  have e1 : m + 12 - 1 = m + 11 := by omega
  have e7 : m + 12 - 7 = m + 5 := by omega
  have e8 : m + 12 - 8 = m + 4 := by omega
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), e1, e7, e8]
  ring

lemma OMAg.vals : coeff 4 OMAg.A = 20 ∧ coeff 5 OMAg.A = 26 ∧ coeff 6 OMAg.A = 32 ∧
    coeff 7 OMAg.A = 36 ∧ coeff 8 OMAg.A = 40 ∧ coeff 9 OMAg.A = 46 ∧ coeff 10 OMAg.A = 52 ∧
    coeff 11 OMAg.A = 56 := by
  have v0 : coeff 0 OMAg.A = 1 := by
    rw [OMAg.rec 0]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X]
  have v1 : coeff 1 OMAg.A = 4 := by
    rw [OMAg.rec 1]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0]
  have v2 : coeff 2 OMAg.A = 9 := by
    rw [OMAg.rec 2]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1]
  have v3 : coeff 3 OMAg.A = 15 := by
    rw [OMAg.rec 3]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2]
  have v4 : coeff 4 OMAg.A = 20 := by
    rw [OMAg.rec 4]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3]
  have v5 : coeff 5 OMAg.A = 26 := by
    rw [OMAg.rec 5]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4]
  have v6 : coeff 6 OMAg.A = 32 := by
    rw [OMAg.rec 6]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5]
  have v7 : coeff 7 OMAg.A = 36 := by
    rw [OMAg.rec 7]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6]
  have v8 : coeff 8 OMAg.A = 40 := by
    rw [OMAg.rec 8]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7]
  have v9 : coeff 9 OMAg.A = 46 := by
    rw [OMAg.rec 9]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7, v8]
  have v10 : coeff 10 OMAg.A = 52 := by
    rw [OMAg.rec 10]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  have v11 : coeff 11 OMAg.A = 56 := by
    rw [OMAg.rec 11]
    norm_num [OMAg.N, OMAg.c3, OMAg.c5, OMAg.c6, OMAg.k3, OMAg.k3', coeff_X_pow, coeff_one, coeff_X, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
  exact ⟨v4, v5, v6, v7, v8, v9, v10, v11⟩

lemma OMAg.key : ∀ n : ℕ, 3 < n → 7 * coeff n OMAg.A = 36 * (n : ℚ) - 2 * ((b n : ℤ) : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h12 : n < 12
    · obtain ⟨v4, v5, v6, v7, v8, v9, v10, v11⟩ := OMAg.vals
      interval_cases n <;> simp only [v4, v5, v6, v7, v8, v9, v10, v11] <;> norm_num [b]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have h1 := ih (m + 11) (by omega) (by omega)
      have h2 := ih (m + 5) (by omega) (by omega)
      have h3 := ih (m + 4) (by omega) (by omega)
      have hb1 : b (m + 5) = b (m + 12) := by
        unfold b
        rw [show (m + 12) % 7 = (m + 5) % 7 by omega]
      have hb2 : b (m + 4) = b (m + 11) := by
        unfold b
        rw [show (m + 11) % 7 = (m + 4) % 7 by omega]
      rw [OMAg.rec12 m, ← hb1]
      rw [hb2] at h3
      push_cast at h1 h2 h3 ⊢
      linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a301680.main := by
  intro n hn
  rw [OMAg.a_eq]
  exact OMAg.key n hn
