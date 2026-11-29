import OMAStatements.S_oeis_a367121

open OMA.S_oeis_a367121

theorem OMA.solution : type_of% @OMA.S_oeis_a367121.main := by
  intro n
  have h2 : 2 ∣ 17 * n ^ 4 + 38 * n ^ 3 + 43 * n ^ 2 + 28 * n + 8 := by
    have hmod : (17 * n ^ 4 + 38 * n ^ 3 + 43 * n ^ 2 + 28 * n + 8) % 2 = 0 := by
      have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases h with h | h <;> simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]
    omega
  obtain ⟨k, hk⟩ := h2
  have ha : a n = k := by
    unfold a
    rw [hk]
    simp
  rw [ha]
  have hq : ((17 * n ^ 4 + 38 * n ^ 3 + 43 * n ^ 2 + 28 * n + 8 : ℕ) : ℚ) = ((2 * k : ℕ) : ℚ) := by
    rw [hk]
  push_cast at hq
  linarith
