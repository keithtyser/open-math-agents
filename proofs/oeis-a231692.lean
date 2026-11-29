import OMAStatements.S_oeis_a231692

open OMA.S_oeis_a231692

lemma OMAf.val_unit (j : ℕ) (hj : 0 < j) (e : ℚ) (he : e = 1 ∨ e = -1) :
    e / (j : ℚ) ≠ 0 ∧ padicValRat 2 (e / (j : ℚ)) = -(padicValNat 2 j : ℤ) := by
  have hj' : (j : ℚ) ≠ 0 := by positivity
  rcases he with rfl | rfl
  · refine ⟨by positivity, ?_⟩
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
  · refine ⟨div_ne_zero (by norm_num) hj', ?_⟩
    rw [neg_div, padicValRat.neg, one_div, padicValRat.inv, padicValRat.of_nat]

lemma OMAf.step_form (n : ℕ) :
    ∃ e : ℚ, (e = 1 ∨ e = -1) ∧ f (n + 1) = f n + e / ((n + 1 : ℕ) : ℚ) := by
  show ∃ e : ℚ, (e = 1 ∨ e = -1) ∧ step (f n) (n + 1) = f n + e / ((n + 1 : ℕ) : ℚ)
  unfold step
  split_ifs
  · exact ⟨-1, Or.inr rfl, by ring⟩
  · exact ⟨1, Or.inl rfl, by ring⟩

lemma OMAf.odd_cofactor (k L a : ℕ) (hk : 0 < k) (hL : padicValNat 2 k = L) (ha : k = 2 ^ L * a) :
    a % 2 = 1 := by
  by_contra h
  obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  have hd : 2 ^ (L + 1) ∣ k := ⟨a', by rw [ha]; ring⟩
  have h1 := (padicValNat_dvd_iff_le hk.ne').mp hd
  omega

lemma OMAf.between (k j : ℕ) (hk : 0 < k) (hkj : k < j)
    (hv : padicValNat 2 k = padicValNat 2 j) :
    ∃ c, k < c ∧ c < j ∧ padicValNat 2 k < padicValNat 2 c := by
  obtain ⟨L, hL⟩ : ∃ L, padicValNat 2 k = L := ⟨_, rfl⟩
  have hLj : padicValNat 2 j = L := by rw [← hv]; exact hL
  have hj : 0 < j := by omega
  obtain ⟨a, ha⟩ : 2 ^ L ∣ k := by rw [← hL]; exact pow_padicValNat_dvd
  obtain ⟨b, hb⟩ : 2 ^ L ∣ j := by rw [← hLj]; exact pow_padicValNat_dvd
  have hpos : 0 < 2 ^ L := by positivity
  have hao := OMAf.odd_cofactor k L a hk hL ha
  have hbo := OMAf.odd_cofactor j L b hj hLj hb
  have hab : a < b := by
    by_contra h
    have h1 : b ≤ a := by omega
    have h2 : 2 ^ L * b ≤ 2 ^ L * a := Nat.mul_le_mul_left _ h1
    omega
  have hab2 : a + 2 ≤ b := by omega
  refine ⟨2 ^ L * (a + 1), ?_, ?_, ?_⟩
  · rw [ha]; nlinarith
  · rw [hb]
    have h3 : 2 ^ L * (a + 2) ≤ 2 ^ L * b := Nat.mul_le_mul_left _ hab2
    nlinarith
  · have hd : 2 ^ (L + 1) ∣ 2 ^ L * (a + 1) := by
      obtain ⟨t, ht⟩ : ∃ t, a + 1 = 2 * t := ⟨(a + 1) / 2, by omega⟩
      exact ⟨t, by rw [ht]; ring⟩
    have hc : 2 ^ L * (a + 1) ≠ 0 := by positivity
    have h1 := (padicValNat_dvd_iff_le hc).mp hd
    omega

lemma OMAf.key (m : ℕ) : ∀ d : ℕ, ∃ k0 : ℕ, m < k0 ∧ k0 ≤ m + d + 1 ∧
    (∀ k, m < k → k ≤ m + d + 1 → k ≠ k0 → padicValNat 2 k < padicValNat 2 k0) ∧
    f (m + d + 1) - f m ≠ 0 ∧
    padicValRat 2 (f (m + d + 1) - f m) = -(padicValNat 2 k0 : ℤ) := by
  intro d
  induction d with
  | zero =>
    obtain ⟨e, he, hf⟩ := OMAf.step_form m
    obtain ⟨h1, h2⟩ := OMAf.val_unit (m + 1) (by omega) e he
    have hD : f (m + 0 + 1) - f m = e / ((m + 1 : ℕ) : ℚ) := by
      rw [show m + 0 + 1 = m + 1 from rfl, hf]; ring
    refine ⟨m + 1, by omega, by omega, ?_, ?_, ?_⟩
    · intro k hk1 hk2 hk3; omega
    · rw [hD]; exact h1
    · rw [hD]; exact h2
  | succ d ih =>
    obtain ⟨k0, hk0a, hk0b, hmax, hne, hval⟩ := ih
    obtain ⟨e, he, hf⟩ := OMAf.step_form (m + d + 1)
    obtain ⟨h1, h2⟩ := OMAf.val_unit (m + d + 1 + 1) (by omega) e he
    have hD : f (m + (d + 1) + 1) - f m
        = (f (m + d + 1) - f m) + e / ((m + d + 1 + 1 : ℕ) : ℚ) := by
      rw [show m + (d + 1) + 1 = m + d + 1 + 1 from by omega, hf]; ring
    rcases lt_trichotomy (padicValNat 2 (m + d + 1 + 1)) (padicValNat 2 k0) with hlt | heq | hgt
    · have hv : padicValRat 2 (f (m + d + 1) - f m)
          < padicValRat 2 (e / ((m + d + 1 + 1 : ℕ) : ℚ)) := by
        rw [hval, h2]; omega
      have hsum : (f (m + d + 1) - f m) + e / ((m + d + 1 + 1 : ℕ) : ℚ) ≠ 0 := by
        intro h0
        have h3 : f (m + d + 1) - f m = -(e / ((m + d + 1 + 1 : ℕ) : ℚ)) := by linarith
        rw [h3, padicValRat.neg] at hv
        exact lt_irrefl _ hv
      refine ⟨k0, hk0a, by omega, ?_, ?_, ?_⟩
      · intro k hk1 hk2 hk3
        by_cases hk : k = m + d + 1 + 1
        · rw [hk]; exact hlt
        · exact hmax k hk1 (by omega) hk3
      · rw [hD]; exact hsum
      · rw [hD, padicValRat.add_eq_of_lt hsum hne h1 hv, hval]
    · exfalso
      obtain ⟨c, hc1, hc2, hc3⟩ :=
        OMAf.between k0 (m + d + 1 + 1) (by omega) (by omega) heq.symm
      have h4 := hmax c (by omega) (by omega) (by omega)
      omega
    · have hv : padicValRat 2 (e / ((m + d + 1 + 1 : ℕ) : ℚ))
          < padicValRat 2 (f (m + d + 1) - f m) := by
        rw [hval, h2]; omega
      have hsum : e / ((m + d + 1 + 1 : ℕ) : ℚ) + (f (m + d + 1) - f m) ≠ 0 := by
        intro h0
        have h3 : f (m + d + 1) - f m = -(e / ((m + d + 1 + 1 : ℕ) : ℚ)) := by linarith
        rw [h3, padicValRat.neg] at hv
        exact lt_irrefl _ hv
      refine ⟨m + d + 1 + 1, by omega, by omega, ?_, ?_, ?_⟩
      · intro k hk1 hk2 hk3
        by_cases hk : k = k0
        · rw [hk]; exact hgt
        · exact lt_trans (hmax k hk1 (by omega) hk) hgt
      · rw [hD, add_comm]; exact hsum
      · rw [hD, add_comm, padicValRat.add_eq_of_lt hsum h1 hne hv, h2]

theorem OMA.solution : type_of% @OMA.S_oeis_a231692.main := by
  intro x y hxy
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, y = x + d + 1 := ⟨y - x - 1, by omega⟩
    obtain ⟨k0, -, -, -, hne', -⟩ := OMAf.key x d
    exact hne' (sub_eq_zero.mpr hxy.symm)
  · obtain ⟨d, rfl⟩ : ∃ d, x = y + d + 1 := ⟨x - y - 1, by omega⟩
    obtain ⟨k0, -, -, -, hne', -⟩ := OMAf.key y d
    exact hne' (sub_eq_zero.mpr hxy)
