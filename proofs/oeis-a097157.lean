import OMAStatements.S_oeis_a097157

open OMA.S_oeis_a097157

lemma OMAr.foldr_max_le (L : List ℕ) (B : ℕ) (h : ∀ d ∈ L, d ≤ B) : L.foldr max 0 ≤ B := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun d hd => h d (by simp [hd])))

lemma OMAr.le_foldr_max (L : List ℕ) (d : ℕ) (h : d ∈ L) : d ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

lemma OMAr.maxDigit_le (x : ℕ) : maxDigit x ≤ 9 := by
  unfold maxDigit
  apply OMAr.foldr_max_le
  intro d hd
  have := Nat.digits_lt_base (by norm_num : 1 < 10) hd
  omega

lemma OMAr.maxDigit_pos (x : ℕ) (hx : 0 < x) : 0 < maxDigit x := by
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hl := Nat.getLast_digit_ne_zero 10 hx.ne'
  have hm := OMAr.le_foldr_max _ _ (List.getLast_mem hne)
  unfold maxDigit
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0] at hm
  exact hl (Nat.le_zero.mp hm)

lemma OMAr.rev_modEq (x : ℕ) : rev x ≡ x [MOD 9] := by
  unfold rev
  have h1 : Nat.ofDigits 10 (Nat.digits 10 x).reverse
      ≡ Nat.ofDigits 1 (Nat.digits 10 x).reverse [MOD 9] :=
    Nat.ofDigits_modEq' 10 1 9 (by decide) _
  rw [Nat.ofDigits_one, List.sum_reverse] at h1
  exact h1.trans (Nat.modEq_nine_digits_sum x).symm

lemma OMAr.rev_lt (z : ℕ) : rev z < 10 ^ (Nat.digits 10 z).length := by
  unfold rev
  have h := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (Nat.digits 10 z).reverse)
    (by norm_num) (fun d hd => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd))
  simpa using h

lemma OMAr.digits_cons (x : ℕ) (hx : 0 < x) :
    Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) :=
  Nat.digits_def' (by norm_num) hx

lemma OMAr.rev_peel (x : ℕ) (hx : 0 < x) :
    rev x = rev (x / 10) + 10 ^ (Nat.digits 10 (x / 10)).length * (x % 10) := by
  unfold rev
  rw [OMAr.digits_cons x hx, List.reverse_cons, Nat.ofDigits_append, List.length_reverse]
  simp [Nat.ofDigits_singleton]

lemma OMAr.pow_le (x : ℕ) (hx : 0 < x) : 10 ^ (Nat.digits 10 (x / 10)).length ≤ x := by
  by_cases h : x / 10 = 0
  · have e : (10 : ℕ) ^ (Nat.digits 10 0).length = 1 := by simp
    rw [h, e]
    omega
  · have h1 := Nat.base_pow_length_digits_le 10 (x / 10) (by norm_num) h
    have h2 := Nat.mul_div_le x 10
    omega

lemma OMAr.digits_rev (x : ℕ) (hx : 0 < x) (hb : x % 10 ≠ 0) :
    Nat.digits 10 (rev x) = (Nat.digits 10 x).reverse := by
  unfold rev
  apply Nat.digits_ofDigits 10 (by norm_num)
  · intro d hd
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)
  · intro h
    simp [OMAr.digits_cons x hx, hb]

lemma OMAr.rev_rev (x : ℕ) (hx : 0 < x) (hb : x % 10 ≠ 0) : rev (rev x) = x := by
  show Nat.ofDigits 10 (Nat.digits 10 (rev x)).reverse = x
  rw [OMAr.digits_rev x hx hb, List.reverse_reverse, Nat.ofDigits_digits]

lemma OMAr.rev_pow_mul (j c : ℕ) (hc : 0 < c) (hc' : c < 10) : rev (10 ^ j * c) = c := by
  unfold rev
  rw [Nat.digits_base_pow_mul (by norm_num) hc, Nat.digits_of_lt 10 c hc.ne' hc']
  simp [List.reverse_append, Nat.ofDigits_cons, Nat.ofDigits_replicate_zero]

lemma OMAr.small (u : ℕ) (hu : u ≤ 8) (h : f (11 * u + 1) = 11 * u + 1) : 11 * u + 1 = 89 := by
  interval_cases u <;>
    first
      | rfl
      | (exfalso; revert h; norm_num [f, rev, maxDigit, Nat.digits, Nat.digitsAux, Nat.ofDigits])

theorem OMA.solution : type_of% @OMA.S_oeis_a097157.main := by
  intro x
  constructor
  · intro hfx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    right
    have hx : 0 < x := Nat.pos_of_ne_zero hx0
    have hm9 := OMAr.maxDigit_le x
    have hmpos := OMAr.maxDigit_pos x hx
    have hmod := OMAr.rev_modEq x
    have hrev0 : rev x = x + maxDigit x := by
      unfold f at hfx
      omega
    have hm : maxDigit x = 9 := by
      have h9 : (x + maxDigit x) % 9 = x % 9 := by
        have h := hmod
        unfold Nat.ModEq at h
        rw [hrev0] at h
        exact h
      omega
    have hrev : rev x = x + 9 := by rw [hrev0, hm]
    have F2 := OMAr.rev_peel x hx
    have hu := OMAr.rev_lt (x / 10)
    have hP := OMAr.pow_le x hx
    have hb : x % 10 ≠ 0 := by
      intro hb0
      rw [hb0] at F2
      omega
    have hy : 0 < rev x := by omega
    have hdr := OMAr.digits_rev x hx hb
    have hrr := OMAr.rev_rev x hx hb
    have F3 := OMAr.rev_peel (rev x) hy
    have hv := OMAr.rev_lt (rev x / 10)
    have hlen : (Nat.digits 10 (rev x / 10)).length = (Nat.digits 10 (x / 10)).length := by
      have h1 := congrArg List.length (OMAr.digits_cons x hx)
      have h2 := congrArg List.length (OMAr.digits_cons (rev x) hy)
      have h3 := congrArg List.length hdr
      simp only [List.length_cons, List.length_reverse] at h1 h2 h3
      omega
    rw [hlen] at hv
    rw [hlen, hrr] at F3
    have hab : x % 10 = rev x % 10 + 1 := by omega
    have hk : (Nat.digits 10 (x / 10)).length ≠ 0 := by
      intro h0
      rw [h0] at F2 F3 hu hv
      omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [Nat.succ_eq_add_one] at hj
    rw [hj] at F2 F3 hu hv
    have hpow : (10 : ℕ) ^ (j + 1) = 10 * 10 ^ j := by ring
    rw [hpow] at F2 F3 hu hv
    have F2' : rev x = rev (x / 10) + 10 * (10 ^ j * (x % 10)) := by
      rw [F2]; ring
    have F3' : x = rev (rev x / 10) + 10 * (10 ^ j * (rev x % 10)) := by
      calc x = rev (rev x / 10) + 10 * 10 ^ j * (rev x % 10) := F3
        _ = rev (rev x / 10) + 10 * (10 ^ j * (rev x % 10)) := by ring
    have hlink : 10 ^ j * (x % 10) = 10 ^ j * (rev x % 10) + 10 ^ j := by
      rw [hab]; ring
    have huv : rev (x / 10) + 10 * 10 ^ j = rev (rev x / 10) + 9 := by omega
    have hu8 : rev (x / 10) ≤ 8 := by omega
    have hau : rev x % 10 = rev (x / 10) := by omega
    have hdiv : rev x / 10 = 10 ^ j * (x % 10) := by omega
    have hveq : rev (rev x / 10) = x % 10 := by
      rw [hdiv]
      exact OMAr.rev_pow_mul j (x % 10) (by omega) (Nat.mod_lt _ (by norm_num))
    have hP1 : 10 ^ j = 1 := by omega
    have hxeq : x = 11 * rev (x / 10) + 1 := by
      rw [hP1] at F3'
      omega
    have hfin := OMAr.small (rev (x / 10)) hu8 (by rw [← hxeq]; exact hfx)
    omega
  · rintro (rfl | rfl)
    · simp [f, rev, maxDigit]
    · norm_num [f, rev, maxDigit, Nat.digits, Nat.digitsAux, Nat.ofDigits]
