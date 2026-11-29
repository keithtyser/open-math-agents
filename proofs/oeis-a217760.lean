import OMAStatements.S_oeis_a217760

open OMA.S_oeis_a217760

lemma OMAe.count_eraseDups (a : ℕ) : ∀ (n : ℕ) (l : List ℕ), l.length = n →
    List.count a l.eraseDups = if a ∈ l then 1 else 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl
    cases l with
    | nil => simp
    | cons b t =>
      rw [List.eraseDups_cons, List.count_cons]
      have hlen : (t.filter fun c => !c == b).length < n := by
        have h1 := List.length_filter_le (fun c => !c == b) t
        simp only [List.length_cons] at hl
        omega
      rw [ih _ hlen _ rfl]
      by_cases hab : a = b
      · subst hab
        simp [List.mem_filter]
      · have hba : b ≠ a := fun h => hab h.symm
        simp [List.mem_filter, hab, hba]

lemma OMAe.sum_ite (l : List ℕ) :
    (l.map (fun x => if x = 0 then 1 else 0)).sum = l.count 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases hb : b = 0 <;> simp [hb, Nat.add_comm]

lemma OMAe.count_seg (xs : List ℕ) (h0 : 0 ∈ xs) : List.count 0 (nextSegment xs) = 1 := by
  unfold nextSegment
  rw [List.count_flatMap]
  have hmap : List.map (List.count 0 ∘ fun x => [xs.count x, x]) xs.eraseDups
      = List.map (fun x => if x = 0 then 1 else 0) xs.eraseDups := by
    apply List.map_congr_left
    intro x hx
    have hx' : x ∈ xs := List.mem_eraseDups.mp hx
    have hc : xs.count x ≠ 0 := by
      have h1 := List.count_pos_iff.mpr hx'
      omega
    by_cases hx0 : x = 0
    · subst hx0
      simp [List.count_cons, hc]
    · simp [List.count_cons, hc, hx0]
  rw [hmap, OMAe.sum_ite, OMAe.count_eraseDups 0 _ _ rfl, if_pos h0]

lemma OMAe.stage_count (n : ℕ) : 0 ∈ stage n ∧ List.count 0 (stage n) = n + 1 := by
  induction n with
  | zero => simp [stage]
  | succ n ih =>
    obtain ⟨h0, hc⟩ := ih
    show 0 ∈ stage n ++ nextSegment (stage n) ∧
      List.count 0 (stage n ++ nextSegment (stage n)) = n + 1 + 1
    refine ⟨List.mem_append_left _ h0, ?_⟩
    rw [List.count_append, hc, OMAe.count_seg _ h0]

theorem OMA.solution : type_of% @OMA.S_oeis_a217760.main := by
  intro k
  cases k with
  | zero => exact ⟨0, by simp [stage]⟩
  | succ j =>
    obtain ⟨h0, hc⟩ := OMAe.stage_count j
    refine ⟨j + 1, ?_⟩
    show j + 1 ∈ stage j ++ nextSegment (stage j)
    apply List.mem_append_right
    unfold nextSegment
    rw [List.mem_flatMap]
    exact ⟨0, List.mem_eraseDups.mpr h0, by simp [hc]⟩
