import OMAStatements.S_oeis_a147672

theorem OMA.solution : type_of% @OMA.S_oeis_a147672.main := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h1 : m + 4 - 2 = m + 2 := by omega
  have h2 : m + 4 - 1 = m + 3 := by omega
  rw [h1, h2]
  rfl
