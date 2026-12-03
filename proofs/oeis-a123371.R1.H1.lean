import OMAReductions.R_oeis_a123371_R1

-- Step oeis-a123371.R1.H1: hypothesis H1 of reduction oeis-a123371.R1
-- Credit: @sundale081529
-- H1 := the cases n = 1, 2, 3, 4 (witnesses k = 3, 3, 3, 4: primes 7, 37, 277, 18701)

theorem OMA.solution : OMA.R_oeis_a123371_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨3, by norm_num, by decide +kernel⟩
  · exact ⟨3, by norm_num, by decide +kernel⟩
  · exact ⟨3, by norm_num, by decide +kernel⟩
  · refine ⟨4, by norm_num, ?_⟩
    rw [show 1 + ∑ i ∈ Finset.Icc 1 4, i ^ (2 * 4 - 1) = 18701 by decide]
    norm_num
