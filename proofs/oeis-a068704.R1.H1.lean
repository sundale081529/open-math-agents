import OMAReductions.R_oeis_a068704_R1

-- Step oeis-a068704.R1.H1: hypothesis H1 of reduction oeis-a068704.R1
-- Credit: @sundale081529
-- H1 := the cases 1 ≤ n ≤ 10, with explicit witnesses k

open OMA.S_oeis_a068704 in
theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [powerConcat, concat10]⟩
  · exact ⟨1, le_rfl, by norm_num [powerConcat, concat10]⟩
