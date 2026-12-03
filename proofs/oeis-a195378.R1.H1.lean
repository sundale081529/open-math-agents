import OMAReductions.R_oeis_a195378_R1

-- Step oeis-a195378.R1.H1: hypothesis H1 of reduction oeis-a195378.R1
-- Credit: @sundale081529
-- H1 := Nat.count IsTerm 286 = 154

namespace A195378H1

open OMA.S_oeis_a195378

/-- Decimal digits, little-endian, with fuel `f`. -/
def dig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dig f (n / 10)

lemma dig_eq : ∀ f n, n ≤ f → dig f n = Nat.digits 10 n
  | 0, n, h => by obtain rfl : n = 0 := by omega
                  simp [dig]
  | f + 1, n, h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dig]
    · rw [dig, if_neg (by omega), Nat.digits_def' (by norm_num) hn, dig_eq f (n / 10) (by omega)]

/-- A computable pandigital test. -/
def pan (m : ℕ) : Bool := (List.range 10).all fun d => List.elem d (dig m m)

lemma pan_iff (m : ℕ) : pan m = true ↔ IsPandigital m := by
  simp [pan, IsPandigital, List.all_eq_true, List.mem_range, dig_eq m m le_rfl]

lemma count_eq {inst : DecidablePred IsTerm} (k : ℕ) :
    @Nat.count IsTerm inst k = ((List.range k).filter fun n => pan (Nat.fib n)).length := by
  rw [Nat.count, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro n _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, pan_iff]
  rfl

end A195378H1

theorem OMA.solution : OMA.R_oeis_a195378_R1.H1 := by
  unfold OMA.R_oeis_a195378_R1.H1
  rw [A195378H1.count_eq]
  decide +kernel
