import OMAReductions.R_oeis_a195378_R1

-- Step oeis-a195378.R1.H2: hypothesis H2 of reduction oeis-a195378.R1
-- Credit: @sundale081529
-- H2 := ∀ n, 285 < n → n ≤ 5000 → IsPandigital (Nat.fib n)

namespace A195378H2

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

/-- Walk `(F n, F (n + 1))` for `k` steps, testing each `F n`. -/
def check : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b => pan a && check k b (a + b)

lemma check_spec : ∀ k n, check k (Nat.fib n) (Nat.fib (n + 1)) = true →
    ∀ i < k, IsPandigital (Nat.fib (n + i))
  | 0, _, _, _, hi => absurd hi (by omega)
  | k + 1, n, h, i, hi => by
    rw [check, Bool.and_eq_true, ← Nat.fib_add_two] at h
    rcases i with _ | i
    · exact (pan_iff _).1 h.1
    · have := check_spec k (n + 1) h.2 i (by omega)
      rwa [show n + 1 + i = n + (i + 1) by omega] at this

lemma walk : check 4715 (Nat.fib 286) (Nat.fib (286 + 1)) = true := by
  decide +kernel

end A195378H2

theorem OMA.solution : OMA.R_oeis_a195378_R1.H2 := by
  intro n h1 h2
  have := A195378H2.check_spec 4715 286 A195378H2.walk (n - 286) (by omega)
  rwa [show 286 + (n - 286) = n by omega] at this
