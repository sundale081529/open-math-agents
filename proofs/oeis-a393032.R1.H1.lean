import OMAReductions.R_oeis_a393032_R1

-- Step oeis-a393032.R1.H1: hypothesis H1 of reduction oeis-a393032.R1
-- Credit: @sundale081529
-- H1 := ways 2879 = 5

namespace A393032H1

open OMA.S_oeis_a393032

/-- The bases `c ≥ a` with `c ^ x ≤ r`, in increasing order (`f` is fuel). -/
def bases : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | f + 1, a, x, r => if a ^ x ≤ r then a :: bases f (a + 1) x r else []

/-- Every list of pairs with strictly increasing bases `≥ a`, strictly decreasing exponents in
`[2, e)`, and `∑ b ^ x = r`. -/
def gen : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, r => if r = 0 then [[]] else []
  | e + 1, a, r => gen e a r ++
      if 2 ≤ e then (bases (r + 1) a e r).flatMap
        (fun c => (gen e (c + 1) (r - c ^ e)).map (List.cons (c, e)))
      else []

lemma mem_bases {c x r : ℕ} : ∀ f a, a ≤ c → c < a + f → c ^ x ≤ r → c ∈ bases f a x r
  | 0, a, h1, h2, _ => by omega
  | f + 1, a, h1, h2, h3 => by
    have ha : a ^ x ≤ r := le_trans (Nat.pow_le_pow_left h1 x) h3
    simp only [bases, ha, if_true, List.mem_cons]
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_bases f (a + 1) h (by omega) h3)

/-- The shape `gen e a` enumerates. -/
def Valid (a e : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2) ∧ ∀ p ∈ L, a ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2 < e

lemma mem_gen : ∀ e a r (L : List (ℕ × ℕ)), Valid a e L →
    (L.map fun p => p.1 ^ p.2).sum = r → L ∈ gen e a r
  | 0, a, r, [], _, hs => by subst hs; simp [gen]
  | 0, a, r, p :: L, ⟨_, h⟩, _ => by have := h p (by simp); omega
  | e + 1, a, r, L, hv, hs => by
    rw [gen]
    rcases L with _ | ⟨⟨c, x⟩, M⟩
    · exact List.mem_append_left _ (mem_gen e a r [] ⟨List.Pairwise.nil, by simp⟩ hs)
    · obtain ⟨hpw, hb⟩ := hv
      rw [List.pairwise_cons] at hpw
      have hc := hb (c, x) (by simp)
      simp only at hc
      by_cases hxe : x < e
      · refine List.mem_append_left _ (mem_gen e a r _ ⟨List.pairwise_cons.2 hpw, fun p hp => ?_⟩ hs)
        have := hb p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact ⟨hc.1, hc.2.1, hxe⟩
        · have := hpw.1 p hp'; omega
      · have hx : x = e := by omega
        rw [hx] at hs hpw hc ⊢
        simp only [List.map_cons, List.sum_cons] at hs
        refine List.mem_append_right _ ?_
        rw [if_pos hc.2.1, List.mem_flatMap]
        refine ⟨c, mem_bases _ _ hc.1 ?_ (by omega),
          List.mem_map.2 ⟨M, mem_gen e (c + 1) (r - c ^ e) M ⟨hpw.2, fun p hp => ?_⟩ (by omega), rfl⟩⟩
        · have := Nat.le_self_pow (by omega : e ≠ 0) c; omega
        · have h1 := hpw.1 p hp; have h2 := hb p (List.mem_cons_of_mem _ hp); omega

lemma le_sum {L : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ L) :
    p.1 ^ p.2 ≤ (L.map fun q => q.1 ^ q.2).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨p, hp, rfl⟩)

lemma exp_lt {L : List (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ L) (h2 : 2 ≤ p.1)
    (hs : (L.map fun q => q.1 ^ q.2).sum ≤ 4095) : p.2 < 12 := by
  have h := le_sum hp
  by_contra hc
  have : 4096 ≤ p.1 ^ p.2 :=
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ p.1 ^ p.2 := Nat.pow_le_pow_left h2 _
  omega

lemma gen2879 : gen 12 2 2879 = [[(3, 6), (5, 3), (45, 2)], [(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)],
    [(2, 11), (3, 4), (5, 3), (25, 2)]] := by
  decide

lemma gen2878 : gen 12 2 2878 = [[(2, 6), (4, 4), (13, 3), (19, 2)],
    [(2, 9), (3, 5), (6, 4), (7, 3), (22, 2)]] := by
  decide

/-- The five ways of writing 2879. -/
def S : List (List (ℕ × ℕ)) :=
  [[(3, 6), (5, 3), (45, 2)], [(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)],
    [(2, 11), (3, 4), (5, 3), (25, 2)], [(1, 7), (2, 6), (4, 4), (13, 3), (19, 2)],
    [(1, 10), (2, 9), (3, 5), (6, 4), (7, 3), (22, 2)]]

lemma key {L : List (ℕ × ℕ)} (h : Rep 2879 L) : L ∈ S := by
  obtain ⟨hne, hpw, hpos, hsum, h1, h2⟩ := h
  rcases L with _ | ⟨⟨c, x⟩, M⟩
  · exact absurd rfl hne
  by_cases hc : c = 1
  · subst hc
    rcases M with _ | ⟨b, M⟩
    · have := h1 x rfl; subst this; simp at hsum
    · have hx := h2 x b M rfl
      have hsum' : ((b :: M).map fun q => q.1 ^ q.2).sum = 2878 := by
        simp only [List.map_cons, List.sum_cons, one_pow] at hsum ⊢; omega
      have hpw' := List.pairwise_cons.1 hpw
      have hmem : b :: M ∈ gen 12 2 2878 := by
        refine mem_gen 12 2 2878 _ ⟨hpw'.2, fun p hp => ?_⟩ hsum'
        have h3 := (hpw'.1 p hp).1
        have h4 := (hpos p (List.mem_cons_of_mem _ hp)).2
        exact ⟨h3, h4, exp_lt hp h3 (by omega)⟩
      rw [gen2878] at hmem
      subst hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> simp only [List.cons.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide
  · have hmem : (c, x) :: M ∈ gen 12 2 2879 := by
      refine mem_gen 12 2 2879 _ ⟨hpw, fun p hp => ?_⟩ hsum
      have h0 := (hpos (c, x) (by simp)).1
      have hp2 : 2 ≤ p.1 := by
        rcases List.mem_cons.1 hp with rfl | hp'
        · simp only at h0 ⊢; omega
        · have := ((List.pairwise_cons.1 hpw).1 p hp').1; simp only at h0 this; omega
      exact ⟨hp2, (hpos p hp).2, exp_lt hp hp2 (by omega)⟩
    rw [gen2879] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rw [h] <;> decide

end A393032H1

open A393032H1 OMA.S_oeis_a393032 in
theorem OMA.solution : OMA.R_oeis_a393032_R1.H1 := by
  show ways 2879 = 5
  have hset : {L : List (ℕ × ℕ) | Rep 2879 L} = ↑S.toFinset := by
    ext L
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    refine ⟨key, fun h => ?_⟩
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by decide, by decide, by decide, by simp, by simp⟩
  rw [ways, hset, Set.ncard_coe_finset]
  decide
