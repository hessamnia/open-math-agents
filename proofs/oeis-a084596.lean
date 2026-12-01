import OMAStatements.S_oeis_a084596

open OMA.S_oeis_a084596

theorem OMA.solution : type_of% @OMA.S_oeis_a084596.main := by
  have pos (m : ℕ) : 0 < a014085 m ↔ ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ p.Prime := by
    simp [a014085, Finset.card_pos, Finset.Nonempty, and_assoc]
  have hz : a014085 0 = 0 := by decide
  rw [a084596, Set.encard_eq_one]
  refine ⟨fun h => ⟨0, Set.ext fun m => ⟨fun hm => by_contra fun hn => ((pos m).2 (h m (Nat.pos_of_ne_zero hn))).ne' hm,
    by rintro rfl; exact hz⟩⟩, fun ⟨x, hx⟩ m hm => (pos m).1 (Nat.pos_of_ne_zero fun h => ?_)⟩
  have h0 : 0 ∈ ({x} : Set ℕ) := hx ▸ hz
  have h1 : m ∈ ({x} : Set ℕ) := hx ▸ h
  simp at h0 h1
  omega
