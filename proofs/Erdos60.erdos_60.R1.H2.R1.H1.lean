import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1

-- Step Erdos60.erdos_60.R1.H2.R1.H1: hypothesis H1 of reduction Erdos60.erdos_60.R1.H2.R1
-- Credit: @paul-schappert
-- Double count over ordered pairs (a, c) with a ≠ c and m = number of common neighbours:
-- P = Σ m, U = Σ [m ≥ 1], T = Σ m (m - 1), and 2 m ≤ 2 [m ≥ 1] + m (m - 1) pointwise.

namespace OMA.Erdos60H1

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Paths of length two, counted by their endpoints. -/
lemma paths_eq :
    (∑ y, (G.degree y * G.degree y - G.degree y)) =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag,
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
  have h1 : ∀ y, G.degree y * G.degree y - G.degree y =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag,
        if y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
    intro y
    rw [← card_neighborFinset_eq_degree, ← offDiag_card, ← card_filter]
    congr 1
    ext p
    simp only [mem_offDiag, mem_filter, mem_univ, true_and, mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, h1.symm, h2.symm⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨h1.symm, h2.symm, h3⟩
  rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← card_filter]
  congr 1
  ext y
  simp

/-- Oriented four-cycles, counted by their opposite corners `t.1` and `t.2.2.1`. -/
lemma cycles_eq :
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag,
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).offDiag.card := by
  rw [card_eq_sum_card_fiberwise (f := fun t : Fin n × Fin n × Fin n × Fin n => (t.1, t.2.2.1))
    (t := (univ : Finset (Fin n)).offDiag)]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [mem_offDiag] at hp
    obtain ⟨-, -, hp⟩ := hp
    refine Finset.card_bij' (fun t _ => (t.2.1, t.2.2.2)) (fun q _ => (p.1, q.1, p.2, q.2))
      ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, e1, e2, e3, e4⟩, rfl⟩ := ht
      simp only [mem_offDiag, mem_inter, mem_neighborFinset]
      exact ⟨⟨e1, e2.symm⟩, ⟨e4.symm, e3⟩, h5⟩
    · intro q hq
      simp only [mem_offDiag, mem_inter, mem_neighborFinset] at hq
      obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, hne⟩ := hq
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨G.ne_of_adj a1, hp, G.ne_of_adj b1, (G.ne_of_adj a2).symm, hne, G.ne_of_adj b2,
        a1, a2.symm, b2, b1.symm⟩, trivial⟩
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      obtain ⟨-, rfl⟩ := ht
      rfl
    · intro q hq
      rfl
  · intro t ht
    have h := (mem_filter.mp ht).2
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, h.2.1⟩

lemma pointwise (s : Finset (Fin n)) :
    2 * s.card ≤ 2 * (if s.Nonempty then 1 else 0) + s.offDiag.card := by
  rw [offDiag_card]
  rcases Nat.lt_or_ge s.card 2 with h | h
  · interval_cases hc : s.card
    · simp [Finset.card_eq_zero.mp hc]
    · have : s.Nonempty := Finset.card_pos.mp (by omega)
      simp [this]
  · have : s.Nonempty := Finset.card_pos.mp (by omega)
    simp only [this, if_true]
    obtain ⟨k, hk⟩ : ∃ k, s.card = k + 2 := ⟨s.card - 2, by omega⟩
    rw [hk]
    have e : (k + 2) * (k + 2) - (k + 2) = (k + 2) * (k + 1) :=
      Nat.sub_eq_of_eq_add (by ring)
    rw [e]
    nlinarith

end OMA.Erdos60H1

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1_H2_R1.H1 := by
  intro n G _
  simp only []
  rw [OMA.Erdos60H1.paths_eq, OMA.Erdos60H1.cycles_eq, Finset.mul_sum, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => OMA.Erdos60H1.pointwise _)
