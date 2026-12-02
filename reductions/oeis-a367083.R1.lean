import OMAStatements.S_oeis_a367083

-- Reduction oeis-a367083.R1 of A367083: List of powers of 3 and powers of 4, in increasing order, starting with a(0) = 3^0 = 4^0 = 1.
-- Credit: @paul-schappert
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The statement splits into three independent parts:
--   H1: the facts that talk about the actual powers of 3 and 4 (the merged list, odd pairs,
--       the four-powers inside a group);
--   H2: the pure Beatty-sequence structure of the derived sequences (boundary, groupLen,
--       shortAt, runLen, fourAt, doubleAt, doubleGap) and their initial values;
--   H3: the six limiting frequencies.
-- All of Statement was checked numerically (80-digit arithmetic, 20000 groups) before splitting.

namespace OMA.R_oeis_a367083_R1

open OMA.S_oeis_a367083

/-- The merge-level facts about the powers of 3 and 4. -/
def H1 : Prop :=
  (∀ k, oddPair k ↔ ∃ n, boundary n = k) ∧
  (∀ j : ℕ, ∃ i : ℕ, 4 ^ j < 3 ^ i ∧ 3 ^ i < (4 : ℕ) ^ (j + 1)) ∧
  (∀ n, groupLen n = 2 * (foursInGroup n).card + 1)

/-- The Beatty structure of the derived sequences, with their initial values. -/
def H2 : Prop :=
  StrictMono boundary ∧
  (∀ n, groupLen n = 7 ∨ groupLen n = 9) ∧
  (∀ i, groupLen i = 7 ↔ ∃ j, shortAt j = i) ∧ StrictMono shortAt ∧
  (∀ j i, shortAt j < i → i < shortAt (j + 1) → groupLen i = 9) ∧
  (∀ i, runLen i = 4 ∨ runLen i = 5) ∧
  (∀ i, runLen i = 4 ↔ ∃ j, fourAt j = i) ∧ StrictMono fourAt ∧
  (∀ i, runLen i = 4 → runLen (i + 1) = 5) ∧
  (∀ i, runLen i = 5 ∧ runLen (i + 1) = 5 ↔ ∃ j, doubleAt j = i) ∧ StrictMono doubleAt ∧
  (∀ j, doubleGap j = 23 ∨ doubleGap j = 25) ∧
  (∀ j, doubleGap j = 23 ↔ ∃ t, hit (12 - 1 / omegaSlope) t = j + 1) ∧
  (boundary 0 = 0 ∧ groupLen 0 = 7 ∧ shortAt 0 = 0 ∧ runLen 0 = 4 ∧
    runLen 1 = 5 ∧ fourAt 0 = 0 ∧ doubleAt 0 = 23)

/-- The limiting frequencies of the gap values. -/
def H3 : Prop :=
  frequency groupLen 7 (5 - c) ∧ frequency groupLen 9 (c - 4) ∧
  frequency runLen 4 (1 - eps) ∧ frequency runLen 5 eps ∧
  frequency doubleGap 23 (12 - 1 / omegaSlope) ∧ frequency doubleGap 25 (1 / omegaSlope - 11)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a367083.main := by
  rintro ⟨a1, a3, a4⟩ ⟨b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩
    ⟨f1, f2, f3, f4, f5, f6⟩
  exact ⟨a1, b2, a3, a4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    f1, f2, f3, f4, f5, f6⟩

end OMA.R_oeis_a367083_R1
