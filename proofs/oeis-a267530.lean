import OMAStatements.S_oeis_a267530
import Mathlib

namespace A267530Aux

lemma cntAP (t : ℕ) (r lo hi : ℤ) (hr : r = 0 ∨ r = 1) (hlo : -(t : ℤ) ≤ lo) (hhi : hi ≤ t) :
    ((Finset.range (2 * t + 1)).filter (fun j : ℕ =>
      ((j : ℤ) - t) % 2 = r ∧ lo ≤ (j : ℤ) - t ∧ (j : ℤ) - t ≤ hi)).card =
      ((hi - r) / 2 + 1 - (lo - r + 1) / 2).toNat := by
  rw [← Int.card_Icc ((lo - r + 1) / 2) ((hi - r) / 2)]
  refine Finset.card_bij' (fun (j : ℕ) _ => ((j : ℤ) - t - r) / 2)
    (fun (k : ℤ) _ => (2 * k + r + t).toNat) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    show (2 * (((j : ℤ) - t - r) / 2) + r + t).toNat = j
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    show ((((2 * k + r + t).toNat : ℕ) : ℤ) - t - r) / 2 = k
    omega

/-- Closed form of the rows of Rule 141. -/
def Fb (t : ℕ) (i : ℤ) : Bool :=
  decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ -1 ∧ i ≠ 1) ∨
    (2 ≤ t ∧ ¬(i = -(t : ℤ) ∨ i = -(t : ℤ) + 1 ∨ (i % 2 = 1 ∧ 2 - (t : ℤ) ≤ i ∧ i ≤ 1))))

open OMA.S_oeis_a267530 in
lemma rule_iff (x1 x2 x3 : Bool) : ruleOut 141 x1 x2 x3 = true ↔
    (x1 = false ∧ x3 = false) ∨ (x2 = true ∧ x3 = true) := by
  revert x1 x2 x3
  decide

open OMA.S_oeis_a267530 in
lemma cellF (t : ℕ) : ∀ i : ℤ, cell 141 t i = Fb t i := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = Fb 0 i
    unfold Fb
    apply decide_eq_decide.mpr
    omega
  | succ t ih =>
    intro i
    show ruleOut 141 (cell 141 t (i - 1)) (cell 141 t i) (cell 141 t (i + 1)) = Fb (t + 1) i
    rw [ih (i - 1), ih i, ih (i + 1), Bool.eq_iff_iff, rule_iff]
    simp only [Fb, decide_eq_true_eq, decide_eq_false_iff_not]
    omega

open OMA.S_oeis_a267530 in
lemma on_card (t : ℕ) : onCount 141 t =
    ((Finset.range (2 * t + 1)).filter (fun j : ℕ => Fb t ((j : ℤ) - t) = true)).card := by
  unfold onCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cellF]

open OMA.S_oeis_a267530 in
lemma on_ge2 (t : ℕ) (h : 2 ≤ t) :
    onCount 141 t + 2 + (((1 : ℤ) - 1) / 2 + 1 - (2 - (t : ℤ) - 1 + 1) / 2).toNat = 2 * t + 1 := by
  rw [on_card, ← cntAP t 1 (2 - (t : ℤ)) 1 (Or.inr rfl) (by omega) (by omega)]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * t + 1))
    (fun j : ℕ => j = 0 ∨ j = 1 ∨
      (((j : ℤ) - t) % 2 = 1 ∧ 2 - (t : ℤ) ≤ (j : ℤ) - t ∧ (j : ℤ) - t ≤ 1))
  rw [Finset.card_range] at hc
  have e : (Finset.range (2 * t + 1)).filter (fun j : ℕ => Fb t ((j : ℤ) - t) = true) =
      (Finset.range (2 * t + 1)).filter (fun j : ℕ => ¬(j = 0 ∨ j = 1 ∨
        (((j : ℤ) - t) % 2 = 1 ∧ 2 - (t : ℤ) ≤ (j : ℤ) - t ∧ (j : ℤ) - t ≤ 1))) := by
    apply Finset.filter_congr
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [Fb, decide_eq_true_eq]
    omega
  have e2 : (Finset.range (2 * t + 1)).filter (fun j : ℕ => j = 0 ∨ j = 1 ∨
      (((j : ℤ) - t) % 2 = 1 ∧ 2 - (t : ℤ) ≤ (j : ℤ) - t ∧ (j : ℤ) - t ≤ 1)) =
      insert 0 (insert 1 ((Finset.range (2 * t + 1)).filter (fun j : ℕ =>
        ((j : ℤ) - t) % 2 = 1 ∧ 2 - (t : ℤ) ≤ (j : ℤ) - t ∧ (j : ℤ) - t ≤ 1))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    omega
  have n1 : (1 : ℕ) ∉ (Finset.range (2 * t + 1)).filter (fun j : ℕ =>
      ((j : ℤ) - t) % 2 = 1 ∧ 2 - (t : ℤ) ≤ (j : ℤ) - t ∧ (j : ℤ) - t ≤ 1) := by
    rw [Finset.mem_filter]
    omega
  have n0 : (0 : ℕ) ∉ insert 1 ((Finset.range (2 * t + 1)).filter (fun j : ℕ =>
      ((j : ℤ) - t) % 2 = 1 ∧ 2 - (t : ℤ) ≤ (j : ℤ) - t ∧ (j : ℤ) - t ≤ 1)) := by
    rw [Finset.mem_insert, Finset.mem_filter]
    omega
  rw [e2, Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1] at hc
  rw [e]
  omega

open OMA.S_oeis_a267530 in
lemma aF (n : ℕ) (h : 2 ≤ n) : a n = (n / 2 + 2 + n % 2 : ℕ) := by
  have := on_ge2 n h; unfold a; omega

end A267530Aux

open OMA.S_oeis_a267530 A267530Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267530.main := by
  have R (n : ℕ) (h : 5 ≤ n) : (a n : ℚ) = a (n - 1) + a (n - 2) - a (n - 3) := by
    have : a n = a (n - 1) + a (n - 2) - a (n - 3) := by
      rw [aF n (by omega), aF (n - 1) (by omega), aF (n - 2) (by omega), aF (n - 3) (by omega)]
      omega
    exact_mod_cast this
  refine ⟨R, ?_⟩
  rw [show ((1 - X) ^ 2 * (1 + X) : PowerSeries ℚ) = 1 - X ^ 1 - X ^ 2 + X ^ 3 by ring,
    show (X * (2 + X - X ^ 2 - X ^ 3) : PowerSeries ℚ) = X ^ 1 + X ^ 1 + X ^ 2 - X ^ 3 - X ^ 4 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 5 with h | h
  · have : a 0 = 0 := by decide
    have : a 1 = 2 := by decide
    interval_cases n <;> norm_num [*, aF]
  · have := R n h
    split_ifs <;> first | omega | linarith
