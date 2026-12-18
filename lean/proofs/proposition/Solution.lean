import Target
import Gy.Rows

open GyH

private theorem den_rows (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (hc : ∀ i, 1 ≤ i → t x i ≤ t x (i+1)) (n : ℕ) (hn : 1 ≤ n) :
    (∀ j, 1 ≤ j → j ≤ n → 1 ≤ D (t x) (z x n) j) ∧
    (∀ j, 1 ≤ j → j < n → D (t x) (z x n) j ≤ D (t x) (z x n) (j+1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have st := step x hx 1 le_rfl
    constructor
    · intro j ha hb
      rw [show j = 1 by omega, D, st.hzn, Nat.sub_self, st.h0, sub_zero, mul_one]
      exact le_add_of_nonneg_right (st.ht 1 le_rfl (by decide)).le
    · intro j ha hb
      omega
  | succ n hn ih =>
    have st := step x hx n hn
    exact ⟨st.one_le ih.1, st.mono_ge ih.1 (fun i hi _ => hc i hi) ih.2⟩

private theorem across_rows (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (hc : ∀ i, 1 ≤ i → t x i ≤ t x (i+1))
    (n p j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p) (hpn : p ≤ n) :
    z x n p * z x p j ≤ z x n j := by
  induction n, hpn using Nat.le_induction with
  | base => rw [(step x hx p (by omega)).hzn, one_mul]
  | succ n hn ih =>
    have st := step x hx n (by omega)
    have hp := (st.hz p (by omega) hn).1
    have hj' := (st.hz j hj (by omega)).1
    have hpp := (st.hw p (by omega) (by omega)).1
    have hrow := st.ratio_ge (den_rows x hx hc n (by omega)).2
    have hr : ∀ i, j ≤ i → i ≤ n →
        z x (n+1) i / z x n i ≤ z x (n+1) j / z x n j := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi hrec =>
        intro hle
        exact (hrow i (by omega) (by omega)).trans (hrec (by omega))
    have cross := hr p hjp hn
    rw [div_le_div_iff₀ hp hj'] at cross
    apply le_of_mul_le_mul_right _ hp
    linarith only [cross, mul_le_mul_of_nonneg_left ih hpp.le]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro x hx hc n p j hj hjp hpn
  have mono : ∀ i, 1 ≤ i → t x i ≤ t x (i+1) := by
    intro i hi
    unfold t
    rw [div_le_div_iff₀ (hx _ (by omega)) (hx _ (by omega))]
    simpa only [pow_two, mul_comm] using hc i hi
  have bound := across_rows x hx mono n p j hj hjp hpn
  have a := hpos x hx p (n-p) (by omega)
  have b := hpos x hx j (p-j) (by omega)
  have c := hpos x hx j (n-j) (by omega)
  have d := hpos x hx (p+1) (n-p) (by omega)
  have e := hpos x hx (j+1) (p-j) (by omega)
  have f := hpos x hx (j+1) (n-j) (by omega)
  unfold z at bound
  change h x (j+1) (n-j) / h x j (n-j) ≤
    h x (p+1) (n-p) * h x (j+1) (p-j) / (h x p (n-p) * h x j (p-j))
  field_simp at bound ⊢
  linarith only [bound]
