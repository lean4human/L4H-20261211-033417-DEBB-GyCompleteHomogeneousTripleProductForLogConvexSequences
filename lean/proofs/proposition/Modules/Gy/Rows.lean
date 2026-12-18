import Mathlib

namespace GyH

noncomputable def D (t z : ℕ → ℝ) (j : ℕ) := z j + t j * (1 - z (j-1))

structure Step (n : ℕ) (t z w : ℕ → ℝ) : Prop where
  hn : 1 ≤ n
  h0 : z 0 = 0
  hw0 : w 0 = 0
  hzn : z n = 1
  hwn : w (n+1) = 1
  hz : ∀ j, 1 ≤ j → j ≤ n → 0 < z j ∧ z j ≤ 1
  hw : ∀ j, 1 ≤ j → j ≤ n+1 → 0 < w j ∧ w j ≤ 1
  ht : ∀ j, 1 ≤ j → j ≤ n+1 → 0 < t j
  recurrence : ∀ j, 1 ≤ j → j ≤ n → w j = z j / D t z j

namespace Step

variable {n : ℕ} {t z w : ℕ → ℝ} (h : Step n t z w)

include h

theorem den_pos {j : ℕ} (ha : 1 ≤ j) (hb : j ≤ n) : 0 < D t z j := by
  have hp : z (j-1) ≤ 1 := by
    by_cases he : j = 1
    · simp [he, h.h0]
    exact (h.hz _ (by omega) (by omega)).2
  exact add_pos_of_pos_of_nonneg (h.hz j ha hb).1
    (mul_nonneg (h.ht j ha (by omega)).le (sub_nonneg.mpr hp))

private theorem eqn {j : ℕ} (hj : j ≤ n+1) : w j * D t z j = z j := by
  by_cases he : j = 0
  · simp [he, h.h0, h.hw0]
  by_cases hn : j = n+1
  · simp [hn, h.hwn, D, h.hzn]
  exact (div_eq_iff (h.den_pos (by omega) (by omega)).ne').mp
    (h.recurrence j (by omega) (by omega)).symm |>.symm

private lemma base_identity (j : ℕ) (hb : j ≤ n+1) :
    D t w j - 1 = (1 - w j) * (D t z j - 1) +
      t j * w (j-1) * (D t z (j-1) - 1) := by
  have e := h.eqn hb
  have ep := h.eqn (show j-1 ≤ n+1 by omega)
  unfold D at *
  linear_combination e - t j * ep

theorem one_le (hd : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ D t z j) :
    ∀ j, 1 ≤ j → j ≤ n+1 → 1 ≤ D t w j := by
  intro j ha hb
  apply sub_nonneg.mp
  rw [h.base_identity j hb]
  apply add_nonneg
  · by_cases he : j = n+1
    · simp [he, h.hwn]
    exact mul_nonneg (sub_nonneg.mpr (h.hw _ ha hb).2) (sub_nonneg.mpr (hd _ ha (by omega)))
  · by_cases he : j = 1
    · simp [he, h.hw0]
    exact mul_nonneg (mul_nonneg (h.ht _ ha hb).le (h.hw _ (by omega) (by omega)).1.le)
      (sub_nonneg.mpr (hd _ (by omega) (by omega)))

private lemma adjacent_identity (j : ℕ) (hb : j ≤ n) :
    D t z j * (D t w j - D t w (j+1)) =
      (1 - w (j+1)) * (D t z j - D t z (j+1)) +
      t j * w (j-1) * (D t z (j-1) - D t z j) +
      (t j - t (j+1)) * (D t z j - 1) := by
  have e := h.eqn (show j ≤ n+1 by omega)
  have ep := h.eqn (show j-1 ≤ n+1 by omega)
  have en := h.eqn (show j+1 ≤ n+1 by omega)
  simp only [D, Nat.add_sub_cancel] at e ep en ⊢
  linear_combination (1 + t (j+1)) * e - t j * ep - en

theorem mono_le (hd : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ D t z j)
    (ht : ∀ j, 1 ≤ j → j ≤ n → t (j+1) ≤ t j)
    (hm : ∀ j, 1 ≤ j → j < n → D t z (j+1) ≤ D t z j) :
    ∀ j, 1 ≤ j → j < n+1 → D t w (j+1) ≤ D t w j := by
  intro j ha hb
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (h.den_pos ha (by omega))
  rw [h.adjacent_identity j (by omega)]
  refine add_nonneg (add_nonneg ?_ ?_) (mul_nonneg
    (sub_nonneg.mpr (ht j ha (by omega))) (sub_nonneg.mpr (hd j ha (by omega))))
  · by_cases he : j = n
    · simp [he, h.hwn]
    exact mul_nonneg (sub_nonneg.mpr (h.hw _ (by omega) (by omega)).2)
      (sub_nonneg.mpr (hm _ ha (by omega)))
  · by_cases he : j = 1
    · simp [he, h.hw0]
    have hh := hm (j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel ha] at hh
    exact mul_nonneg (mul_nonneg (h.ht _ ha (by omega)).le
      (h.hw _ (by omega) (by omega)).1.le) (sub_nonneg.mpr hh)

theorem mono_ge (hd : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ D t z j)
    (ht : ∀ j, 1 ≤ j → j ≤ n → t j ≤ t (j+1))
    (hm : ∀ j, 1 ≤ j → j < n → D t z j ≤ D t z (j+1)) :
    ∀ j, 1 ≤ j → j < n+1 → D t w j ≤ D t w (j+1) := by
  intro j ha hb
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (h.den_pos ha (by omega))
  rw [h.adjacent_identity j (by omega)]
  refine add_nonpos (add_nonpos ?_ ?_) (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (ht j ha (by omega))) (sub_nonneg.mpr (hd j ha (by omega))))
  · by_cases he : j = n
    · simp [he, h.hwn]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h.hw _ (by omega) (by omega)).2)
      (sub_nonpos.mpr (hm _ ha (by omega)))
  · by_cases he : j = 1
    · simp [he, h.hw0]
    have hh := hm (j-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel ha] at hh
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h.ht _ ha (by omega)).le
      (h.hw _ (by omega) (by omega)).1.le) (sub_nonpos.mpr hh)

private lemma ratio_eq {j : ℕ} (ha : 1 ≤ j) (hb : j ≤ n) :
    w j / z j = 1 / D t z j := by
  have hz := (h.hz _ ha hb).1.ne'
  rw [h.recurrence j ha hb]
  field_simp

theorem ratio_le (hm : ∀ j, 1 ≤ j → j < n → D t z (j+1) ≤ D t z j) :
    ∀ j, 1 ≤ j → j < n → w j / z j ≤ w (j+1) / z (j+1) := by
  intro j ha hb
  rw [h.ratio_eq ha (by omega), h.ratio_eq (by omega) hb]
  exact one_div_le_one_div_of_le (h.den_pos (by omega) hb) (hm j ha hb)

theorem ratio_ge (hm : ∀ j, 1 ≤ j → j < n → D t z j ≤ D t z (j+1)) :
    ∀ j, 1 ≤ j → j < n → w (j+1) / z (j+1) ≤ w j / z j := by
  intro j ha hb
  rw [h.ratio_eq ha (by omega), h.ratio_eq (by omega) hb]
  exact one_div_le_one_div_of_le (h.den_pos ha (by omega)) (hm j ha hb)

end Step



noncomputable def h (x : ℕ → ℝ) (m d : ℕ) : ℝ :=
  MvPolynomial.eval (fun i : Fin m => x (i.val + 1)) (MvPolynomial.hsymm (Fin m) ℝ d)

noncomputable def z (x : ℕ → ℝ) (n j : ℕ) : ℝ :=
  h x j (n-j) / h x (j+1) (n-j)

noncomputable def t (x : ℕ → ℝ) (j : ℕ) : ℝ := x (j+1) / x j

private def splitLast (m d : ℕ) :
    Sym (Fin (m+1)) d ⊕ Sym (Fin m) (d+1) ≃ Sym (Fin (m+1)) (d+1) :=
  ((Sym.equivCongr finSuccEquivLast).sumCongr (Equiv.refl _)).trans
    (symOptionSuccEquiv.symm.trans (Sym.equivCongr finSuccEquivLast.symm))

private theorem split_inl {m d : ℕ} (s : Sym (Fin (m+1)) d) :
    splitLast m d (.inl s) = Sym.cons (Fin.last m) s := by
  change Sym.map finSuccEquivLast.symm
    (Sym.cons none (Sym.map finSuccEquivLast s)) = _
  rw [Sym.map_cons, finSuccEquivLast_symm_none, Sym.map_map, Equiv.symm_comp_self, Sym.map_id]

private theorem split_inr {m d : ℕ} (s : Sym (Fin m) (d+1)) :
    splitLast m d (.inr s) = Sym.map Fin.castSucc s := by
  change Sym.map finSuccEquivLast.symm (Sym.map (fun i => some i) s) = _
  rw [Sym.map_map]
  exact Sym.map_congr fun _ _ => finSuccEquivLast_symm_some _

theorem h_zero (x : ℕ → ℝ) (m : ℕ) : h x m 0 = 1 := by
  simp [h]

theorem h_empty (x : ℕ → ℝ) (d : ℕ) : h x 0 (d+1) = 0 := by
  simp [h, MvPolynomial.hsymm]

private theorem h_sum (x : ℕ → ℝ) (m d : ℕ) :
    h x m d = ∑ s : Sym (Fin m) d,
      ((s : Multiset (Fin m)).map (fun i => x (i.val+1))).prod := by
  unfold h MvPolynomial.hsymm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Multiset.prod_hom']
  simp only [MvPolynomial.eval_X]
  rfl

theorem recurrence (x : ℕ → ℝ) (m d : ℕ) :
    h x (m+1) (d+1) = h x m (d+1) + x (m+1) * h x (m+1) d := by
  rw [h_sum, h_sum, h_sum, ← Equiv.sum_comp (splitLast m d), Fintype.sum_sum_type,
    add_comm, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    rw [split_inr, Sym.coe_map, Multiset.map_map]
    rfl
  · apply Finset.sum_congr rfl
    intro s _
    rw [split_inl, Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons]
    rfl

theorem hpos (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (m d : ℕ) (hm : 1 ≤ m) : 0 < h x m d := by
  induction d generalizing m with
  | zero => rw [h_zero]; exact one_pos
  | succ d ih =>
    induction m with
    | zero => omega
    | succ m ih' =>
      rw [recurrence]
      apply add_pos_of_nonneg_of_pos
      · cases m with
        | zero => rw [h_empty]
        | succ m => exact (ih' (by omega)).le
      · exact mul_pos (hx _ hm) (ih _ hm)

private theorem z_bounds (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (n j : ℕ) (hj : 1 ≤ j) : 0 < z x n j ∧ z x n j ≤ 1 := by
  unfold z
  have hd := hpos x hx (j+1) (n-j) (by omega)
  refine ⟨div_pos (hpos x hx _ _ hj) hd, (div_le_one hd).mpr ?_⟩
  cases n-j with
  | zero => rw [h_zero, h_zero]
  | succ d =>
    rw [recurrence]
    exact le_add_of_nonneg_right (mul_pos (hx _ (by omega)) (hpos x hx _ _ (by omega))).le

private theorem z_rec (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (n j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ n) :
    z x (n+1) j = z x n j / D (t x) (z x n) j := by
  let d := n-j
  have h1 := hpos x hx j d hj
  have h2 := hpos x hx j (d+1) hj
  have h3 := hpos x hx (j+1) d (by omega)
  have h4 := hpos x hx (j+1) (d+1) (by omega)
  have xj := hx j hj
  have prev : h x j (d+1) = h x (j-1) (d+1) + x j * h x j d := by
    simpa only [Nat.sub_add_cancel hj] using recurrence x (j-1) d
  have hprev : 1 - z x n (j-1) = x j * h x j d / h x j (d+1) := by
    unfold z
    rw [show n-(j-1) = d+1 by unfold d; omega, Nat.sub_add_cancel hj]
    field_simp
    linarith only [prev]
  have hd : D (t x) (z x n) j =
      (h x j d * h x (j+1) (d+1)) / (h x (j+1) d * h x j (d+1)) := by
    unfold D
    rw [hprev, recurrence x j d]
    unfold t z
    change h x j d / h x (j+1) d + x (j+1) / x j *
      (x j * h x j d / h x j (d+1)) = _
    field_simp
  rw [hd]
  unfold z
  rw [show n+1-j = d+1 by unfold d; omega]
  change h x j (d+1) / h x (j+1) (d+1) = h x j d / h x (j+1) d / _
  field_simp

theorem step (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (n : ℕ) (hn : 1 ≤ n) : Step n (t x) (z x n) (z x (n+1)) where
  hn := hn
  h0 := by cases n with
    | zero => omega
    | succ n => simp [z, h_empty]
  hw0 := by simp [z, h_empty]
  hzn := by simp [z, h_zero]
  hwn := by simp [z, h_zero]
  hz := fun j hj _ => z_bounds x hx n j hj
  hw := fun j hj _ => z_bounds x hx (n+1) j hj
  ht := fun j hj _ => div_pos (hx _ (by omega)) (hx j hj)
  recurrence := fun j hj hj' => z_rec x hx n j hj hj'

end GyH
