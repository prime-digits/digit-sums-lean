import DigitSums.H4P.SpecD5.SublatCarryDef

/-!
# Q13048 (fork A1): carry-automaton bound `|A_W(h)| ≤ ‖M(h_{m+L-1})⋯M(h_m)‖₁` (lem:carry-automaton (1))
-/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem au_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem au_e_zero : e 0 = 1 := by simp [e]

/-- digit sum on `ℕ` -/
def dsA (b n : ℕ) : ℕ := (b.digits n).sum

theorem au_sb (b n : ℕ) : sb b (n : ℤ) = dsA b n := by simp [sb, dsA]

theorem au_ds_rec (b : ℕ) (hb : 2 ≤ b) (n : ℕ) : dsA b n = n % b + dsA b (n / b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dsA]
  · unfold dsA
    rw [Nat.digits_def' (by omega) hn]; simp

theorem au_ds_split (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    ∀ lo hi : ℕ, lo < b ^ k → dsA b (hi * b ^ k + lo) = dsA b lo + dsA b hi := by
  induction k with
  | zero => intro lo hi h; have : lo = 0 := by simpa using h
            subst this; simp [dsA]
  | succ k ih =>
    intro lo hi h
    have hb0 : 0 < b := by omega
    have e1 : hi * b ^ (k + 1) + lo = lo + b * (hi * b ^ k) := by ring
    have e2 : (hi * b ^ (k + 1) + lo) / b = hi * b ^ k + lo / b := by
      rw [e1, Nat.add_mul_div_left _ _ hb0]; ring
    have e3 : (hi * b ^ (k + 1) + lo) % b = lo % b := by
      rw [e1, Nat.add_mul_mod_self_left]
    have e4 : lo / b < b ^ k := by
      rw [Nat.div_lt_iff_lt_mul hb0]; rw [pow_succ] at h; linarith
    rw [au_ds_rec b hb (hi * b ^ (k + 1) + lo), e2, e3, ih (lo / b) hi e4, au_ds_rec b hb lo]
    ring

theorem au_ds_lt (b : ℕ) (hb : 2 ≤ b) (m : ℕ) (h : m < b) : dsA b m = m := by
  rw [au_ds_rec b hb m, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; simp [dsA]

theorem au_blocksum (f : ℕ → ℂ) (n m : ℕ) :
    ∑ x ∈ range (n * m), f x = ∑ q ∈ range m, ∑ r ∈ range n, f (r + n * q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    exact Finset.sum_congr rfl (fun r _ => by rw [add_comm])

/-- carry vector: final carry `c` of `x + h` over `W` digits -/
noncomputable def vecV (b : ℕ) (γ : ℝ) (W h : ℕ) (c : Fin 2) : ℂ :=
  (1 / ((b : ℂ) ^ W)) * ∑ x ∈ range (b ^ W),
    if (x + h % b ^ W) / b ^ W = (c : ℕ) then
      e (γ * ((sb b (((x + h) % b ^ W : ℕ) : ℤ) : ℝ) - (sb b (x : ℤ) : ℝ))) else 0

theorem au_autoA_eq (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W h : ℕ) :
    autoA b γ W h = ∑ c : Fin 2, vecV b γ W h c := by
  unfold autoA vecV
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hn : 0 < b ^ W := pow_pos (by omega) W
  have hx := mem_range.mp hx
  have hm := Nat.mod_lt h hn
  have hlt : (x + h % b ^ W) / b ^ W < 2 := by
    rw [Nat.div_lt_iff_lt_mul hn]
    generalize b ^ W = B at *
    omega
  rcases (by generalize (x + h % b ^ W) / b ^ W = q at hlt ⊢; omega :
      (x + h % b ^ W) / b ^ W = 0 ∨ (x + h % b ^ W) / b ^ W = 1) with h0 | h1
  · simp [Fin.sum_univ_two, h0]
  · simp [Fin.sum_univ_two, h1]

theorem au_step_pt (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W h r q : ℕ) (c' : Fin 2)
    (hr : r < b ^ W) (hq : q < b) :
    (if (r + b ^ W * q + h % (b ^ W * b)) / (b ^ W * b) = (c' : ℕ) then
      e (γ * ((sb b (((r + b ^ W * q + h) % (b ^ W * b) : ℕ) : ℤ) : ℝ)
        - (sb b ((r + b ^ W * q : ℕ) : ℤ) : ℝ))) else 0)
    = ∑ c : Fin 2,
      (if (q + (h / b ^ W) % b + (c : ℕ)) / b = (c' : ℕ) then
          e (γ * ((((h / b ^ W) % b : ℕ) : ℝ) + ((c : ℕ) : ℝ) - (b : ℝ) * ((c' : ℕ) : ℝ))) else 0) *
      (if (r + h % b ^ W) / b ^ W = (c : ℕ) then
          e (γ * ((sb b (((r + h) % b ^ W : ℕ) : ℤ) : ℝ) - (sb b (r : ℤ) : ℝ))) else 0) := by
  have hb0 : 0 < b := by omega
  have hnpos : 0 < b ^ W := pow_pos hb0 W
  generalize hn : b ^ W = n at *
  have hH : h % (n * b) = h % n + n * ((h / n) % b) := Nat.mod_mul
  have hh'lt : h % n < n := Nat.mod_lt _ hnpos
  have hhwlt : (h / n) % b < b := Nat.mod_lt _ hb0
  generalize hh' : h % n = h' at *
  generalize hhw : (h / n) % b = hw at *
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (r + h') / n := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (r + h') % n := ⟨_, rfl⟩
  have hylt : y < n := by rw [hy]; exact Nat.mod_lt _ hnpos
  have hc0lt : c0 < 2 := by rw [hc0, Nat.div_lt_iff_lt_mul hnpos]; omega
  have hry : y + n * c0 = r + h' := by
    rw [hy, hc0]; exact Nat.mod_add_div (r + h') n
  have hxH : r + n * q + h % (n * b) = y + n * (q + hw + c0) := by
    rw [hH]; nlinarith [hry]
  have F1 : (r + n * q + h % (n * b)) / (n * b) = (q + hw + c0) / b := by
    rw [hxH, ← Nat.div_div_eq_div_mul]
    have : (y + n * (q + hw + c0)) / n = q + hw + c0 := by
      rw [Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt hylt, zero_add]
    rw [this]
  have F2 : (r + n * q + h) % (n * b) = y + n * ((q + hw + c0) % b) := by
    rw [← Nat.add_mod_mod, hxH, Nat.mod_mul]
    have h1 : (y + n * (q + hw + c0)) % n = y := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hylt]
    have h2 : (y + n * (q + hw + c0)) / n = q + hw + c0 := by
      rw [Nat.add_mul_div_left _ _ hnpos, Nat.div_eq_of_lt hylt, zero_add]
    rw [h1, h2]
  have F3 : dsA b ((r + n * q + h) % (n * b)) = dsA b y + (q + hw + c0) % b := by
    rw [F2]
    have : y + n * ((q + hw + c0) % b) = ((q + hw + c0) % b) * b ^ W + y := by rw [← hn]; ring
    rw [this, au_ds_split b hb W y ((q + hw + c0) % b) (by rw [hn]; exact hylt),
      au_ds_lt b hb _ (Nat.mod_lt _ hb0)]
  have F4 : dsA b (r + n * q) = dsA b r + q := by
    have : r + n * q = q * b ^ W + r := by rw [← hn]; ring
    rw [this, au_ds_split b hb W r q (by rw [hn]; exact hr), au_ds_lt b hb q hq]
  have F5 : (r + h) % n = y := by
    rw [hy, ← hh']; exact (Nat.add_mod_mod r h n).symm
  simp only [au_sb]
  rw [F1, F3, F4, F5]
  rw [Finset.sum_eq_single (⟨c0, hc0lt⟩ : Fin 2)]
  · have hc : (r + h') / n = c0 := hc0.symm
    simp only [hc, if_true]
    by_cases hcond : (q + hw + c0) / b = (c' : ℕ)
    · rw [if_pos hcond, if_pos hcond, ← au_e_add]
      congr 2
      have hsm : (q + hw + c0) % b + b * ((q + hw + c0) / b) = q + hw + c0 := Nat.mod_add_div _ b
      rw [hcond] at hsm
      have hsr := congrArg (Nat.cast : ℕ → ℝ) hsm
      push_cast at hsr ⊢
      rw [← mul_add]; congr 1; linarith
    · rw [if_neg hcond, if_neg hcond]; simp
  · intro c _ hne
    have : ¬ ((r + h') / n = (c : ℕ)) := by
      intro h1; apply hne; apply Fin.ext; simp only; rw [← h1, hc0]
    rw [if_neg this, mul_zero]
  · intro h1; exact absurd (mem_univ _) h1

theorem au_prod_sums (b n : ℕ) (hb : 0 < b) (hn : 0 < n) (f g : ℕ → ℂ) (sq sr : Finset ℕ) :
    (1 / (b : ℂ)) * (∑ q ∈ sq, f q) * ((1 / (n : ℂ)) * ∑ r ∈ sr, g r) =
      (1 / ((n : ℂ) * b)) * ∑ q ∈ sq, ∑ r ∈ sr, f q * g r := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (1 / (b : ℂ)) * (∑ q ∈ sq, f q) * ((1 / (n : ℂ)) * ∑ r ∈ sr, g r)
      = (1 / ((n : ℂ) * b)) * ((∑ q ∈ sq, f q) * ∑ r ∈ sr, g r) by field_simp, Finset.sum_mul_sum]

theorem au_vecV_succ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W h : ℕ) (c' : Fin 2) :
    vecV b γ (W + 1) h c' =
      ∑ c : Fin 2, carryM b γ ((h / b ^ W) % b) c' c * vecV b γ W h c := by
  have hb0 : 0 < b := by omega
  have hnpos : 0 < b ^ W := pow_pos hb0 W
  unfold vecV
  simp only [pow_succ]
  rw [au_blocksum]
  rw [Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun r hr =>
    au_step_pt b hb γ W h r q c' (mem_range.mp hr) (mem_range.mp hq)))]
  have key : ∀ c : Fin 2, carryM b γ ((h / b ^ W) % b) c' c *
      ((1 / ((b : ℂ) ^ W)) * ∑ x ∈ range (b ^ W),
        if (x + h % b ^ W) / b ^ W = (c : ℕ) then
          e (γ * ((sb b (((x + h) % b ^ W : ℕ) : ℤ) : ℝ) - (sb b (x : ℤ) : ℝ))) else 0)
      = (1 / (((b : ℂ) ^ W) * b)) * ∑ q ∈ range b, ∑ r ∈ range (b ^ W),
        (if (q + (h / b ^ W) % b + (c : ℕ)) / b = (c' : ℕ) then
          e (γ * ((((h / b ^ W) % b : ℕ) : ℝ) + ((c : ℕ) : ℝ) - (b : ℝ) * ((c' : ℕ) : ℝ))) else 0) *
        (if (r + h % b ^ W) / b ^ W = (c : ℕ) then
          e (γ * ((sb b (((r + h) % b ^ W : ℕ) : ℤ) : ℝ) - (sb b (r : ℤ) : ℝ))) else 0) := by
    intro c
    unfold carryM
    have := au_prod_sums b (b ^ W) hb0 hnpos
      (fun q => if (q + (h / b ^ W) % b + (c : ℕ)) / b = (c' : ℕ) then
          e (γ * ((((h / b ^ W) % b : ℕ) : ℝ) + ((c : ℕ) : ℝ) - (b : ℝ) * ((c' : ℕ) : ℝ))) else 0)
      (fun r => if (r + h % b ^ W) / b ^ W = (c : ℕ) then
          e (γ * ((sb b (((r + h) % b ^ W : ℕ) : ℤ) : ℝ) - (sb b (r : ℤ) : ℝ))) else 0)
      (range b) (range (b ^ W))
    push_cast at this
    exact this
  rw [Finset.sum_congr rfl (fun c _ => key c), ← Finset.mul_sum]
  push_cast
  congr 1
  calc _ = ∑ q ∈ range b, ∑ c : Fin 2, ∑ r ∈ range (b ^ W), _ :=
        Finset.sum_congr rfl (fun q _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem au_vecV_eq (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (h : ℕ) :
    ∀ W (c : Fin 2), vecV b γ W h c = prodFrom b γ h 0 W c 0 := by
  intro W
  induction W with
  | zero => intro c; fin_cases c <;> simp [vecV, prodFrom, au_e_zero, Nat.mod_one, Matrix.one_apply]
  | succ W ih =>
    intro c'
    rw [au_vecV_succ b hb]
    simp only [ih]
    show _ = (carryM b γ ((h / b ^ (0 + W)) % b) * prodFrom b γ h 0 W) c' 0
    rw [Matrix.mul_apply, zero_add]

/-! ### matrix norm facts -/

theorem au_col0_le (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖M 0 0‖ + ‖M 1 0‖ ≤ norm1 M := le_max_left _ _
theorem au_col1_le (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖M 0 1‖ + ‖M 1 1‖ ≤ norm1 M := le_max_right _ _
theorem au_norm1_nonneg (M : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ norm1 M :=
  le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) (au_col0_le M)

theorem au_norm1_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : norm1 (A * B) ≤ norm1 A * norm1 B := by
  have hA0 := au_col0_le A
  have hA1 := au_col1_le A
  have hB0 := au_col0_le B
  have hB1 := au_col1_le B
  have hnA := au_norm1_nonneg A
  have key : ∀ j : Fin 2, ‖(A * B) 0 j‖ + ‖(A * B) 1 j‖ ≤ (‖B 0 j‖ + ‖B 1 j‖) * norm1 A := by
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : ‖A 0 0 * B 0 j + A 0 1 * B 1 j‖ ≤ ‖A 0 0‖ * ‖B 0 j‖ + ‖A 0 1‖ * ‖B 1 j‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have h1 : ‖A 1 0 * B 0 j + A 1 1 * B 1 j‖ ≤ ‖A 1 0‖ * ‖B 0 j‖ + ‖A 1 1‖ * ‖B 1 j‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    have m0 := mul_le_mul_of_nonneg_left hA0 (norm_nonneg (B 0 j))
    have m1 := mul_le_mul_of_nonneg_left hA1 (norm_nonneg (B 1 j))
    nlinarith
  have e : norm1 (A * B) = max (‖(A * B) 0 0‖ + ‖(A * B) 1 0‖) (‖(A * B) 0 1‖ + ‖(A * B) 1 1‖) := rfl
  rw [e]
  refine max_le ?_ ?_
  · exact (key 0).trans (by nlinarith)
  · exact (key 1).trans (by nlinarith)

theorem au_norm1_one : norm1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1 := by
  unfold norm1; simp

theorem au_norm1_carry (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (d : ℕ) : norm1 (carryM b γ d) ≤ 1 := by
  have hb0 : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have ent : ∀ c' c : Fin 2, ‖carryM b γ d c' c‖ ≤ (1 / (b : ℝ)) * ∑ x ∈ range b,
      if (x + d + (c : ℕ)) / b = (c' : ℕ) then (1 : ℝ) else 0 := by
    intro c' c
    unfold carryM
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    split_ifs
    · exact (norm_e _).le
    · simp
  have col : ∀ c : Fin 2, ‖carryM b γ d 0 c‖ + ‖carryM b γ d 1 c‖ ≤ 1 := by
    intro c
    have h1 := ent 0 c
    have h2 := ent 1 c
    have h3 : (∑ x ∈ range b, if (x + d + (c : ℕ)) / b = ((0 : Fin 2) : ℕ) then (1 : ℝ) else 0) +
        (∑ x ∈ range b, if (x + d + (c : ℕ)) / b = ((1 : Fin 2) : ℕ) then (1 : ℝ) else 0) ≤ b := by
      rw [← Finset.sum_add_distrib]
      calc _ ≤ ∑ x ∈ range b, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
              by_cases ha : (x + d + (c : ℕ)) / b = 0
              · simp [ha]
              · by_cases hb1 : (x + d + (c : ℕ)) / b = 1
                · simp [hb1]
                · simp [ha, hb1])
        _ = b := by simp
    have : (1 / (b : ℝ)) * (∑ x ∈ range b, if (x + d + (c : ℕ)) / b = ((0 : Fin 2) : ℕ) then (1 : ℝ) else 0) +
        (1 / (b : ℝ)) * (∑ x ∈ range b, if (x + d + (c : ℕ)) / b = ((1 : Fin 2) : ℕ) then (1 : ℝ) else 0) ≤ 1 := by
      rw [← mul_add]
      calc _ ≤ (1 / (b : ℝ)) * b := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 := by field_simp
    linarith
  unfold norm1
  exact max_le (col 0) (col 1)

theorem au_norm1_prodFrom_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (h m L : ℕ) :
    norm1 (prodFrom b γ h m L) ≤ 1 := by
  induction L with
  | zero => exact au_norm1_one
  | succ L ih =>
    show norm1 (carryM b γ ((h / b ^ (m + L)) % b) * prodFrom b γ h m L) ≤ 1
    calc _ ≤ norm1 (carryM b γ ((h / b ^ (m + L)) % b)) * norm1 (prodFrom b γ h m L) :=
          au_norm1_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (au_norm1_carry b hb γ _) ih (au_norm1_nonneg _) zero_le_one
      _ = 1 := by ring

theorem au_prodFrom_add (b : ℕ) (γ : ℝ) (h m L1 L2 : ℕ) :
    prodFrom b γ h m (L1 + L2) = prodFrom b γ h (m + L1) L2 * prodFrom b γ h m L1 := by
  induction L2 with
  | zero => simp [prodFrom]
  | succ L2 ih =>
    show carryM b γ ((h / b ^ (m + (L1 + L2))) % b) * prodFrom b γ h m (L1 + L2) =
      carryM b γ ((h / b ^ (m + L1 + L2)) % b) * prodFrom b γ h (m + L1) L2 * prodFrom b γ h m L1
    rw [ih, ← Matrix.mul_assoc, Nat.add_assoc]

theorem autoA_norm_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (W m L h : ℕ) (hmL : m + L ≤ W) :
    ‖autoA b γ W h‖ ≤ norm1 (prodFrom b γ h m L) := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le hmL
  rw [au_autoA_eq b hb γ]
  simp only [au_vecV_eq b hb γ h, Fin.sum_univ_two]
  have hP : prodFrom b γ h 0 (m + L + R) =
      prodFrom b γ h (m + L) R * (prodFrom b γ h m L * prodFrom b γ h 0 m) := by
    rw [au_prodFrom_add b γ h 0 (m + L) R, au_prodFrom_add b γ h 0 m L, zero_add, zero_add]
  rw [hP]
  refine ((norm_add_le _ _).trans (au_col0_le _)).trans ?_
  have n1 := au_norm1_prodFrom_le b hb γ h (m + L) R
  have n2 := au_norm1_prodFrom_le b hb γ h 0 m
  have n3 := au_norm1_nonneg (prodFrom b γ h m L)
  calc _ ≤ norm1 (prodFrom b γ h (m + L) R) * norm1 (prodFrom b γ h m L * prodFrom b γ h 0 m) :=
        au_norm1_mul _ _
    _ ≤ 1 * (norm1 (prodFrom b γ h m L) * norm1 (prodFrom b γ h 0 m)) := by
        refine mul_le_mul n1 (au_norm1_mul _ _) (au_norm1_nonneg _) zero_le_one
    _ ≤ 1 * (norm1 (prodFrom b γ h m L) * 1) := by
        gcongr
    _ = _ := by ring

/-! ### block lemma -/

theorem au_prodFrom_congr (b : ℕ) (γ : ℝ) (h1 h2 m1 m2 L : ℕ)
    (H : ∀ j, j < L → (h1 / b ^ (m1 + j)) % b = (h2 / b ^ (m2 + j)) % b) :
    prodFrom b γ h1 m1 L = prodFrom b γ h2 m2 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    show carryM b γ ((h1 / b ^ (m1 + L)) % b) * prodFrom b γ h1 m1 L =
      carryM b γ ((h2 / b ^ (m2 + L)) % b) * prodFrom b γ h2 m2 L
    rw [H L (Nat.lt_succ_self L), ih (fun j hj => H j (Nat.lt_succ_of_lt hj))]

theorem au_digit_mod (b : ℕ) (hb : 2 ≤ b) (a L j : ℕ) (hj : j < L) :
    ((a % b ^ L) / b ^ j) % b = (a / b ^ j) % b := by
  have hb0 : 0 < b := by omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have e1 : b ^ (j + t + 1) = (b ^ j * b) * b ^ t := by ring
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, e1, Nat.mod_mul_right_mod]

theorem prodFrom_block (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (h m L : ℕ) :
    prodFrom b γ h m L = prodFrom b γ ((h / b ^ m) % b ^ L) 0 L := by
  refine au_prodFrom_congr b γ _ _ _ _ _ (fun j hj => ?_)
  rw [zero_add, au_digit_mod b hb _ L j hj, Nat.div_div_eq_div_mul, ← pow_add]

end H4P.SpecD5

#print axioms H4P.SpecD5.autoA_norm_le
#print axioms H4P.SpecD5.prodFrom_block
