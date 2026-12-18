import DigitSums.H4P.HL.E.R9c_Model

/-!
# Node R9.M3a, `U¹` part (Duet E seat r9d): "clearing denominators" — products of unboundedly
# many `U¹` dual functions are orthogonal to `μ - 1`, from a BOUNDED number of forms

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:transfer-T1`, Step 3 (l.343), which runs
[TZ18, Prop. 3.4] (Tao–Ziegler, arXiv:1603.07817, `prop:vari`, l.724–866 of the cited tex).
The case `K' = 0` of [TZ18, Prop. 3.4] ("clearing denominators", l.751–794 there) shows that a
product of `K` local dual functions along `q_j[L]` is controlled by a local Gowers norm of
`ν - 1` along `q[L']`, `q = ∏ q_j`, `L' = A^{-O(K)} L`: the number of forms stays bounded while
only the coefficient size `A^{O(K)}` grows with `K`. Since `MajorantM4` (seat r8c,
`R8c.majorantM4`) holds for **every** coefficient exponent `C_c` once `κ ≤ (32 L_max)⁻¹`, this
needs no correlation condition with an unbounded number of forms.

This file carries this out for the interior `U¹` duals `u1Dual` of `R9c_U1` (the test functions
of `U1In`), elementarily:

* `sum_shift_le_r9d`, `u1Dual_shift` — `|u1Dual(n - q a) - u1Dual(n)| ≤ 2a/L`;
* `prod_sub_prod_le_r9d` — `|∏ f_l(a) - ∏ f_l(b)| ≤ ∑ |f_l(a) - f_l(b)|` for `1`-bounded `f_l`;
* `clear_bound` — deterministic: if `|F| ≤ 1` and `|F(n - Qc) - F(n)| ≤ ρ` for `1 ≤ c ≤ T`, then
  `|∑_{[N]} (ν - 1) F| ≤ ρ ∑_{[N]} (ν + 1) + ∑_{strips} (ν + 1) + ∑_{x∈intW} |avgL_{Q,T} ν x - 1|`;
* `M4Body`, `mean_le`, `strip_le`, `moment_le` — the one- and two-form instances of
  `MajorantM4` at a fixed `X` for a general progression `Q[T]` (`Q ≤ A^{C_c}`);
* `TU1`, `famPseudo_TU1` — **`FamPseudo` for the family of `U¹_{q[L_3]}` duals (all
  `1 ≤ q ≤ A^{D_*}`), PROVED from `MajorantM4` for all `C_c`** (with any fixed `L_max ≥ 2`),
  and `u1In_TU1` (`U1In` holds for this family by construction).

No Input is used.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-! ## Deterministic part -/

/-- Shifting the summation window `[1, L]` by `a` changes a `1`-bounded sum by at most `2a`. -/
theorem sum_shift_le_r9d (ψ : ℤ → ℝ) (hψ : ∀ t, |ψ t| ≤ 1) (L a : ℕ) :
    |∑ t ∈ Icc 1 L, ψ ((t : ℤ) + a) - ∑ t ∈ Icc 1 L, ψ (t : ℤ)| ≤ 2 * a := by
  have hconv : ∀ g : ℕ → ℝ, ∑ t ∈ Icc 1 L, g t = ∑ i ∈ range L, g (i + 1) := by
    intro g
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => by rw [add_comm]
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep : ∑ t ∈ Icc 1 L, ψ ((t : ℤ) + ((a + 1 : ℕ) : ℤ)) -
        ∑ t ∈ Icc 1 L, ψ ((t : ℤ) + (a : ℤ)) =
        ψ ((L : ℤ) + 1 + a) - ψ (1 + a) := by
      rw [hconv, hconv, ← sum_sub_distrib]
      have := Finset.sum_range_sub (fun i : ℕ => ψ ((i : ℤ) + 1 + a)) L
      simp only [Nat.cast_zero, zero_add] at this
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      congr 2; ring_nf
    have h2 : |ψ ((L : ℤ) + 1 + a) - ψ (1 + a)| ≤ 2 := by
      have := hψ ((L : ℤ) + 1 + a); have := hψ (1 + a)
      rw [abs_le] at *; constructor <;> linarith
    calc |∑ t ∈ Icc 1 L, ψ ((t : ℤ) + ((a + 1 : ℕ) : ℤ)) - ∑ t ∈ Icc 1 L, ψ (t : ℤ)|
        = |(∑ t ∈ Icc 1 L, ψ ((t : ℤ) + ((a + 1 : ℕ) : ℤ)) -
            ∑ t ∈ Icc 1 L, ψ ((t : ℤ) + (a : ℤ))) +
            (∑ t ∈ Icc 1 L, ψ ((t : ℤ) + (a : ℤ)) - ∑ t ∈ Icc 1 L, ψ (t : ℤ))| := by
          rw [sub_add_sub_cancel]
      _ ≤ 2 + 2 * a := by rw [hstep]; exact (abs_add_le _ _).trans (add_le_add h2 ih)
      _ = 2 * ((a + 1 : ℕ) : ℝ) := by rw [Nat.cast_succ]; ring

/-- **Almost-periodicity of `u1Dual`**: `|u1Dual(n - qa) - u1Dual(n)| ≤ 2a/L`. -/
theorem u1Dual_shift (N q L : ℕ) (s : ℤ → ℝ) (hs : ∀ n, |s n| ≤ 1) (n : ℤ) (a : ℕ) :
    |u1Dual N q L s (n - (q : ℤ) * a) - u1Dual N q L s n| ≤ 2 * a / L := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp [u1Dual]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set ψ : ℤ → ℝ := fun t => if n - (q : ℤ) * t ∈ intW N q L then s (n - (q : ℤ) * t) else 0
  have hψ : ∀ t, |ψ t| ≤ 1 := fun t => by
    simp only [ψ]; split_ifs
    · exact hs _
    · simp
  have h1 : u1Dual N q L s (n - (q : ℤ) * a) = (1 / (L : ℝ)) * ∑ t ∈ Icc 1 L, ψ ((t : ℤ) + a) := by
    unfold u1Dual
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [ψ]
    have : n - (q : ℤ) * a - (q : ℤ) * t = n - (q : ℤ) * ((t : ℤ) + a) := by ring
    rw [this]
  have h2 : u1Dual N q L s n = (1 / (L : ℝ)) * ∑ t ∈ Icc 1 L, ψ (t : ℤ) := rfl
  rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L)]
  rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (sum_shift_le_r9d ψ hψ L a) hL'.le

/-- `|∏ f_l(a) - ∏ f_l(b)| ≤ ∑ |f_l(a) - f_l(b)|` for `1`-bounded factors. -/
theorem prod_sub_prod_le_r9d : ∀ (k : ℕ) (f : Fin k → ℤ → ℝ), (∀ l n, |f l n| ≤ 1) → ∀ a b : ℤ,
    |∏ l, f l a - ∏ l, f l b| ≤ ∑ l, |f l a - f l b|
  | 0, f, _, a, b => by simp
  | k + 1, f, hf, a, b => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := prod_sub_prod_le_r9d k (fun l => f l.succ) (fun l n => hf l.succ n) a b
    have hP : |∏ l : Fin k, f l.succ a| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ => hf l.succ a
    have hb := hf 0 b
    calc |f 0 a * ∏ l : Fin k, f l.succ a - f 0 b * ∏ l : Fin k, f l.succ b|
        = |(f 0 a - f 0 b) * ∏ l : Fin k, f l.succ a +
            f 0 b * (∏ l : Fin k, f l.succ a - ∏ l : Fin k, f l.succ b)| := by ring_nf
      _ ≤ |f 0 a - f 0 b| * 1 + 1 * ∑ l : Fin k, |f l.succ a - f l.succ b| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP (abs_nonneg _)
          · rw [abs_mul]; exact mul_le_mul hb ih (abs_nonneg _) zero_le_one
      _ = _ := by ring

/-- The two boundary strips `[1, QT] ∪ [N - QT + 1, N]`. -/
def stripsQ (N Q T : ℕ) : Finset ℤ :=
  Icc 1 ((Q * T : ℕ) : ℤ) ∪ Icc ((N : ℤ) - ((Q * T : ℕ) : ℤ) + 1) N

/-- **Clearing denominators, deterministic form.** -/
theorem clear_bound (N Q T : ℕ) (hT : 1 ≤ T) (ν F : ℤ → ℝ) (hν : ∀ n, 0 ≤ ν n)
    (hF : ∀ n, |F n| ≤ 1) (ρ : ℝ)
    (hρ : ∀ n : ℤ, ∀ c ∈ Icc 1 T, |F (n - (Q : ℤ) * c) - F n| ≤ ρ) :
    |∑ n ∈ Icc (1 : ℤ) N, (ν n - 1) * F n| ≤
      ρ * ∑ n ∈ Icc (1 : ℤ) N, (ν n + 1) + ∑ n ∈ stripsQ N Q T, (ν n + 1) +
        ∑ x ∈ intW N Q T, |avgL Q T ν x - 1| := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set S := ∑ n ∈ Icc (1 : ℤ) N, (ν n - 1) * F n
  have hab : ∀ n, |ν n - 1| ≤ ν n + 1 := fun n => by
    rw [abs_le]; constructor <;> linarith [hν n]
  -- for each `c`, the shifted sum
  set A : ℕ → ℝ := fun c => ∑ n ∈ Icc (1 : ℤ) N, (ν n - 1) * F (n - (Q : ℤ) * c)
  have hSA : ∀ c ∈ Icc 1 T, |S - A c| ≤ ρ * ∑ n ∈ Icc (1 : ℤ) N, (ν n + 1) := by
    intro c hc
    simp only [S, A, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [← mul_sub, abs_mul, mul_comm]
    have h1 := hρ n c hc
    rw [abs_sub_comm] at h1
    exact mul_le_mul h1 (hab n) (abs_nonneg _) ((abs_nonneg _).trans h1)
  -- split `A c` into the interior part and the strips
  set B : ℕ → ℝ := fun c => ∑ x ∈ intW N Q T, (ν (x + (Q : ℤ) * c) - 1) * F x
  have hAB : ∀ c ∈ Icc 1 T, |A c - B c| ≤ ∑ n ∈ stripsQ N Q T, (ν n + 1) := by
    intro c hc
    rw [mem_Icc] at hc
    have hQc0 : (0 : ℤ) ≤ (Q : ℤ) * c := by positivity
    have hQcT : (Q : ℤ) * c ≤ ((Q * T : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc.2) (by positivity)
    set P : ℤ → Prop := fun n => n - (Q : ℤ) * c ∈ intW N Q T
    have hsplit : A c = ∑ n ∈ (Icc (1 : ℤ) N).filter P, (ν n - 1) * F (n - (Q : ℤ) * c) +
        ∑ n ∈ (Icc (1 : ℤ) N).filter (fun n => ¬ P n), (ν n - 1) * F (n - (Q : ℤ) * c) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    have hB : ∑ n ∈ (Icc (1 : ℤ) N).filter P, (ν n - 1) * F (n - (Q : ℤ) * c) = B c := by
      refine Finset.sum_nbij' (fun n => n - (Q : ℤ) * c) (fun x => x + (Q : ℤ) * c) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_filter, P] at hn; exact hn.2
      · intro x hx
        have hx' := mem_intW.mp hx
        simp only [mem_filter, mem_Icc, P, add_sub_cancel_right]
        exact ⟨⟨by omega, by omega⟩, hx⟩
      · intro n _; simp
      · intro x _; simp
      · intro n _; simp
    have hR : |∑ n ∈ (Icc (1 : ℤ) N).filter (fun n => ¬ P n), (ν n - 1) * F (n - (Q : ℤ) * c)|
        ≤ ∑ n ∈ stripsQ N Q T, (ν n + 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (Icc (1 : ℤ) N).filter
        (fun n => ¬ P n)) ?_ fun n _ _ => by linarith [hν n])
      · refine sum_le_sum fun n _ => ?_
        rw [abs_mul]
        calc |ν n - 1| * |F (n - (Q : ℤ) * c)| ≤ (ν n + 1) * 1 :=
              mul_le_mul (hab n) (hF _) (abs_nonneg _) (by linarith [hν n])
          _ = ν n + 1 := mul_one _
      · intro n hn
        simp only [mem_filter, mem_Icc, P, mem_intW, not_and_or, not_le] at hn
        simp only [stripsQ, mem_union, mem_Icc]
        rcases hn.2 with h | h
        · left; constructor <;> omega
        · right; constructor <;> omega
    rw [hsplit, hB, add_sub_cancel_left]
    exact hR
  -- average over `c`
  have hBavg : (1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, B c =
      ∑ x ∈ intW N Q T, F x * (avgL Q T ν x - 1) := by
    simp only [B]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold avgL
    rw [← sum_mul, mul_sub, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    simp only [nsmul_eq_mul, mul_one]
    field_simp
  have hcard : ((Icc 1 T).card : ℝ) = T := by simp
  have hS_eq : S = (1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, S := by
    rw [sum_const, nsmul_eq_mul, hcard]
    field_simp
  have hmain : |S - (1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, B c| ≤
      ρ * ∑ n ∈ Icc (1 : ℤ) N, (ν n + 1) + ∑ n ∈ stripsQ N Q T, (ν n + 1) := by
    have : S - (1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, B c =
        (1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, ((S - A c) + (A c - B c)) := by
      rw [sum_congr rfl fun c _ => (sub_add_sub_cancel S (A c) (B c)), sum_sub_distrib,
        mul_sub, ← hS_eq]
    rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / T)]
    calc 1 / (T : ℝ) * |∑ c ∈ Icc 1 T, ((S - A c) + (A c - B c))|
        ≤ 1 / (T : ℝ) * ∑ _c ∈ Icc 1 T, (ρ * ∑ n ∈ Icc (1 : ℤ) N, (ν n + 1) +
            ∑ n ∈ stripsQ N Q T, (ν n + 1)) := by
          refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun c hc => (abs_add_le _ _).trans (add_le_add (hSA c hc) (hAB c hc))))
            (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; field_simp
  have hBb : |(1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, B c| ≤ ∑ x ∈ intW N Q T, |avgL Q T ν x - 1| := by
    rw [hBavg]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    calc |F x| * |avgL Q T ν x - 1| ≤ 1 * |avgL Q T ν x - 1| :=
          mul_le_mul_of_nonneg_right (hF x) (abs_nonneg _)
      _ = _ := one_mul _
  calc |S| = |(S - (1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, B c) + (1 / (T : ℝ)) * ∑ c ∈ Icc 1 T, B c| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [hmain, hBb])

/-- `∑_{x∈s} |a_x| ≤ √(#s · ∑ a_x²)`. -/
theorem sum_abs_le_sqrt (s : Finset ℤ) (a : ℤ → ℝ) :
    ∑ x ∈ s, |a x| ≤ Real.sqrt (#s * ∑ x ∈ s, a x ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun x => |a x|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  exact hcs


/-! ## The forms condition at a fixed `X` -/

/-- The body of `MajorantM4` at fixed `(X, H, b, r, y, u)` and accuracy `ε`. -/
def M4At (d : ℕ) (Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) (ε X : ℝ) (H b r : ℕ) (y u : ℤ) :
    Prop :=
  ∀ Ntz : ℕ, Ntz.Prime → 8 * Ns d (w X) H ≤ Ntz → Ntz ≤ 16 * Ns d (w X) H →
    ∀ L m : ℕ, 1 ≤ L → (L : ℝ) ≤ Lmax → 1 ≤ m → (m : ℝ) ≤ Cc →
    ∀ (jj : Fin L → ℕ), (∀ i, jj i ≤ d) →
    ∀ (t : Fin m → ℤ) (M : Fin m → ℕ),
      (∀ a, (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ M a ∧ M a ≤ Ntz) →
    ∀ (I : Finset ℤ), (∃ a₁ a₂ : ℤ, I = Icc a₁ a₂) → I ⊆ Icc 1 (Ntz : ℤ) →
      (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#I : ℝ) →
    ∀ P : Fin L → MvPolynomial (Fin m) ℤ,
      TZForms d (Apar κ (w X) ^ Cc) Ntz t M P →
        |formsAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj - 1| ≤ ε

/-- `MajorantM4` gives `M4At` eventually, uniformly. -/
theorem m4At_of {d : ℕ} {η Lmax Cc κ : ℝ} {χ : ℝ → ℝ} {w : ℝ → ℕ}
    (hM : MajorantM4 d η Lmax Cc κ χ w) (ε : ℝ) (hε : 0 < ε) :
    EvU d η w fun X H b r =>
      ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        M4At d Lmax Cc κ χ w ε X H b r y u :=
  hM ε hε

/-- **Interval means of `μ_j` (one form).** -/
theorem mean_le_r9d {d : ℕ} (hd : 1 ≤ d) {Lmax Cc κ ε X : ℝ} {χ : ℝ → ℝ} {w : ℝ → ℕ}
    {H b r : ℕ} {y u : ℤ} (hMX : M4At d Lmax Cc κ χ w ε X H b r y u) (hL1 : 1 ≤ Lmax)
    (hC1 : 1 ≤ Cc) (hκ : 0 < κ) {p : ℕ} (hp : p.Prime) (hp1 : 8 * Ns d (w X) H ≤ p)
    (hp2 : p ≤ 16 * Ns d (w X) H) (hNs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ Ns d (w X) H)
    (hN1 : 1 ≤ Ns d (w X) H) {j : ℕ} (hj : j ≤ d) (a₁ a₂ : ℤ)
    (hI : Icc a₁ a₂ ⊆ Icc 1 (Ns d (w X) H : ℤ))
    (hIs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#(Icc a₁ a₂) : ℝ)) :
    ∑ x ∈ Icc a₁ a₂, mu χ κ (w X) H b r j y u x ≤ (1 + ε) * #(Icc a₁ a₂) := by
  set N := Ns d (w X) H with hNdef
  have hNp : N ≤ p := by omega
  have hA1 := one_le_Apar_rpow κ hκ (w X) Cc (by linarith)
  have h1 := hMX p hp hp1 hp2 1 1 le_rfl (by push_cast; linarith) le_rfl (by push_cast; linarith)
    (fun _ => j) (fun _ => hj) (fun _ => 0) (fun _ => N) (fun _ => ⟨hNs, hNp⟩) (Icc a₁ a₂)
    ⟨_, _, rfl⟩ (hI.trans (Icc_subset_Icc le_rfl (by exact_mod_cast hNp))) hIs (P1r9 0)
    (tzForms_P1r9 d hd 0 N _ p (by push_cast; linarith) hA1 (by simp))
  rw [formsAvg_P1r9] at h1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hav : ∀ x ∈ Icc a₁ a₂, avgL 0 N (fun n => muP χ (w X) (Rpar κ (w X) H) (bJ b r j) y
      (u + wrapN p n)) x = mu χ κ (w X) H b r j y u x := by
    intro x hx
    have hx' := mem_Icc.mp (hI hx)
    unfold avgL
    simp only [Nat.cast_zero, zero_mul, add_zero, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    rw [wrapN_of_mem_r9 hNp hx']
    simp only [mu]
    field_simp
  rw [sum_congr rfl hav] at h1
  rcases Nat.eq_zero_or_pos #(Icc a₁ a₂) with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp
  · have hc : (0 : ℝ) < #(Icc a₁ a₂) := by exact_mod_cast hpos
    have := (abs_le.mp h1).2
    rw [div_mul_eq_mul_div, one_mul] at this
    have h3 : (Icc a₁ a₂).sum (mu χ κ (w X) H b r j y u) / ↑(#(Icc a₁ a₂)) ≤ 1 + ε := by
      linarith
    rw [div_le_iff₀ hc] at h3
    exact h3

/-- **Second moment of `U¹_{Q[T]}` averages of `μ_j` (two forms `x + Qt, x + Qt'`)** for a
general progression `Q[T]` with `Q ≤ A^{C_c}`. -/
theorem moment_le_r9d {d : ℕ} (hd : 1 ≤ d) {Lmax Cc κ ε X : ℝ} {χ : ℝ → ℝ} {w : ℝ → ℕ}
    {H b r : ℕ} {y u : ℤ} (hMX : M4At d Lmax Cc κ χ w ε X H b r y u) (hL2 : 2 ≤ Lmax)
    (hC2 : 2 ≤ Cc) (hκ : 0 < κ) (hR1 : 1 ≤ Rpar κ (w X) H) {p : ℕ} (hp : p.Prime)
    (hp1 : 8 * Ns d (w X) H ≤ p) (hp2 : p ≤ 16 * Ns d (w X) H)
    (hNs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ Ns d (w X) H)
    (hN1 : 1 ≤ Ns d (w X) H) {j : ℕ} (hj : j ≤ d) (Q T : ℕ) (hQ1 : 1 ≤ Q)
    (hQA : (Q : ℝ) ≤ Apar κ (w X) ^ Cc) (hTs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ T)
    (hT1 : 1 ≤ T) (hQT : Q * T ≤ Ns d (w X) H) :
    ∑ x ∈ intW (Ns d (w X) H) Q T, (avgL Q T (fun n => mu χ κ (w X) H b r j y u n) x - 1) ^ 2 ≤
      3 * ε * Ns d (w X) H := by
  set N := Ns d (w X) H with hNdef
  have hNp : N ≤ p := by omega
  have hA1 := one_le_Apar_rpow κ hκ (w X) Cc (by linarith)
  set μ : ℤ → ℝ := fun n => mu χ κ (w X) H b r j y u n with hμdef
  set μw : ℤ → ℝ := fun n => muP χ (w X) (Rpar κ (w X) H) (bJ b r j) y (u + wrapN p n)
    with hμwdef
  have hμw0 : ∀ n, 0 ≤ μw n := fun n => by
    have := muP_ge χ (w X) (Rpar κ (w X) H) hR1 (bJ b r j) y (u + wrapN p n)
    simp only [μw]; linarith
  have hagree : ∀ x ∈ intW N Q T, avgL Q T μ x = avgL Q T μw x := by
    intro x hx
    have hx' := mem_intW.mp hx
    unfold avgL
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [mem_Icc] at ht
    have hqt0 : (0 : ℤ) ≤ (Q : ℤ) * t := by positivity
    have hqtL : (Q : ℤ) * t ≤ ((Q * T : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2) (by positivity)
    simp only [μ, μw, mu]
    rw [wrapN_of_mem_r9 hNp ⟨by omega, by omega⟩]
  have hIsub : intW N Q T ⊆ Icc 1 (N : ℤ) := by
    intro x hx
    have hx' := mem_intW.mp hx
    have : (0 : ℤ) ≤ ((Q * T : ℕ) : ℤ) := by positivity
    rw [mem_Icc]; omega
  have hcardI : #(Icc (1 : ℤ) N) = N := by simp [Int.card_Icc]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hIs : (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#(Icc (1 : ℤ) N) : ℝ) := by
    rw [hcardI]; exact hNs
  have hTp : T ≤ p := ((Nat.le_mul_of_pos_left _ hQ1).trans (hQT.trans hNp))
  have h1 := hMX p hp hp1 hp2 1 1 le_rfl (by push_cast; linarith) le_rfl (by push_cast; linarith)
    (fun _ => j) (fun _ => hj) (fun _ => 0) (fun _ => T) (fun _ => ⟨hTs, hTp⟩)
    (Icc 1 (N : ℤ)) ⟨_, _, rfl⟩ (Icc_subset_Icc le_rfl (by exact_mod_cast hNp)) hIs
    (P1r9 Q) (tzForms_P1r9 d hd Q T _ p hQA hA1 (by exact_mod_cast hQT.trans hNp))
  have h2 := hMX p hp hp1 hp2 2 2 (by norm_num) (by exact_mod_cast hL2) (by norm_num)
    (by exact_mod_cast hC2) (fun _ => j) (fun _ => hj) (fun _ => 0) (fun _ => T)
    (fun _ => ⟨hTs, hTp⟩) (Icc 1 (N : ℤ)) ⟨_, _, rfl⟩
    (Icc_subset_Icc le_rfl (by exact_mod_cast hNp)) hIs
    (P2r9 Q 0) (tzForms_P2r9 d hd Q T hQ1 0 _ p hQA hA1
      (by rw [abs_zero, zero_add]; exact_mod_cast hQT.trans hNp))
  rw [formsAvg_P1r9] at h1
  have hsq := piece_le_r9 χ (w X) (Rpar κ (w X) H) b r j μw 1 zero_le_one hR1 y u p
    (fun n => by rw [one_mul, abs_of_nonneg (hμw0 n)]) Q T hT1 0 (Icc 1 (N : ℤ))
    (by rw [hcardI]; omega)
  simp only [add_zero] at hsq
  rw [hcardI] at h1 hsq
  have hmean : (1 - ε) * N ≤ ∑ x ∈ Icc (1 : ℤ) N, avgL Q T μw x := by
    have := (abs_le.mp h1).1
    have h' : (1 / (N : ℝ)) * ∑ x ∈ Icc (1 : ℤ) N, avgL Q T μw x ≥ 1 - ε := by linarith
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ hN0] at h'
    linarith
  have hsecond : ∑ x ∈ Icc (1 : ℤ) N, avgL Q T μw x ^ 2 ≤ (1 + ε) * N := by
    have := (abs_le.mp h2).2
    calc ∑ x ∈ Icc (1 : ℤ) N, avgL Q T μw x ^ 2
        ≤ 1 ^ 2 * (N : ℝ) * formsAvg χ (w X) (Rpar κ (w X) H) b r y u p (Icc 1 (N : ℤ))
            (fun _ => 0) (fun _ => T) (P2r9 Q 0) (fun _ => j) := hsq
      _ ≤ 1 ^ 2 * (N : ℝ) * (1 + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 + ε) * N := by ring
  calc ∑ x ∈ intW N Q T, (avgL Q T μ x - 1) ^ 2
      = ∑ x ∈ intW N Q T, (avgL Q T μw x - 1) ^ 2 :=
        sum_congr rfl fun x hx => by rw [hagree x hx]
    _ ≤ ∑ x ∈ Icc (1 : ℤ) N, (avgL Q T μw x - 1) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hIsub fun x _ _ => sq_nonneg _
    _ = ∑ x ∈ Icc (1 : ℤ) N, avgL Q T μw x ^ 2 -
          2 * ∑ x ∈ Icc (1 : ℤ) N, avgL Q T μw x + N := by
        have : ∑ x ∈ Icc (1 : ℤ) N, (avgL Q T μw x - 1) ^ 2 =
            ∑ x ∈ Icc (1 : ℤ) N, (avgL Q T μw x ^ 2 - 2 * avgL Q T μw x + 1) :=
          sum_congr rfl fun x _ => by ring
        rw [this, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const, hcardI,
          nsmul_eq_mul, mul_one]
    _ ≤ 3 * ε * N := by nlinarith

end H4P.HL.E.R9
