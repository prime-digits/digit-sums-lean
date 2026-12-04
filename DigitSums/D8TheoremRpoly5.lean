import DigitSums.D8TheoremRpoly4
import DigitSums.UstarTypeIIa

/-!
# D8 §4: Theorem R^poly, the small frequencies — P6 applied, and the sieve step (work package D8-R5)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 9f926721…), Section `sec:few`, proof of Theorem `thm:wg14-poly`, paragraphs "Small
frequencies, from `Λ` to `Λ̃_W`" (end) and "Small frequencies, from `Λ̃_W` to `M`" (the sieve
display).

* Part 1 (item (a)): the Taylor split for a complex weight (`Sn_sub_SwC_le`, `lam_to_tildeC_U2`),
  so that `Λ̃_W` with a possibly non-real `χ̃` is covered (Definition 4.3 of [MTW] as stated in
  `D8TheoremRpoly.IsSiegelZero` does not say that `χ̃` is real); `|Λ̃_W| ≤ 2W/φ(W)`
  (`norm_LamTildeSiegel_le`, `norm_LamTilde0_le`); `U2norm` depends only on `[1, N]`
  (`U2norm_congr`); and **P6 applied** (`lam_to_tildeW_siegel`, `lam_to_tildeW_none`):
  `|S(α) - S̃_W(α)| ≤ 2^{1/4} N ‖H‖_A C₆ e^{-(log w)^{c₂}} + (√(0.73 nL)√(2(n+1)) + 4(W/φ(W))(n+1)) X^K`.
* Part 2 (item (b)): the sieve inequality of the paragraph "from `Λ̃_W` to `M`"
  (`sieve_error_le`, with `#{m<t odd : d∣m} = t/(2d) + ε`, `|ε| ≤ 1`, `card_odd_dvd`); the main term
  of `I₁` by `1_{d∣m} = (1/d)Σ_b e(bm/d)` with the twisted sums (`b ≠ 0`) bounded by a parameter `Δ`
  (`I1_main`); and the same with the FL weights (`I1_FL`, `odd_Podd`).
* Part 3 (for item (d)): every Dirichlet character modulo `1`, `4`, `8` is real (`char_real_small`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly5

open Finset Real DigitSums
open DigitSums.D8TheoremRpoly4 (Dr Hk Ht rhoK PK sum_Lam_rho_le sum_rho_le U2norm_nonneg Ht_eq
  W_Ht_le)
open DigitSums.D8Analytic5 (Tr)

/-! ## Part 1: complex weights and P6 -/

/-- `S̃(α) = Σ_{m<n} f(m) e(α D(m))` for a complex weight `f`. -/
noncomputable def SwC (n : ℕ) (f : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ m ∈ range n, f m * ee (α * Dr n m)

open ArithmeticFunction in
/-- **The Taylor split** for a complex weight: `|S - S̃| ≤ |Σ (Λ - f) H| + Σ (Λ + |f|)|ρ_K(δD)|`. -/
theorem Sn_sub_SwC_le (n K : ℕ) (μ δ : ℝ) (f : ℕ → ℂ) :
    ‖DigitSums.Sn n (μ + δ) - SwC n f (μ + δ)‖ ≤
      ‖∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K μ δ m‖ +
        (∑ m ∈ range n, Λ m * ‖rhoK K (δ * Dr n m)‖ +
          ∑ m ∈ range n, ‖f m‖ * ‖rhoK K (δ * Dr n m)‖) := by
  have hsplit : DigitSums.Sn n (μ + δ) - SwC n f (μ + δ) =
      ∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K μ δ m +
        ∑ m ∈ range n, ((Λ m : ℂ) - f m) * (ee (μ * Dr n m) * rhoK K (δ * Dr n m)) := by
    unfold DigitSums.Sn SwC
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    have h1 : ee ((μ + δ) * ((s m : ℝ) - s (n - m))) =
        ee (μ * Dr n m) * (PK K (δ * Dr n m) + rhoK K (δ * Dr n m)) := by
      rw [rhoK, add_sub_cancel, ← ee_add]; unfold Dr; ring_nf
    have h2 : ee ((μ + δ) * Dr n m) = ee ((μ + δ) * ((s m : ℝ) - s (n - m))) := rfl
    rw [h2, h1, Hk]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [norm_mul, norm_mul, norm_ee, one_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]

open ArithmeticFunction in
/-- The second sum for a complex weight `‖f‖ ≤ c`. -/
theorem sum_weightC_rho_le {n B : ℕ} (hn : n < 2 ^ B) (hB : 1 ≤ B) {K : ℕ} (hK : 1 ≤ K)
    (δ : ℝ) (f : ℕ → ℂ) {c : ℝ} (hfc : ∀ m, ‖f m‖ ≤ c) :
    ∑ m ∈ range n, ‖f m‖ * ‖rhoK K (δ * Dr n m)‖ ≤
      c * (2 * (n + 1) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B / K) ^ K) := by
  have h := D8TheoremRpoly4.sum_weight_rho_le hn hB hK δ (fun m => ‖f m‖) (fun m => norm_nonneg _)
    hfc
  have hc : 0 ≤ c := (norm_nonneg _).trans (hfc 0)
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ K) (by positivity)) hc)
  rw [div_le_div_iff_of_pos_right hKr]
  have : 0 ≤ Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * B := by positivity
  nlinarith

/-- `U2norm N f` depends only on the values of `f` on `[1, N]`. -/
theorem U2norm_congr (N : ℕ) {f g : ℤ → ℂ} (h : ∀ x : ℤ, 1 ≤ x → x ≤ N → f x = g x) :
    D8TheoremRpoly.U2norm N f = D8TheoremRpoly.U2norm N g := by
  have e : (fun x : ℤ => if 1 ≤ x ∧ x ≤ N then f x else 0) =
      fun x : ℤ => if 1 ≤ x ∧ x ≤ N then g x else 0 := by
    funext x; split_ifs with hx
    · exact h x hx.1 hx.2
    · rfl
  have key : ∀ y : ℤ, (if 1 ≤ y ∧ y ≤ N then f y else 0) = (if 1 ≤ y ∧ y ≤ N then g y else 0) :=
    fun y => congrFun e y
  unfold D8TheoremRpoly.U2norm D8TheoremRpoly.U2pow4
  simp only [key]

open ArithmeticFunction in
/-- **The step "from `Λ` to `Λ̃_W`"** for a complex weight `f` with `f(0) = 0`, `‖f‖ ≤ c`. -/
theorem lam_to_tildeC_U2 (h5 : D1Main.P5) {n L : ℕ} (hL : 1 ≤ L) (hn2 : 2 ≤ n) (hn : n < 2 ^ L)
    {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ) (f : ℕ → ℂ) {c : ℝ} (hfc : ∀ m, ‖f m‖ ≤ c)
    (hfz : f 0 = 0) :
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) - SwC n f ((ν : ℝ) / 2 + δ)‖ ≤
      2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) *
          (((L : ℝ) ^ 2) ^ (Tr n 0 L + 1) *
            (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
          D8TheoremRpoly.U2norm (n - 1) (fun x : ℤ => ((Λ x.toNat : ℝ) : ℂ) - f x.toNat) +
        (Real.sqrt (0.73 * n * L) * Real.sqrt (2 * (n + 1)) + c * (2 * (n + 1))) *
          (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K := by
  have hsplit := Sn_sub_SwC_le n K ((ν : ℝ) / 2) δ f
  have h1 := sum_Lam_rho_le h5 (by omega) hn hL hK δ
  have h2 := sum_weightC_rho_le hn hL hK δ f hfc
  set g : ℤ → ℂ := fun x : ℤ => ((Λ x.toNat : ℝ) : ℂ) - f x.toNat with hg
  have hsum : ∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K ((ν : ℝ) / 2) δ m =
      ∑ m ∈ Icc 1 (n - 1), g m * Ht n L K ν δ m := by
    rw [← sum_subset (s₁ := Icc 1 (n - 1)) (s₂ := range n)
      (fun x hx => by simp only [mem_Icc] at hx; simp only [mem_range]; omega)
      (fun x hx hx' => ?_)]
    · refine sum_congr rfl fun m hm => ?_
      have hm' : m ≤ n := by simp only [mem_Icc] at hm; omega
      rw [Ht_eq hL hn ν δ hm', hg]
      simp only [Int.toNat_natCast]
    · have : x = 0 := by simp only [mem_Icc, mem_range] at hx hx'; omega
      subst this
      simp [hfz]
  have h3 : ‖∑ m ∈ range n, ((Λ m : ℂ) - f m) * Hk n K ((ν : ℝ) / 2) δ m‖ ≤
      2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) *
          (((L : ℝ) ^ 2) ^ (Tr n 0 L + 1) *
            (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
          D8TheoremRpoly.U2norm (n - 1) g := by
    rw [hsum]
    refine (D8TheoremRpoly3.sum_mul_le_U2 (n - 1) L (by omega) (by omega) g _).trans ?_
    have hW := W_Ht_le hL hn K ν δ
    have hU := U2norm_nonneg (n - 1) g
    have hc : (0 : ℝ) ≤ 2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hc) hU
  have hc : 0 ≤ c := (norm_nonneg _).trans (hfc 0)
  have e4 : c * (2 * (n + 1) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K) =
      c * (2 * (n + 1)) * (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K := by ring
  rw [e4] at h2
  linarith

/-- `W/φ(W) ≥ 0`. -/
lemma Wratio_nonneg (w : ℝ) :
    0 ≤ (D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ) := by positivity

/-- `|Λ̃_W(m)| ≤ 2 W/φ(W)` (Siegel case, any character with `β ≤ 1`). -/
theorem norm_LamTildeSiegel_le (w : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) {β : ℝ} (hβ : β ≤ 1)
    (m : ℤ) : ‖D8TheoremRpoly.LamTildeSiegel w q χ β m‖ ≤
      2 * ((D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ)) := by
  have hR := Wratio_nonneg w
  unfold D8TheoremRpoly.LamTildeSiegel
  split_ifs with h1 h2
  · have hnorm : ‖((D8TheoremRpoly.Wof w : ℝ) : ℂ) / ((Nat.totient (D8TheoremRpoly.Wof w) : ℝ) : ℂ)‖ =
        (D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ) := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    rw [norm_mul]
    push_cast at hnorm ⊢
    rw [hnorm, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ hR
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hm1 : (1 : ℝ) ≤ (m.toNat : ℝ) := by
      have : 1 ≤ m.toNat := by omega
      exact_mod_cast this
    have hp0 : 0 ≤ (m.toNat : ℝ) ^ (β - 1) := Real.rpow_nonneg (by positivity) _
    have hp1 : (m.toNat : ℝ) ^ (β - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
    rw [abs_of_nonneg hp0]
    have := DirichletCharacter.norm_le_one χ (m.toNat : ZMod q)
    nlinarith [norm_nonneg (χ (m.toNat : ZMod q))]
  · simp; positivity
  · simp; positivity

/-- `|Λ̃_W(m)| ≤ W/φ(W)` without a Siegel zero. -/
theorem norm_LamTilde0_le (w : ℝ) (m : ℤ) : ‖D8TheoremRpoly.LamTilde0 w m‖ ≤
    2 * ((D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ)) := by
  have hR := Wratio_nonneg w
  unfold D8TheoremRpoly.LamTilde0
  split_ifs <;> simp [abs_of_nonneg hR] <;> linarith

open ArithmeticFunction in
lemma LamZ_sub_eq (F : ℤ → ℂ) (x : ℤ) (hx : 1 ≤ x) :
    D8TheoremRpoly.LamZ x - F x = ((Λ x.toNat : ℝ) : ℂ) - F ((x.toNat : ℕ) : ℤ) := by
  unfold D8TheoremRpoly.LamZ
  rw [if_pos hx, Int.toNat_of_nonneg (by omega)]

/-- The common hypotheses on `w`: P6's range at `N = n - 1 ≥ 3`. -/
def WRange (c₂ : ℝ) (N : ℕ) (w : ℝ) : Prop :=
  3 ≤ N ∧ Real.exp (Real.log (Real.log N) ^ (1 / c₂)) ≤ w ∧
    w ≤ Real.exp (Real.log N ^ ((1 : ℝ) / 10))

/-- The explicit bound of the step "from `Λ` to `Λ̃_W`" after P6. -/
noncomputable def E1 (c₂ C₆ : ℝ) (n L K : ℕ) (δ w R : ℝ) : ℝ :=
  2 ^ ((1 : ℝ) / 4) * ((n - 1 : ℕ) : ℝ) *
      (((L : ℝ) ^ 2) ^ (Ttot' n L + 1) *
        (2 * K * (1 + 2 * Real.pi * |δ| * (3 * L ^ 2 + 3 * L)) ^ (2 * K))) *
      (C₆ * Real.exp (-(Real.log w ^ c₂))) +
    (Real.sqrt (0.73 * n * L) * Real.sqrt (2 * (n + 1)) + 2 * R * (2 * (n + 1))) *
      (4 * Real.pi ^ 2 * Real.exp 1 * δ ^ 2 * L / K) ^ K
where
  /-- the number of transitions read by `Φ` -/
  Ttot' (n L : ℕ) : ℕ := Tr n 0 L

/-- **P6 applied, Siegel case** (D8 §4, proof of `thm:wg14-poly`, "Lemma `lem:wg14-sup` and P6
bound the first term"): with `S̃_W(α) = Σ_{m<n} Λ̃_W(m) e(αD(m))`,
`|S(α) - S̃_W(α)| ≤ E1`, where `R = W/φ(W)`. -/
theorem lam_to_tildeW_siegel {c₂ C₆ : ℝ} (h6 : D8TheoremRpoly.P6K c₂ C₆) (h5 : D1Main.P5)
    {n L : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) {w : ℝ} (hw : WRange c₂ (n - 1) w)
    {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ)
    (hS : D8TheoremRpoly.IsSiegelZero w q χ β) :
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) -
        SwC n (fun m => D8TheoremRpoly.LamTildeSiegel w q χ β m) ((ν : ℝ) / 2 + δ)‖ ≤
      E1 c₂ C₆ n L K δ w ((D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w))) := by
  obtain ⟨hN3, hw1, hw2⟩ := hw
  have hβ : β ≤ 1 := hS.2.2.2.2.1.le
  have h := lam_to_tildeC_U2 h5 hL (by omega) hn hK ν δ
    (fun m => D8TheoremRpoly.LamTildeSiegel w q χ β m)
    (c := 2 * ((D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ)))
    (fun m => norm_LamTildeSiegel_le w q χ hβ m)
    (by unfold D8TheoremRpoly.LamTildeSiegel; simp)
  have hP6 := (h6 (n - 1) hN3 w hw1 hw2).1 q χ β hS
  rw [U2norm_congr (n - 1) (g := fun m => D8TheoremRpoly.LamZ m -
    D8TheoremRpoly.LamTildeSiegel w q χ β m) (fun x hx1 _ => (LamZ_sub_eq _ x hx1).symm)] at h
  refine h.trans ?_
  unfold E1 E1.Ttot'
  gcongr

/-- **P6 applied, no Siegel zero of level `w`**: the same bound with `Λ̃_W = (W/φ(W)) 1_{(m,W)=1}`. -/
theorem lam_to_tildeW_none {c₂ C₆ : ℝ} (h6 : D8TheoremRpoly.P6K c₂ C₆) (h5 : D1Main.P5)
    {n L : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) {w : ℝ} (hw : WRange c₂ (n - 1) w)
    {K : ℕ} (hK : 1 ≤ K) (ν : ℤ) (δ : ℝ)
    (hS : ¬ ∃ q : ℕ, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q, ∃ β : ℝ,
      D8TheoremRpoly.IsSiegelZero w q χ β) :
    ‖DigitSums.Sn n ((ν : ℝ) / 2 + δ) -
        SwC n (fun m => D8TheoremRpoly.LamTilde0 w m) ((ν : ℝ) / 2 + δ)‖ ≤
      E1 c₂ C₆ n L K δ w ((D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w))) := by
  obtain ⟨hN3, hw1, hw2⟩ := hw
  have h := lam_to_tildeC_U2 h5 hL (by omega) hn hK ν δ
    (fun m => D8TheoremRpoly.LamTilde0 w m)
    (c := 2 * ((D8TheoremRpoly.Wof w : ℝ) / (Nat.totient (D8TheoremRpoly.Wof w) : ℝ)))
    (fun m => norm_LamTilde0_le w m)
    (by unfold D8TheoremRpoly.LamTilde0; simp)
  have hP6 := (h6 (n - 1) hN3 w hw1 hw2).2 hS
  rw [U2norm_congr (n - 1) (g := fun m => D8TheoremRpoly.LamZ m - D8TheoremRpoly.LamTilde0 w m)
    (fun x hx1 _ => (LamZ_sub_eq _ x hx1).symm)] at h
  refine h.trans ?_
  unfold E1 E1.Ttot'
  gcongr

/-! ## Part 2: the sieve step (item (b)) -/

/-- `#{m < t : d ∣ m} = ⌈t/d⌉ = (t + d - 1)/d` for `d ≥ 1`. -/
theorem card_dvd_range (d : ℕ) (hd : 1 ≤ d) :
    ∀ t : ℕ, ((range t).filter (fun m => d ∣ m)).card = (t + d - 1) / d
  | 0 => by
    simp only [range_zero, filter_empty, card_empty, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  | t + 1 => by
    have ih := card_dvd_range d hd t
    rw [range_add_one, filter_insert, show t + 1 + d - 1 = (t + d - 1) + 1 by omega, Nat.succ_div,
      show t + d - 1 + 1 = t + d by omega]
    have e : d ∣ t + d ↔ d ∣ t := by
      constructor
      · intro h; exact (Nat.dvd_add_right (dvd_refl d)).1 (by rwa [add_comm] at h)
      · intro h; exact dvd_add h (dvd_refl d)
    by_cases h : d ∣ t
    · rw [if_pos h, if_pos (e.2 h), card_insert_of_notMem (by simp), ih]
    · rw [if_neg h, if_neg (fun h' => h (e.1 h')), add_zero, ih]

lemma ceil_bounds (t d : ℕ) (hd : 1 ≤ d) :
    (t : ℝ) / d ≤ (((t + d - 1) / d : ℕ) : ℝ) ∧ (((t + d - 1) / d : ℕ) : ℝ) < t / d + 1 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set q := (t + d - 1) / d with hq
  have h1 : d * q ≤ t + d - 1 := Nat.mul_div_le _ _
  have h2 : t + d - 1 < d * q + d := by
    have := Nat.lt_mul_div_succ (t + d - 1) (show 0 < d by omega)
    rw [hq]; linarith [this, Nat.mul_succ d ((t + d - 1) / d)]
  have h1' : t ≤ d * q := by
    have : t + d - 1 < d * (q + 1) := by rw [Nat.mul_succ]; exact h2
    rcases Nat.lt_or_ge t (d * q + 1) with h | h
    · omega
    · exfalso
      have : d * (q + 1) ≤ t + d - 1 := by rw [Nat.mul_succ]; omega
      omega
  constructor
  · rw [div_le_iff₀ hdr]; have : (t : ℝ) ≤ d * q := by exact_mod_cast h1'
    linarith
  · rw [div_add_one hdr.ne', lt_div_iff₀ hdr]
    have : ((d * q : ℕ) : ℝ) + 1 ≤ (t + d : ℕ) := by
      have : d * q + 1 ≤ t + d := by omega
      exact_mod_cast this
    push_cast at this; linarith

/-- For odd `d`: `#{m < t odd : d ∣ m} = t/(2d) + ε` with `|ε| < 1` (the paper: `|ε_d(t)| ≤ 1`). -/
theorem card_odd_dvd (t d : ℕ) (hd : Odd d) :
    |((((range t).filter (fun m => m % 2 = 1 ∧ d ∣ m)).card : ℕ) : ℝ) - t / (2 * d)| ≤ 1 := by
  have hd1 : 1 ≤ d := hd.pos
  have hsplit : ((range t).filter (fun m => d ∣ m)).card =
      ((range t).filter (fun m => m % 2 = 1 ∧ d ∣ m)).card +
        ((range t).filter (fun m => 2 * d ∣ m)).card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext m; simp only [mem_filter, mem_union, mem_range]
      constructor
      · rintro ⟨hm, hdm⟩
        rcases Nat.mod_two_eq_zero_or_one m with h | h
        · right; refine ⟨hm, Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (Nat.dvd_of_mod_eq_zero h) hdm⟩
          exact (Nat.coprime_two_left.2 hd)
        · left; exact ⟨hm, h, hdm⟩
      · rintro (⟨hm, -, hdm⟩ | ⟨hm, h2⟩)
        · exact ⟨hm, hdm⟩
        · exact ⟨hm, dvd_trans (dvd_mul_left d 2) h2⟩
    · rw [disjoint_filter]; intro m _ ⟨h1, _⟩ h2
      have := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right 2 d) h2); omega
  rw [card_dvd_range d hd1, card_dvd_range (2 * d) (by omega)] at hsplit
  have b1 := ceil_bounds t d hd1
  have b2 := ceil_bounds t (2 * d) (by omega)
  have hcast : (((range t).filter (fun m => m % 2 = 1 ∧ d ∣ m)).card : ℝ) =
      (((t + d - 1) / d : ℕ) : ℝ) - (((t + 2 * d - 1) / (2 * d) : ℕ) : ℝ) := by
    rw [hsplit]; push_cast; ring
  rw [hcast]
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
  have e : (t : ℝ) / d = t / (2 * d) + t / (2 * d) := by field_simp; ring
  push_cast at b2
  rw [abs_le]; constructor <;> linarith

/-- **The sieve inequality** (D8 §4, proof of `thm:wg14-poly`, paragraph "from `Λ̃_W` to `M`",
first display): for `P` odd, weights `λ^±` supported on the divisors of `P` with
`(λ⁻*1)(k) ≤ 1_{k=1} ≤ (λ⁺*1)(k)` for `k ∣ P`, every `t` and every `|f| ≤ 1`,
`|Σ_{m<t odd} (1_{(m,P)=1} - Σ_{d∣(m,P)} λ⁺_d) f(m)| ≤ (t/2)|Σ_{d∣P} (λ⁺_d-λ⁻_d)/d| + Σ_{d∣P} |λ⁺_d-λ⁻_d|`. -/
theorem sieve_error_le {P : ℕ} (hP : Odd P) (lp lm : ℕ → ℝ)
    (hconv : ∀ k, k ∣ P → D8TheoremRpoly.convOne lm k ≤ (if k = 1 then 1 else 0) ∧
      (if k = 1 then 1 else 0) ≤ D8TheoremRpoly.convOne lp k)
    (t : ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        (((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m‖ ≤
      t / 2 * |∑ d ∈ P.divisors, (lp d - lm d) / d| + ∑ d ∈ P.divisors, |lp d - lm d| := by
  have hP0 : P ≠ 0 := by rintro rfl; exact absurd hP (by decide)
  set g : ℕ → ℝ := fun d => lp d - lm d with hg
  -- the divisors of `gcd(m, P)` are the divisors of `P` dividing `m`
  have hdiv : ∀ m, (Nat.gcd m P).divisors = P.divisors.filter (fun d => d ∣ m) := by
    intro m; ext d
    have hg0 : Nat.gcd m P ≠ 0 := by
      intro h; exact hP0 (Nat.eq_zero_of_gcd_eq_zero_right h)
    simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]; tauto
  have hconvg : ∀ m, D8TheoremRpoly.convOne g (Nat.gcd m P) =
      ∑ d ∈ P.divisors, if d ∣ m then g d else 0 := by
    intro m; unfold D8TheoremRpoly.convOne; rw [hdiv, sum_filter]
  -- pointwise bound
  have hpt : ∀ m, ‖((((if Nat.Coprime m P then 1 else 0 : ℝ) -
      D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m)‖ ≤
        D8TheoremRpoly.convOne g (Nat.gcd m P) := by
    intro m
    have hk : Nat.gcd m P ∣ P := Nat.gcd_dvd_right m P
    obtain ⟨h1, h2⟩ := hconv _ hk
    have hcop : (if Nat.Coprime m P then (1 : ℝ) else 0) = if Nat.gcd m P = 1 then 1 else 0 := by
      rfl
    have hsub : D8TheoremRpoly.convOne g (Nat.gcd m P) =
        D8TheoremRpoly.convOne lp (Nat.gcd m P) - D8TheoremRpoly.convOne lm (Nat.gcd m P) := by
      unfold D8TheoremRpoly.convOne; rw [← sum_sub_distrib]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcop, hsub]
    have hab : |(if Nat.gcd m P = 1 then (1 : ℝ) else 0) - D8TheoremRpoly.convOne lp (Nat.gcd m P)|
        ≤ D8TheoremRpoly.convOne lp (Nat.gcd m P) - D8TheoremRpoly.convOne lm (Nat.gcd m P) := by
      rw [abs_le]; constructor <;> linarith
    calc |(if Nat.gcd m P = 1 then (1 : ℝ) else 0) - D8TheoremRpoly.convOne lp (Nat.gcd m P)| *
          ‖f m‖ ≤ |(if Nat.gcd m P = 1 then (1 : ℝ) else 0) -
            D8TheoremRpoly.convOne lp (Nat.gcd m P)| * 1 :=
          mul_le_mul_of_nonneg_left (hf m) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hab
  set S := (range t).filter (fun m => m % 2 = 1) with hS
  have hswap : ∑ m ∈ S, D8TheoremRpoly.convOne g (Nat.gcd m P) =
      ∑ d ∈ P.divisors, g d * (((range t).filter (fun m => m % 2 = 1 ∧ d ∣ m)).card : ℝ) := by
    simp_rw [hconvg]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, hS, filter_filter]
  have hcount : ∀ d ∈ P.divisors, g d * (((range t).filter (fun m => m % 2 = 1 ∧ d ∣ m)).card : ℝ)
      ≤ t / 2 * (g d / d) + |g d| := by
    intro d hd
    have hdo : Odd d := Odd.of_dvd_nat hP (Nat.dvd_of_mem_divisors hd)
    have hd1 : (0 : ℝ) < d := by exact_mod_cast hdo.pos
    have hc := card_odd_dvd t d hdo
    set c := (((range t).filter (fun m => m % 2 = 1 ∧ d ∣ m)).card : ℝ)
    have e : t / 2 * (g d / d) = g d * (t / (2 * d)) := by field_simp
    rw [e]
    have : g d * (c - t / (2 * d)) ≤ |g d| := by
      calc g d * (c - t / (2 * d)) ≤ |g d * (c - t / (2 * d))| := le_abs_self _
        _ = |g d| * |c - t / (2 * d)| := abs_mul _ _
        _ ≤ |g d| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        _ = |g d| := mul_one _
    linarith
  calc _ ≤ ∑ m ∈ S, ‖((((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * f m)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ S, D8TheoremRpoly.convOne g (Nat.gcd m P) := sum_le_sum fun m _ => hpt m
    _ = _ := hswap
    _ ≤ ∑ d ∈ P.divisors, (t / 2 * (g d / d) + |g d|) := sum_le_sum hcount
    _ = t / 2 * ∑ d ∈ P.divisors, g d / d + ∑ d ∈ P.divisors, |g d| := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by
        gcongr
        exact le_abs_self _

/-- `Σ_{b<d} e(bm/d) = d · 1_{d ∣ m}` (from `UstarTypeIIa.sum_ee_orth`). -/
theorem sum_ee_bm {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ b ∈ range d, ee ((b : ℝ) * m / d) = if d ∣ m then (d : ℂ) else 0 := by
  have h := DigitSums.UstarTypeIIa.sum_ee_orth hd (-(m : ℤ))
  have e : ∀ b ∈ range d, ee (((-(m : ℤ) : ℤ) : ℝ) * (-(b : ℝ) * (d : ℝ)⁻¹)) =
      ee ((b : ℝ) * m / d) := by
    intro b _; congr 1; push_cast; ring
  rw [sum_congr rfl e] at h
  rw [h]
  congr 1
  apply propext
  rw [Int.dvd_neg]; exact_mod_cast Iff.rfl

lemma gcd_divisors {P : ℕ} (hP0 : P ≠ 0) (m : ℕ) :
    (Nat.gcd m P).divisors = P.divisors.filter (fun d => d ∣ m) := by
  ext d
  have hg0 : Nat.gcd m P ≠ 0 := fun h => hP0 (Nat.eq_zero_of_gcd_eq_zero_right h)
  simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]; tauto

/-- **The main term of `I₁`** (D8 §4, proof of `thm:wg14-poly`, "For `I₁`, expand
`1_{d∣m} = (1/d) Σ_{b mod d} e(bm/d)`; the term `b = 0` gives `(1/d) Σ_{m odd} E(m)`, and the
others are bounded by Lemma `lem:wg14-dec`"): with the sieve weights of `sieve_error_le`, for
`|E| ≤ 1` and a bound `Δ` on every twisted sum `Σ_{m<t odd} e(bm/d) E(m)` (`d ∣ P`, `0 < b < d`),
`|Σ_{m<t odd} 1_{(m,P)=1} E(m) - (Σ_{d∣P} λ⁺_d/d) Σ_{m<t odd} E(m)|
  ≤ (t/2)|Σ_{d∣P} (λ⁺_d-λ⁻_d)/d| + Σ_{d∣P} |λ⁺_d-λ⁻_d| + Σ_{d∣P} |λ⁺_d| Δ`. -/
theorem I1_main {P : ℕ} (hP : Odd P) (lp lm : ℕ → ℝ)
    (hconv : ∀ k, k ∣ P → D8TheoremRpoly.convOne lm k ≤ (if k = 1 then 1 else 0) ∧
      (if k = 1 then 1 else 0) ≤ D8TheoremRpoly.convOne lp k)
    (t : ℕ) (E : ℕ → ℂ) (hE : ∀ m, ‖E m‖ ≤ 1) (Δ : ℝ)
    (hdec : ∀ d ∈ P.divisors, ∀ b, 1 ≤ b → b < d →
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1), ee ((b : ℝ) * m / d) * E m‖ ≤ Δ)
    (hΔ : 0 ≤ Δ) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1), (if Nat.Coprime m P then (1 : ℂ) else 0) * E m -
        ((∑ d ∈ P.divisors, lp d / d : ℝ) : ℂ) *
          ∑ m ∈ (range t).filter (fun m => m % 2 = 1), E m‖ ≤
      t / 2 * |∑ d ∈ P.divisors, (lp d - lm d) / d| + ∑ d ∈ P.divisors, |lp d - lm d| +
        ∑ d ∈ P.divisors, |lp d| * Δ := by
  have hP0 : P ≠ 0 := by rintro rfl; exact absurd hP (by decide)
  set S := (range t).filter (fun m => m % 2 = 1) with hS
  have hsv := sieve_error_le hP lp lm hconv t E hE
  -- the convolution part
  set T : ℕ → ℕ → ℂ := fun d b => ∑ m ∈ S, ee ((b : ℝ) * m / d) * E m with hT
  have hconvsum : ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m =
      ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then E m else 0) := by
    have : ∀ m, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m =
        ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * (if d ∣ m then E m else 0) := by
      intro m
      unfold D8TheoremRpoly.convOne
      rw [gcd_divisors hP0, sum_filter, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    simp_rw [this]; rw [sum_comm]; simp_rw [mul_sum]
  have hdm : ∀ d ∈ P.divisors, ∑ m ∈ S, (if d ∣ m then E m else 0) =
      (1 / (d : ℂ)) * (∑ m ∈ S, E m + ∑ b ∈ Ico 1 d, T d b) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hsplit : ∑ b ∈ range d, T d b = T d 0 + ∑ b ∈ Ico 1 d, T d b := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have hT0 : T d 0 = ∑ m ∈ S, E m := by
      simp only [hT, Nat.cast_zero, zero_mul, zero_div, ee_zero, one_mul]
    have horth : ∑ b ∈ range d, T d b = (d : ℂ) * ∑ m ∈ S, (if d ∣ m then E m else 0) := by
      simp only [hT]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_mul, sum_ee_bm hd1]
      split_ifs <;> simp
    rw [← hT0, ← hsplit, horth]; field_simp
  have hmain : ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m =
      ((∑ d ∈ P.divisors, lp d / d : ℝ) : ℂ) * ∑ m ∈ S, E m +
        ∑ d ∈ P.divisors, ((lp d / d : ℝ) : ℂ) * ∑ b ∈ Ico 1 d, T d b := by
    rw [hconvsum, sum_congr rfl (fun d hd => by rw [hdm d hd]), Complex.ofReal_sum, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    push_cast; ring
  have hdec' : ‖∑ d ∈ P.divisors, ((lp d / d : ℝ) : ℂ) * ∑ b ∈ Ico 1 d, T d b‖ ≤
      ∑ d ∈ P.divisors, |lp d| * Δ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hdr]
    have hb : ‖∑ b ∈ Ico 1 d, T d b‖ ≤ (d - 1 : ℕ) * Δ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b ∈ Ico 1 d, ‖T d b‖ ≤ ∑ _b ∈ Ico 1 d, Δ :=
            sum_le_sum fun b hb => hdec d hd b (mem_Ico.1 hb).1 (mem_Ico.1 hb).2
        _ = (d - 1 : ℕ) * Δ := by simp
    have hlp := abs_nonneg (lp d)
    calc |lp d| / d * ‖∑ b ∈ Ico 1 d, T d b‖ ≤ |lp d| / d * ((d - 1 : ℕ) * Δ) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ |lp d| * Δ := by
          have : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          rw [div_mul_eq_mul_div, div_le_iff₀ hdr]
          have : |lp d| * (((d - 1 : ℕ) : ℝ) * Δ) ≤ |lp d| * (d * Δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hΔ) hlp
          linarith
  have hsplit : ∑ m ∈ S, (if Nat.Coprime m P then (1 : ℂ) else 0) * E m =
      ∑ m ∈ S, (((((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m)) +
        ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, hmain]
  calc _ = ‖∑ m ∈ S, (((((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m)) +
        ∑ d ∈ P.divisors, ((lp d / d : ℝ) : ℂ) * ∑ b ∈ Ico 1 d, T d b‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsv hdec')

/-- A sum over the divisors `d ≤ D₁` of a function bounded by `c ≥ 0` is at most `c D₁`. -/
lemma sum_supp_le {P : ℕ} (D₁ : ℝ) (hD₁ : 0 ≤ D₁) (g : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ d, g d ≠ 0 → (d : ℝ) ≤ D₁) (hg : ∀ d, |g d| ≤ c) :
    ∑ d ∈ P.divisors, |g d| ≤ c * D₁ := by
  rw [← sum_filter_ne_zero]
  have hsub : (P.divisors.filter (fun d => |g d| ≠ 0)) ⊆ Icc 1 ⌊D₁⌋₊ := by
    intro d hd
    rw [mem_filter] at hd
    have hd1 := Nat.pos_of_mem_divisors hd.1
    have hgd : g d ≠ 0 := fun h => hd.2 (by rw [h, abs_zero])
    rw [mem_Icc]; exact ⟨hd1, Nat.le_floor (hsupp d hgd)⟩
  calc ∑ d ∈ P.divisors.filter (fun d => |g d| ≠ 0), |g d|
      ≤ ∑ _d ∈ P.divisors.filter (fun d => |g d| ≠ 0), c := sum_le_sum fun d _ => hg d
    _ = (P.divisors.filter (fun d => |g d| ≠ 0)).card * c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (⌊D₁⌋₊ : ℝ) * c := by
        gcongr
        have := card_le_card hsub
        simp only [Nat.card_Icc, add_tsub_cancel_right] at this
        exact_mod_cast this
    _ ≤ c * D₁ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Nat.floor_le hD₁) hc

/-- `P = ∏_{3 ≤ p ≤ w} p` is odd. -/
theorem odd_Podd (w : ℝ) : Odd (D8TheoremRpoly.Podd w) := by
  unfold D8TheoremRpoly.Podd
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one (fun p hp => ?_)
  rw [mem_filter] at hp
  exact hp.2.1.odd_of_ne_two hp.2.2

/-- **`I₁` with FL** (D8 §4, proof of `thm:wg14-poly`): with the weights of FL for `P = Podd w`
(`s ≥ 10`, `D₁ = w^s`) and `V = Vodd w = ∏_{3≤p≤w}(1-1/p)`: there is `|θ| ≤ 1` with
`|Σ_{m<t odd} 1_{(m,P)=1} E(m) - (1 + θ C₇ e^{-s}) V Σ_{m<t odd} E(m)| ≤ t C₇ e^{-s} V + 2D₁ + D₁Δ`
for `|E| ≤ 1` and twisted sums bounded by `Δ ≥ 0`. (The paper's `|I₁ - M| ≤ 3C₇e^{-s}n + 4V'D₁ + 8V'D₁Δ*`
follows on multiplying by `2V' = 2/V` and comparing the main terms.) -/
theorem I1_FL {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) (t : ℕ) (E : ℕ → ℂ) (hE : ∀ m, ‖E m‖ ≤ 1) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hdec : ∀ d ∈ (D8TheoremRpoly.Podd w).divisors, ∀ b, 1 ≤ b → b < d →
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1), ee ((b : ℝ) * m / d) * E m‖ ≤ Δ) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
          (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) * E m -
        (((1 + θ * C₇ * Real.exp (-s)) * D8TheoremRpoly.Vodd w : ℝ) : ℂ) *
          ∑ m ∈ (range t).filter (fun m => m % 2 = 1), E m‖ ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s + w ^ s * Δ := by
  obtain ⟨lp, lm, hsp, hsm, hbp, hbm, hconv, ⟨θp, hθp, hp⟩, ⟨θm, hθm, hm⟩⟩ := hFL w hw s hs
  refine ⟨θp, hθp, ?_⟩
  have h := I1_main (odd_Podd w) lp lm hconv t E hE Δ hdec hΔ
  rw [hp] at h
  have hdiff : ∑ d ∈ (D8TheoremRpoly.Podd w).divisors, (lp d - lm d) / d =
      (θp - θm) * C₇ * Real.exp (-s) * D8TheoremRpoly.Vodd w := by
    rw [show (fun d : ℕ => (lp d - lm d) / d) = fun d => lp d / d - lm d / d by
      funext d; ring, sum_sub_distrib, hp, hm]; ring
  have hD : 0 ≤ w ^ s := Real.rpow_nonneg (by linarith) s
  have h1 : t / 2 * |∑ d ∈ (D8TheoremRpoly.Podd w).divisors, (lp d - lm d) / d| ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by
    rw [hdiff, abs_mul, abs_mul, abs_mul, abs_of_nonneg hC₇, abs_of_pos (Real.exp_pos _)]
    have : |θp - θm| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have ht : (0 : ℝ) ≤ t := by positivity
    have hX : 0 ≤ C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w| := by positivity
    calc (t : ℝ) / 2 * (|θp - θm| * C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|)
        = t / 2 * |θp - θm| * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by ring
      _ ≤ t / 2 * 2 * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by gcongr
      _ = _ := by ring
  have h2 : ∑ d ∈ (D8TheoremRpoly.Podd w).divisors, |lp d - lm d| ≤ 2 * w ^ s := by
    refine sum_supp_le (w ^ s) hD (fun d => lp d - lm d) (by norm_num) (fun d hd => ?_) (fun d => ?_)
    · by_cases h : lp d = 0
      · have : lm d ≠ 0 := by intro h'; apply hd; simp [h, h']
        exact (hsm d this).2
      · exact (hsp d h).2
    · exact (abs_sub _ _).trans (by linarith [hbp d, hbm d])
  have h3 : ∑ d ∈ (D8TheoremRpoly.Podd w).divisors, |lp d| * Δ ≤ w ^ s * Δ := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by
      simpa using sum_supp_le (P := D8TheoremRpoly.Podd w) (w ^ s) hD lp (c := 1) (by norm_num)
        (fun d hd => (hsp d hd).2) hbp) hΔ
  linarith

/-! ## Part 3 (for item (d)): every character of conductor `1`, `4` or `8` is real -/

/-- Modulo `q ∈ {1, 4, 8}`, every residue is a zero divisor or squares to `1`. -/
lemma sq_or_zdiv (q : ℕ) (hq : q = 1 ∨ q = 4 ∨ q = 8) :
    ∀ a : ZMod q, a * a = 1 ∨ ∃ b : ZMod q, a * b = 0 ∧ b ≠ 0 := by
  rcases hq with rfl | rfl | rfl <;> decide

/-- **Every Dirichlet character modulo `1`, `4` or `8` is real-valued.** So the realness
hypothesis of `D8TheoremRpoly3.NoRealZeroSmallConductor` holds automatically, and no Landau–Page
(realness of the Siegel character) is needed to apply it to `χ̃` when `q ∈ {1, 4, 8}`. -/
theorem char_real_small (q : ℕ) (hq : q = 1 ∨ q = 4 ∨ q = 8) (χ : DirichletCharacter ℂ q)
    (a : ZMod q) : (χ a).im = 0 := by
  rcases sq_or_zdiv q hq a with h | ⟨b, hb, hb0⟩
  · have h2 : χ a * χ a = 1 := by rw [← map_mul, h, map_one]
    rcases mul_self_eq_one_iff.1 h2 with h' | h' <;> rw [h'] <;> simp
  · have hnu : ¬ IsUnit a := by
      intro hu
      apply hb0
      obtain ⟨u, rfl⟩ := hu
      have := congrArg (fun x => (↑u⁻¹ : ZMod q) * x) hb
      simpa [← mul_assoc] using this
    rw [MulChar.map_nonunit χ hnu]; simp

end DigitSums.D8TheoremRpoly5

#print axioms DigitSums.D8TheoremRpoly5.Sn_sub_SwC_le
#print axioms DigitSums.D8TheoremRpoly5.lam_to_tildeC_U2
#print axioms DigitSums.D8TheoremRpoly5.lam_to_tildeW_siegel
#print axioms DigitSums.D8TheoremRpoly5.lam_to_tildeW_none
#print axioms DigitSums.D8TheoremRpoly5.card_odd_dvd
#print axioms DigitSums.D8TheoremRpoly5.sieve_error_le
#print axioms DigitSums.D8TheoremRpoly5.I1_main
#print axioms DigitSums.D8TheoremRpoly5.I1_FL
#print axioms DigitSums.D8TheoremRpoly5.char_real_small
