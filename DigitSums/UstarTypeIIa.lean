import DigitSums.UstarLemma9
import DigitSums.UstarPrimes
import DigitSums.Vaaler

/-!
# Theorem U* (MU26), package U7 = W29–W33: the type II estimate, part P4a

Source: `notes/goldbach-inventions-2026-11-24/paper3-uniform/note/sections/P4a.tex`
(Proposition `P4a:propA`, Steps 1–9, Lemma `P4a:R0`, Remark `P4a:rem-choice`), i.e. the uniform
form of [MR15, (46)–(70)]. Only `q = 2`.

Main results (all with no hypothesis beyond the set-up; no `Prop` inputs):
* Part 0: `l4Explicit_holds`, `vaalerCore_holds` — the two inputs `L4Explicit`, `VaalerCore` of
  `UstarLemma9` (Lemma 9*) are theorems (from `UstarPrimes.L4_explicit`, `Vaaler.vaalerStrong`).
* Part 1: `vdc_dyad` — (vdC) on `(X/2, X]` with the factor `(X/2 + kR)/R` (hazard H6).
* W29: `SII` (the sum of `UstarPrimes.HypHII`), `R0` (Lemma `P4a:R0`), `rem_choice`,
  `rem_choice_gamma` (Remark `P4a:rem-choice`); (cons) is checked inline in `propA`.
* W30: `step1` (`P4a:s1`), `step2_trunc`, `step2` ((52*)).
* W31: `step3_one`, `step3` ((54*)), `step4` ((55*)), `Frs_eq` (passage to `f_{μ₁,μ₂}`).
* W32: `gg`, `gg_rdig_shift`, `chi_detect`, `S3`, `Gt_rdig_eq`, `step5` ((63*), four-set union).
* W33: `VPair`, `exists_VPair`, `S4`, `E4`, `E4'`, `step6` ((64*)), `step7` ((68*)), `step8`
  ((69*)), `step70` ((70*), `K₇₀ = 19`), `propA` (Proposition `P4a:propA`, with `KA`, `KB`),
  `propA_num` (`K_A ≤ 1060`, `K_B = 12160`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarTypeIIa

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate

/-! ## Part 0. The two hypotheses of Lemma 9* are theorems -/

/-- `Σ_{n ∈ [n₀, n₀+m)} F n = Σ_{i < m} F (n₀ + i)` on `ℤ`. -/
theorem sum_Ico_int_eq_range {β : Type*} [AddCommMonoid β] (F : ℤ → β) (n₀ : ℤ) (m : ℕ) :
    ∑ n ∈ Ico n₀ (n₀ + m), F n = ∑ i ∈ range m, F (n₀ + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← sum_Ico_consec_int _ (show n₀ ≤ n₀ + m by omega)
      (show n₀ + m ≤ n₀ + ((m + 1 : ℕ) : ℤ) by push_cast; omega), ih, sum_range_succ,
      show n₀ + ((m + 1 : ℕ) : ℤ) = (n₀ + m) + 1 by push_cast; ring, Ico_int_single,
      sum_singleton]

/-- `UstarLemma9.L4Explicit` holds: it is `UstarPrimes.L4_explicit` after the shift
`n = n₀ + i`. -/
theorem l4Explicit_holds : UstarLemma9.L4Explicit := by
  intro a m hm b U _ n₀
  rw [sum_Ico_int_eq_range (fun n => minSin U ((a * n + b) / m)) n₀ m]
  have h := (UstarPrimes.L4_explicit a hm (b + a * n₀) U)
  refine le_trans (le_of_eq ?_) (h.1.trans h.2)
  refine sum_congr rfl (fun i _ => ?_)
  congr 2; push_cast; ring

/-- `UstarLemma9.VaalerCore` holds: it is `Vaaler.vaalerStrong` (Vaaler's theorem, proved in
`DigitSums.Vaaler`), restricted to `α < 1`, with `χ_α(x) = 1_{{x} < α}` (`chi_eq`). -/
theorem vaalerCore_holds : UstarLemma9.VaalerCore := by
  intro α h0 h1 H hH
  obtain ⟨a, b, ha0, hb0, ha, hb, -, hsupp, hx⟩ := Vaaler.vaalerStrong α h0 h1.le H hH
  refine ⟨a, b, ha0, ?_, ha, hb, hsupp, fun x => (hx x).1, fun x => (hx x).2.1, fun x => ?_⟩
  · rw [hb0]; push_cast; rfl
  · obtain ⟨hAim, -, hv⟩ := hx x
    rw [chi_eq h0 h1]
    set A := ∑ h ∈ Icc (-(H : ℤ)) H, a h * ee (h * x)
    have hA : A = ((A.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hAim]
    have e : ((if Int.fract x < α then 1 else 0 : ℝ) : ℂ) - A =
        (((if Int.fract x < α then 1 else 0 : ℝ) - A.re : ℝ) : ℂ) := by
      conv_lhs => rw [hA]
      push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hv
    exact hv

/-! ## Part 1. Dyadic ranges as integer intervals; van der Corput on `(X/2, X]` -/

/-- The left end `⌊X/2⌋ + 1` of the integers of `(X/2, X]`. -/
noncomputable def lo (X : ℝ) : ℤ := (⌊X / 2⌋₊ : ℤ) + 1

/-- The integers of `(X/2, X]`, as the integer interval `[lo X, lo X + card)`. -/
noncomputable def DZ (X : ℝ) : Finset ℤ := Ico (lo X) (lo X + (dyad X).card)

theorem card_dyad_eq {X : ℝ} (_hX : 0 ≤ X) : (dyad X).card = ⌊X⌋₊ - ⌊X / 2⌋₊ := by
  unfold dyad; rw [Nat.card_Ioc]

theorem floor_half_le {X : ℝ} (hX : 0 ≤ X) : ⌊X / 2⌋₊ ≤ ⌊X⌋₊ :=
  Nat.floor_le_floor (by linarith)

theorem natCast_mem_DZ {X : ℝ} (hX : 0 ≤ X) (t : ℕ) : (t : ℤ) ∈ DZ X ↔ t ∈ dyad X := by
  have h1 := card_dyad_eq hX
  have h2 := floor_half_le hX
  unfold DZ lo
  rw [h1]
  unfold dyad
  rw [mem_Ico, mem_Ioc]
  constructor
  · rintro ⟨a, b⟩; constructor <;> omega
  · rintro ⟨a, b⟩; constructor <;> omega

theorem mem_DZ_nonneg {X : ℝ} {n : ℤ} (h : n ∈ DZ X) : 0 ≤ n := by
  unfold DZ lo at h; rw [mem_Ico] at h; omega

/-- Sums over `dyad X` (in `ℕ`) are sums over `DZ X` (in `ℤ`). -/
theorem sum_dyad_eq_DZ {β : Type*} [AddCommMonoid β] {X : ℝ} (hX : 0 ≤ X) (F : ℕ → β) :
    ∑ n ∈ dyad X, F n = ∑ n ∈ DZ X, F n.toNat := by
  have h1 := card_dyad_eq hX
  have h2 := floor_half_le hX
  have e1 : dyad X = Ico (⌊X / 2⌋₊ + 1) (⌊X / 2⌋₊ + 1 + (dyad X).card) := by
    rw [h1]; unfold dyad; ext x; simp only [mem_Ioc, mem_Ico]; omega
  conv_lhs => rw [e1]
  rw [sum_Ico_eq_sum_range, show ⌊X / 2⌋₊ + 1 + (dyad X).card - (⌊X / 2⌋₊ + 1) = (dyad X).card
    by omega]
  unfold DZ
  rw [sum_Ico_int_eq_range]
  refine sum_congr rfl (fun i _ => congrArg F ?_)
  unfold lo
  omega

/-- **Van der Corput on a dyadic range** (Lemma `P1:L3` in the form (vdC) of Part P4a, real
support `(X/2, X]` of length `L = X/2`): for real `X ≥ 1`, integers `k, R ≥ 1` and any
`F ≥ (X/2 + kR)/R`,
`|Σ_{X/2<n≤X} z_n|² ≤ F (Σ |z_n|² + 2 Σ_{1≤r<R} (1 - r/R) Re Σ_{n, n+kr ∈ (X/2,X]} z_{n+kr} conj z_n)`.
This keeps `L = X/2` (hazard H6 of the blueprint). Derived from `UstarTools.vdc_note`. -/
theorem vdc_dyad {X : ℝ} (hX : 1 ≤ X) (z : ℕ → ℂ) (k R : ℕ) (hk : 1 ≤ k) (hR : 1 ≤ R) {F : ℝ}
    (hF : (X / 2 + k * R) / R ≤ F) :
    ‖∑ n ∈ dyad X, z n‖ ^ 2 ≤ F * (∑ n ∈ dyad X, ‖z n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R,
      (1 - (r : ℝ) / R) * (∑ n ∈ (dyad X).filter (fun n => n + k * r ∈ dyad X),
        z (n + k * r) * conj (z n)).re) := by
  have hX0 : (0 : ℝ) ≤ X := by linarith
  set z' : ℤ → ℂ := fun n => if n ∈ DZ X then z n.toNat else 0 with hz'def
  have hz' : ∀ n, n ∉ Ico (lo X) (lo X + (dyad X).card) → z' n = 0 := by
    intro n hn; simp only [hz'def]; rw [if_neg]; exact hn
  have hmain := vdc_note z' (lo X) (dyad X).card k R hR hz'
  have hbr := vdc_bracket_nonneg z' (lo X) (dyad X).card k R hR hz'
  change ‖∑ n ∈ DZ X, z' n‖ ^ 2 ≤ _ at hmain
  change 0 ≤ ∑ n ∈ DZ X, ‖z' n‖ ^ 2 + _ at hbr
  change _ ≤ _ * (∑ n ∈ DZ X, ‖z' n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
    (∑ n ∈ DZ X, z' (n + k * r) * conj (z' n)).re) at hmain
  change 0 ≤ _ + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
    (∑ n ∈ DZ X, z' (n + k * r) * conj (z' n)).re at hbr
  have e1 : ∑ n ∈ DZ X, z' n = ∑ n ∈ dyad X, z n := by
    rw [sum_dyad_eq_DZ hX0]; refine sum_congr rfl (fun n hn => ?_); simp only [hz'def, if_pos hn]
  have e2 : ∑ n ∈ DZ X, ‖z' n‖ ^ 2 = ∑ n ∈ dyad X, ‖z n‖ ^ 2 := by
    rw [sum_dyad_eq_DZ hX0 (fun n => ‖z n‖ ^ 2)]
    refine sum_congr rfl (fun n hn => ?_); simp only [hz'def, if_pos hn]
  have e3 : ∀ r : ℕ, ∑ n ∈ DZ X, z' (n + k * r) * conj (z' n) =
      ∑ n ∈ (dyad X).filter (fun n => n + k * r ∈ dyad X), z (n + k * r) * conj (z n) := by
    intro r
    rw [sum_filter, sum_dyad_eq_DZ hX0 (fun n => if n + k * r ∈ dyad X then
      z (n + k * r) * conj (z n) else 0)]
    refine sum_congr rfl (fun n hn => ?_)
    have hn0 := mem_DZ_nonneg hn
    have hcast : n + (k : ℤ) * r = ((n.toNat + k * r : ℕ) : ℤ) := by push_cast; omega
    simp only [hz'def, if_pos hn, hcast, natCast_mem_DZ hX0, Int.toNat_natCast]
    split_ifs <;> simp
  rw [e1, e2] at hmain
  rw [e2] at hbr
  simp only [e3] at hmain hbr
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ hbr)
  obtain ⟨hc, -, -⟩ := Cnt1_card_dyad hX
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_trans ?_ hF
  apply div_le_div_of_nonneg_right _ hRR.le
  linarith

/-! ## Part 2 (W29–W30). The set-up; Steps 1–2 -/

/-- `S_{II}(ϑ) = Σ_{M/2<m≤M} Σ_{N/2<n≤N} a_m b_n f(mn) e(ϑmn)`, exactly the sum of `HypHII`. -/
noncomputable def SII (f : ℕ → ℂ) (M N : ℝ) (a b : ℕ → ℂ) (ϑ : ℝ) : ℂ :=
  ∑ m ∈ dyad M, ∑ n ∈ dyad N, a m * b n * f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))

/-- The weight of `S₁(r)`: `1_{n+r ∈ (N/2,N]} b_{n+r} conj b_n e(ϑmr)`. -/
noncomputable def om1 (N : ℝ) (b : ℕ → ℂ) (ϑ : ℝ) (r : ℕ) (p : ℕ × ℕ) : ℂ :=
  if p.2 + r ∈ dyad N then b (p.2 + r) * conj (b p.2) * ee (ϑ * ((p.1 * r : ℕ) : ℝ)) else 0

theorem norm_om1_le {N : ℝ} {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) (r : ℕ) (p : ℕ × ℕ) :
    ‖om1 N b ϑ r p‖ ≤ 1 := by
  unfold om1; split_ifs
  · rw [norm_mul, norm_mul, norm_ee, RCLike.norm_conj, mul_one]
    calc ‖b (p.2 + r)‖ * ‖b p.2‖ ≤ 1 * 1 :=
          mul_le_mul (hb _) (hb _) (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  · simp

/-- `S₁(r) = Σ_{M/2<m≤M} Σ_{n ∈ I₁(N,r)} b_{n+r} conj b_n f(mn+mr) conj f(mn) e(ϑmr)`
(Step 1), with `I₁(N,r) = (N/2, N-r]` carried by the weight `om1`. -/
noncomputable def S1 (f : ℕ → ℂ) (M N : ℝ) (b : ℕ → ℂ) (ϑ : ℝ) (r : ℕ) : ℂ :=
  ∑ p ∈ dyad M ×ˢ dyad N, om1 N b ϑ r p * (f (p.1 * p.2 + p.1 * r) * conj (f (p.1 * p.2)))

/-- `S₁'(r)`: `S₁(r)` with `f` replaced by `f_{μ₂}` (Step 2). -/
noncomputable def S1' (f : ℕ → ℂ) (μ₂ : ℕ) (M N : ℝ) (b : ℕ → ℂ) (ϑ : ℝ) (r : ℕ) : ℂ :=
  ∑ p ∈ dyad M ×ˢ dyad N, om1 N b ϑ r p *
    (fper f μ₂ ((p.1 * p.2 + p.1 * r : ℕ) : ℤ) * conj (fper f μ₂ ((p.1 * p.2 : ℕ) : ℤ)))

theorem ee_mul_conj_ee (x y : ℝ) : ee x * conj (ee y) = ee (x - y) := by
  rw [conj_ee, ← ee_add]; ring_nf

theorem card_dyad_le {X : ℝ} (hX : 1 ≤ X) : ((dyad X).card : ℝ) ≤ X := (Cnt1_card_dyad hX).2.1

/-- `(1 - r/R) Re z ≤ |z|` for `1 ≤ r < R`. -/
theorem weight_re_le {r R : ℕ} (hr : r < R) (z : ℂ) : (1 - (r : ℝ) / R) * z.re ≤ ‖z‖ := by
  have hR : (0 : ℝ) < R := by have : 0 < R := by omega
                              exact_mod_cast this
  have h0 : 0 ≤ 1 - (r : ℝ) / R := by
    rw [sub_nonneg, div_le_one hR]; exact_mod_cast hr.le
  have h1 : 1 - (r : ℝ) / R ≤ 1 := by
    have : 0 ≤ (r : ℝ) / R := by positivity
    linarith
  calc (1 - (r : ℝ) / R) * z.re ≤ (1 - (r : ℝ) / R) * ‖z‖ :=
        mul_le_mul_of_nonneg_left (Complex.re_le_norm z) h0
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖z‖ := one_mul _

/-- **Step 1** (first Cauchy–Schwarz step and van der Corput in `n`, with `k = 1` and the
factor `(N/2 + R)/R ≤ N/R`):
`|S_{II}|² ≤ M²N²/R + (2MN/R) Σ_{1≤r<R} |S₁(r)|`.
Paper: MU26 Part P4a, Step 1, display (`P4a:s1`). Fully covered (`R ≤ N/2` is a hypothesis;
it holds by (cons)). -/
theorem step1 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {R : ℕ} (hR : 1 ≤ R)
    (hRN : (R : ℝ) ≤ N / 2) :
    ‖SII f M N a b ϑ‖ ^ 2 ≤ M ^ 2 * N ^ 2 / R + 2 * M * N / R * ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ := by
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  set z : ℕ → ℕ → ℂ := fun m n => b n * f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ)) with hzdef
  set T : ℕ → ℂ := fun m => ∑ n ∈ dyad N, z m n with hTdef
  have hz1 : ∀ m n, ‖z m n‖ ≤ 1 := by
    intro m n; simp only [hzdef, norm_mul, hf, norm_ee, mul_one]; exact hb n
  have hSII : SII f M N a b ϑ = ∑ m ∈ dyad M, a m * T m := by
    unfold SII; refine sum_congr rfl (fun m _ => ?_)
    simp only [hTdef, hzdef, mul_sum]; refine sum_congr rfl (fun n _ => ?_); ring
  -- Cauchy–Schwarz in `m`
  have hCS : ‖SII f M N a b ϑ‖ ^ 2 ≤ M * ∑ m ∈ dyad M, ‖T m‖ ^ 2 := by
    rw [hSII]
    have h1 : ‖∑ m ∈ dyad M, a m * T m‖ ≤ ∑ m ∈ dyad M, ‖T m‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
      rw [norm_mul]
      calc ‖a m‖ * ‖T m‖ ≤ 1 * ‖T m‖ := mul_le_mul_of_nonneg_right (ha m) (norm_nonneg _)
        _ = ‖T m‖ := one_mul _
    have h2 : (∑ m ∈ dyad M, ‖T m‖) ^ 2 ≤ (dyad M).card * ∑ m ∈ dyad M, ‖T m‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : (0 : ℝ) ≤ ∑ m ∈ dyad M, ‖T m‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
    calc ‖∑ m ∈ dyad M, a m * T m‖ ^ 2 ≤ (∑ m ∈ dyad M, ‖T m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ M * ∑ m ∈ dyad M, ‖T m‖ ^ 2 := mul_le_mul_of_nonneg_right (card_dyad_le hM) h3
  -- the correlation sums
  have hcorr : ∀ m r : ℕ, ∑ n ∈ (dyad N).filter (fun n => n + 1 * r ∈ dyad N),
      z m (n + 1 * r) * conj (z m n) = ∑ n ∈ dyad N, om1 N b ϑ r (m, n) *
        (f (m * n + m * r) * conj (f (m * n))) := by
    intro m r
    rw [sum_filter]; refine sum_congr rfl (fun n _ => ?_)
    simp only [one_mul, om1]
    split_ifs with h
    · simp only [hzdef, map_mul]
      have e : ee (ϑ * ((m * (n + r) : ℕ) : ℝ)) * conj (ee (ϑ * ((m * n : ℕ) : ℝ))) =
          ee (ϑ * ((m * r : ℕ) : ℝ)) := by
        rw [ee_mul_conj_ee]; congr 1; push_cast; ring
      rw [show m * (n + r) = m * n + m * r by ring] at e
      rw [show m * (n + r) = m * n + m * r by ring, ← e]; ring
    · simp
  -- van der Corput for each `m`
  have hvdc : ∀ m, ‖T m‖ ^ 2 ≤ N / R * (∑ n ∈ dyad N, ‖z m n‖ ^ 2 + 2 * ∑ r ∈ Ico 1 R,
      (1 - (r : ℝ) / R) * (∑ n ∈ dyad N, om1 N b ϑ r (m, n) *
        (f (m * n + m * r) * conj (f (m * n)))).re) := by
    intro m
    have h := vdc_dyad hN (z m) 1 R le_rfl hR (F := N / R) (by
      apply div_le_div_of_nonneg_right _ hRR.le; push_cast; linarith)
    simp only [hcorr] at h
    exact h
  have hsumT : ∑ m ∈ dyad M, ‖T m‖ ^ 2 ≤ N / R * (M * N + 2 * ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖) := by
    refine (sum_le_sum (fun m _ => hvdc m)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hA : ∑ m ∈ dyad M, ∑ n ∈ dyad N, ‖z m n‖ ^ 2 ≤ M * N := by
      calc ∑ m ∈ dyad M, ∑ n ∈ dyad N, ‖z m n‖ ^ 2 ≤ ∑ m ∈ dyad M, ∑ n ∈ dyad N, (1 : ℝ) := by
            refine sum_le_sum (fun m _ => sum_le_sum (fun n _ => ?_))
            have := hz1 m n
            have := norm_nonneg (z m n)
            nlinarith
        _ = (dyad M).card * (dyad N).card := by simp
        _ ≤ M * N := mul_le_mul (card_dyad_le hM) (card_dyad_le hN) (by positivity)
              (by linarith)
    have hB : ∑ m ∈ dyad M, ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * (∑ n ∈ dyad N, om1 N b ϑ r (m, n) *
        (f (m * n + m * r) * conj (f (m * n)))).re ≤ ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ := by
      rw [sum_comm]
      refine sum_le_sum (fun r hr => ?_)
      rw [← mul_sum, ← Complex.re_sum]
      have e : ∑ m ∈ dyad M, ∑ n ∈ dyad N, om1 N b ϑ r (m, n) *
          (f (m * n + m * r) * conj (f (m * n))) = S1 f M N b ϑ r := by
        unfold S1; rw [sum_product]
      rw [e]
      exact weight_re_le (mem_Ico.1 hr).2 _
    linarith
  have hS0 : 0 ≤ ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  calc ‖SII f M N a b ϑ‖ ^ 2 ≤ M * ∑ m ∈ dyad M, ‖T m‖ ^ 2 := hCS
    _ ≤ M * (N / R * (M * N + 2 * ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖)) :=
        mul_le_mul_of_nonneg_left hsumT (by linarith)
    _ = _ := by field_simp

/-- `K₈ = 2 + log 2` (Lemma 8*). -/
noncomputable def K8 : ℝ := 2 + Real.log 2

theorem dyad_sub_range {X : ℝ} (hX : 1 ≤ X) : dyad X ⊆ range (2 ^ Mexp X) := by
  intro n hn
  rw [mem_dyad (by linarith)] at hn
  have h2 := (Mexp_spec hX).2
  rw [mem_range]
  have : (n : ℝ) < ((2 ^ Mexp X : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem lt_two_pow_of_mem_dyad {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (hn : n ∈ dyad X) :
    n < 2 ^ Mexp X := mem_range.1 (dyad_sub_range hX hn)

/-- **Step 2, the truncation**: `|S₁(r) - S₁'(r)| ≤ 2K₈C2^{μ+ν-ρ}` for `1 ≤ r < 2^ρ`, from
Lemma 8* through `UstarLemma9.use_U1`. -/
theorem step2_trunc {C : ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f)
    (hC1 : 1 ≤ C) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {ρ : ℕ} (hρν : 2 * ρ < Mexp N)
    {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {r : ℕ} (hr : r < 2 ^ ρ) :
    ‖S1 f M N b ϑ r - S1' f (Mexp M + 2 * ρ) M N b ϑ r‖ ≤
      2 * K8 * C * 2 ^ (Mexp M + Mexp N - ρ) := by
  set μ := Mexp M
  have hM2 : M < 2 ^ μ := (Mexp_spec hM).2
  set k : ℕ × ℕ → ℕ := fun p => if p.1 < 2 ^ μ then p.1 * r else 0 with hkdef
  have hk : ∀ p, k p < 2 ^ (μ + ρ) := by
    intro p; simp only [hkdef]; split_ifs with h
    · rw [pow_add]
      calc p.1 * r ≤ p.1 * (2 ^ ρ - 1) := Nat.mul_le_mul_left _ (by omega)
        _ < 2 ^ μ * 2 ^ ρ := by
          have : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
          calc p.1 * (2 ^ ρ - 1) ≤ p.1 * 2 ^ ρ := Nat.mul_le_mul_left _ (by omega)
            _ < 2 ^ μ * 2 ^ ρ := Nat.mul_lt_mul_of_pos_right h (by positivity)
    · positivity
  have h := UstarLemma9.use_U1 hf hC hC1 hρν hM hM2 (dyad M) (dyad N) (subset_refl _)
    (dyad_sub_range hN) k hk (om1 N b ϑ r) (norm_om1_le hb ϑ r)
  have hkm : ∀ p ∈ dyad M ×ˢ dyad N, k p = p.1 * r := by
    intro p hp
    have := lt_two_pow_of_mem_dyad hM (mem_product.1 hp).1
    simp only [hkdef]; rw [if_pos this]
  have e1 : S1 f M N b ϑ r = ∑ p ∈ dyad M ×ˢ dyad N,
      om1 N b ϑ r p * (f (p.1 * p.2 + k p) * conj (f (p.1 * p.2))) := by
    unfold S1; refine sum_congr rfl (fun p hp => ?_); rw [hkm p hp]
  have e2 : S1' f (μ + 2 * ρ) M N b ϑ r = ∑ p ∈ dyad M ×ˢ dyad N, om1 N b ϑ r p *
      (fper f (μ + 2 * ρ) ((p.1 * p.2 + k p : ℕ) : ℤ) *
        conj (fper f (μ + 2 * ρ) ((p.1 * p.2 : ℕ) : ℤ))) := by
    unfold S1'; refine sum_congr rfl (fun p hp => ?_); rw [hkm p hp]
  rw [e1, e2]
  unfold K8
  exact h

/-- **Step 2** ((52*), change C3): with `μ = Mexp M`, `ν = Mexp N`, `R = 2^ρ ≤ N/2`, `2ρ < ν`,
`μ₂ = μ + 2ρ`,
`|S_{II}|⁴ ≤ 2(1 + 4K₈C)² 2^{4μ+4ν-2ρ} + (8M²N²/R) Σ_{1≤r<R} |S₁'(r)|²`
(here `2^{4μ+4ν-2ρ}` is written `2^{4μ+4ν}/2^{2ρ}`).
Paper: MU26 Part P4a, Step 2, (`P4a:52`). Fully covered. -/
theorem step2 {C : ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hC1 : 1 ≤ C)
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {ρ : ℕ} (hρν : 2 * ρ < Mexp N)
    (hRN : ((2 ^ ρ : ℕ) : ℝ) ≤ N / 2) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤ 2 * (1 + 4 * K8 * C) ^ 2 * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) /
        2 ^ (2 * ρ)) + 8 * M ^ 2 * N ^ 2 / (2 ^ ρ : ℕ) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ‖S1' f (Mexp M + 2 * ρ) M N b ϑ r‖ ^ 2 := by
  set μ := Mexp M
  set ν := Mexp N
  set R : ℕ := 2 ^ ρ with hRdef
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR1
  have hRpow : (R : ℝ) = 2 ^ ρ := by simp [hRdef]
  have hMl : M < 2 ^ μ := (Mexp_spec hM).2
  have hNl : N < 2 ^ ν := (Mexp_spec hN).2
  set Q : ℝ := 2 ^ (μ + ν) with hQdef
  have hMN : M * N ≤ Q := by
    rw [hQdef, pow_add]; exact mul_le_mul hMl.le hNl.le (by linarith) (by positivity)
  have hK8 : 0 ≤ K8 := by unfold K8; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have h1 := step1 hf hM hN ha hb ϑ hR1 hRN
  set Y := ∑ r ∈ Ico 1 R, ‖S1' f (μ + 2 * ρ) M N b ϑ r‖ with hYdef
  have hpowsub : (2 : ℝ) ^ (μ + ν - ρ) = Q / R := by
    rw [hRpow, hQdef]; rw [pow_sub₀ _ (by norm_num) (by omega), div_eq_mul_inv]
  have hX : ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ ≤ Y + R * (2 * K8 * C * (Q / R)) := by
    have : ∀ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ ≤ ‖S1' f (μ + 2 * ρ) M N b ϑ r‖ +
        2 * K8 * C * (Q / R) := by
      intro r hr
      have := step2_trunc hf hC hC1 hM hN hρν hb ϑ (r := r) (by have := (mem_Ico.1 hr).2; omega)
      rw [hpowsub] at this
      have := norm_sub_norm_le (S1 f M N b ϑ r) (S1' f (μ + 2 * ρ) M N b ϑ r)
      linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    have : 0 ≤ 2 * K8 * C * (Q / R) := by
      have : 0 ≤ Q := by positivity
      have : 0 < C := by linarith
      positivity
    nlinarith
  have hY0 : 0 ≤ Y := sum_nonneg (fun _ _ => norm_nonneg _)
  -- `|S_II|² ≤ x + y`
  set x := (1 + 4 * K8 * C) * (Q ^ 2 / R) with hxdef
  set y := 2 * M * N / R * Y with hydef
  have hsq : ‖SII f M N a b ϑ‖ ^ 2 ≤ x + y := by
    refine h1.trans ?_
    have hMN0 : 0 ≤ M * N := by positivity
    have e : 2 * M * N / R * (Y + R * (2 * K8 * C * (Q / R))) =
        y + 4 * K8 * C * (M * N) * (Q / R) := by
      rw [hydef]; field_simp; ring
    have hstep : 2 * M * N / R * ∑ r ∈ Ico 1 R, ‖S1 f M N b ϑ r‖ ≤
        y + 4 * K8 * C * (M * N) * (Q / R) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hX (by positivity)
    have hsq2 : M ^ 2 * N ^ 2 / R ≤ Q ^ 2 / R := by
      apply div_le_div_of_nonneg_right _ hRR.le
      have : (M * N) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hMN0 hMN 2
      nlinarith
    have h3 : 4 * K8 * C * (M * N) * (Q / R) ≤ 4 * K8 * C * (Q ^ 2 / R) := by
      have hC0 : 0 ≤ 4 * K8 * C := by have : 0 < C := by linarith
                                      positivity
      have : (M * N) * (Q / R) ≤ Q * (Q / R) :=
        mul_le_mul_of_nonneg_right hMN (by positivity)
      calc 4 * K8 * C * (M * N) * (Q / R) = 4 * K8 * C * ((M * N) * (Q / R)) := by ring
        _ ≤ 4 * K8 * C * (Q * (Q / R)) := mul_le_mul_of_nonneg_left this hC0
        _ = 4 * K8 * C * (Q ^ 2 / R) := by ring
    rw [hxdef]; nlinarith
  have hx0 : 0 ≤ x := by
    have : 0 < C := by linarith
    positivity
  have hy0 : 0 ≤ y := by positivity
  have hYsq : Y ^ 2 ≤ R * ∑ r ∈ Ico 1 R, ‖S1' f (μ + 2 * ρ) M N b ϑ r‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Ico 1 R)
      (f := fun r => ‖S1' f (μ + 2 * ρ) M N b ϑ r‖)
    rw [Nat.card_Ico] at h
    have : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
    have : 0 ≤ ∑ r ∈ Ico 1 R, ‖S1' f (μ + 2 * ρ) M N b ϑ r‖ ^ 2 :=
      sum_nonneg (fun _ _ => by positivity)
    calc Y ^ 2 ≤ ((R - 1 : ℕ) : ℝ) * _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by assumption) this
  have h4 : ‖SII f M N a b ϑ‖ ^ 4 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    have : ‖SII f M N a b ϑ‖ ^ 4 = (‖SII f M N a b ϑ‖ ^ 2) ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ ‖SII f M N a b ϑ‖ ^ 2 := by positivity
    have := pow_le_pow_left₀ h0 hsq 2
    nlinarith [sq_nonneg (x - y)]
  have hx2 : 2 * x ^ 2 = 2 * (1 + 4 * K8 * C) ^ 2 * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) := by
    rw [hxdef, hQdef, hRpow]
    rw [show 4 * μ + 4 * ν = (μ + ν) * 4 by ring, show 2 * ρ = ρ * 2 by ring, pow_mul, pow_mul]
    field_simp
  have hy2 : 2 * y ^ 2 ≤ 8 * M ^ 2 * N ^ 2 / R *
      ∑ r ∈ Ico 1 R, ‖S1' f (μ + 2 * ρ) M N b ϑ r‖ ^ 2 := by
    have e : 2 * y ^ 2 = 8 * M ^ 2 * N ^ 2 / R ^ 2 * Y ^ 2 := by rw [hydef]; field_simp; ring
    rw [e]
    calc 8 * M ^ 2 * N ^ 2 / R ^ 2 * Y ^ 2 ≤ 8 * M ^ 2 * N ^ 2 / R ^ 2 *
          (R * ∑ r ∈ Ico 1 R, ‖S1' f (μ + 2 * ρ) M N b ϑ r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hYsq (by positivity)
      _ = _ := by field_simp
  linarith

/-! ## Part 3 (W31). Steps 3–4 -/

/-- `I₂(M,s) = (M/2, M - 2^{μ₁}s]`, written as the `m ∈ (M/2, M]` with `m + 2^{μ₁}s ∈ (M/2, M]`. -/
noncomputable def IM (M : ℝ) (μ₁ s : ℕ) : Finset ℕ :=
  (dyad M).filter (fun m => m + 2 ^ μ₁ * s ∈ dyad M)

/-- `F_{r,s}(m,n) = f_{μ₂}((m+2^{μ₁}s)(n+r)) conj f_{μ₂}((m+2^{μ₁}s)n) conj f_{μ₂}(m(n+r)) f_{μ₂}(mn)`
(Step 3). -/
noncomputable def Frs (f : ℕ → ℂ) (μ₁ μ₂ r s m n : ℕ) : ℂ :=
  fper f μ₂ (((m + 2 ^ μ₁ * s) * (n + r) : ℕ) : ℤ) *
    conj (fper f μ₂ (((m + 2 ^ μ₁ * s) * n : ℕ) : ℤ)) *
    conj (fper f μ₂ ((m * (n + r) : ℕ) : ℤ)) * fper f μ₂ ((m * n : ℕ) : ℤ)

/-- `S₂'(r,s) = Σ_{m ∈ I₂(M,s)} Σ_{N/2<n≤N} F_{r,s}(m,n)` (Step 3). -/
noncomputable def S2' (f : ℕ → ℂ) (μ₁ μ₂ : ℕ) (M N : ℝ) (r s : ℕ) : ℂ :=
  ∑ m ∈ IM M μ₁ s, ∑ n ∈ dyad N, Frs f μ₁ μ₂ r s m n

theorem two_pow_Mexp_le {X : ℝ} (hX : 1 ≤ X) : (2 : ℝ) ^ Mexp X ≤ 2 * X := by
  have h := (Mexp_spec hX).1
  have h1 := one_le_Mexp X
  calc (2 : ℝ) ^ Mexp X = 2 * 2 ^ (Mexp X - 1) := by rw [← pow_succ']; congr 1
    _ ≤ 2 * X := by linarith

/-- **Step 3** for one `r` (second van der Corput step, in `m`, with `k = 2^{μ₁}`, `S` in place of
`R`, and the factor `(M/2 + 2^μ)/S ≤ 5M/(2S)`): if `μ₁ + σ = μ = Mexp M`,
`|S₁'(r)|² ≤ (5M/(2S)) N (MN + 2 Σ_{1≤s<S} |S₂'(r,s)|)` with `S = 2^σ`.
Paper: MU26 Part P4a, Step 3. Fully covered. -/
theorem step3_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) (μ₁ μ₂ σ : ℕ) (hμ : μ₁ + σ = Mexp M) (r : ℕ) :
    ‖S1' f μ₂ M N b ϑ r‖ ^ 2 ≤ 5 * M / (2 * (2 ^ σ : ℕ)) * N *
      (M * N + 2 * ∑ s ∈ Ico 1 (2 ^ σ), ‖S2' f μ₁ μ₂ M N r s‖) := by
  set S : ℕ := 2 ^ σ with hSdef
  have hS1 : 1 ≤ S := Nat.one_le_two_pow
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS1
  set β : ℕ → ℂ := fun n => if n + r ∈ dyad N then b (n + r) * conj (b n) else 0 with hβdef
  have hβ : ∀ n, ‖β n‖ ≤ 1 := by
    intro n; simp only [hβdef]; split_ifs
    · rw [norm_mul, RCLike.norm_conj]
      calc ‖b (n + r)‖ * ‖b n‖ ≤ 1 * 1 := mul_le_mul (hb _) (hb _) (norm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    · simp
  set w : ℕ → ℕ → ℂ := fun n m => fper f μ₂ ((m * (n + r) : ℕ) : ℤ) *
    conj (fper f μ₂ ((m * n : ℕ) : ℤ)) * ee (ϑ * ((m * r : ℕ) : ℝ)) with hwdef
  have hw1 : ∀ n m, ‖w n m‖ = 1 := by
    intro n m; simp only [hwdef, norm_mul, RCLike.norm_conj, norm_fper hf, norm_ee, mul_one]
  set W : ℕ → ℂ := fun n => ∑ m ∈ dyad M, w n m with hWdef
  have hS1' : S1' f μ₂ M N b ϑ r = ∑ n ∈ dyad N, β n * W n := by
    unfold S1'; rw [sum_product_right]; refine sum_congr rfl (fun n _ => ?_)
    simp only [hWdef, mul_sum]; refine sum_congr rfl (fun m _ => ?_)
    simp only [om1, hβdef, hwdef]
    rw [show m * n + m * r = m * (n + r) by ring]
    split_ifs <;> ring
  have hCS : ‖S1' f μ₂ M N b ϑ r‖ ^ 2 ≤ N * ∑ n ∈ dyad N, ‖W n‖ ^ 2 := by
    rw [hS1']
    have h1 : ‖∑ n ∈ dyad N, β n * W n‖ ≤ ∑ n ∈ dyad N, ‖W n‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
      rw [norm_mul]
      calc ‖β n‖ * ‖W n‖ ≤ 1 * ‖W n‖ := mul_le_mul_of_nonneg_right (hβ n) (norm_nonneg _)
        _ = ‖W n‖ := one_mul _
    have h2 : (∑ n ∈ dyad N, ‖W n‖) ^ 2 ≤ (dyad N).card * ∑ n ∈ dyad N, ‖W n‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h3 : (0 : ℝ) ≤ ∑ n ∈ dyad N, ‖W n‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
    calc _ ≤ (∑ n ∈ dyad N, ‖W n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_dyad_le hN) h3
  -- the correlation
  have hcorr : ∀ n s : ℕ, ∑ m ∈ (dyad M).filter (fun m => m + 2 ^ μ₁ * s ∈ dyad M),
      w n (m + 2 ^ μ₁ * s) * conj (w n m) =
        ee (ϑ * ((2 ^ μ₁ * s * r : ℕ) : ℝ)) * ∑ m ∈ IM M μ₁ s, Frs f μ₁ μ₂ r s m n := by
    intro n s
    rw [mul_sum]; unfold IM; refine sum_congr rfl (fun m _ => ?_)
    simp only [hwdef, Frs, map_mul, Complex.conj_conj]
    have e : ee (ϑ * (((m + 2 ^ μ₁ * s) * r : ℕ) : ℝ)) * conj (ee (ϑ * ((m * r : ℕ) : ℝ))) =
        ee (ϑ * ((2 ^ μ₁ * s * r : ℕ) : ℝ)) := by
      rw [ee_mul_conj_ee]; congr 1; push_cast; ring
    rw [← e]; ring
  have hfac : (M / 2 + ((2 ^ μ₁ : ℕ) : ℝ) * S) / S ≤ 5 * M / (2 * S) := by
    have h2 : ((2 ^ μ₁ : ℕ) : ℝ) * S = 2 ^ Mexp M := by
      rw [hSdef, ← hμ]; push_cast; rw [pow_add]
    rw [h2, div_le_div_iff₀ hSR (by positivity)]
    have := two_pow_Mexp_le hM
    nlinarith
  have hvdc : ∀ n, ‖W n‖ ^ 2 ≤ 5 * M / (2 * S) * (∑ m ∈ dyad M, ‖w n m‖ ^ 2 + 2 *
      ∑ s ∈ Ico 1 S, (1 - (s : ℝ) / S) * (ee (ϑ * ((2 ^ μ₁ * s * r : ℕ) : ℝ)) *
        ∑ m ∈ IM M μ₁ s, Frs f μ₁ μ₂ r s m n).re) := by
    intro n
    have h := vdc_dyad hM (w n) (2 ^ μ₁) S Nat.one_le_two_pow hS1 hfac
    simp only [hcorr] at h
    exact h
  have hsumW : ∑ n ∈ dyad N, ‖W n‖ ^ 2 ≤ 5 * M / (2 * S) *
      (M * N + 2 * ∑ s ∈ Ico 1 S, ‖S2' f μ₁ μ₂ M N r s‖) := by
    refine (sum_le_sum (fun n _ => hvdc n)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hA : ∑ n ∈ dyad N, ∑ m ∈ dyad M, ‖w n m‖ ^ 2 ≤ M * N := by
      simp only [hw1, one_pow, sum_const, nsmul_eq_mul, mul_one]
      rw [mul_comm]
      exact mul_le_mul (card_dyad_le hM) (card_dyad_le hN) (by positivity) (by linarith)
    have hB : ∑ n ∈ dyad N, ∑ s ∈ Ico 1 S, (1 - (s : ℝ) / S) *
        (ee (ϑ * ((2 ^ μ₁ * s * r : ℕ) : ℝ)) * ∑ m ∈ IM M μ₁ s, Frs f μ₁ μ₂ r s m n).re ≤
        ∑ s ∈ Ico 1 S, ‖S2' f μ₁ μ₂ M N r s‖ := by
      rw [sum_comm]
      refine sum_le_sum (fun s hs => ?_)
      rw [← mul_sum, ← Complex.re_sum, ← mul_sum]
      have e : ∑ n ∈ dyad N, ∑ m ∈ IM M μ₁ s, Frs f μ₁ μ₂ r s m n = S2' f μ₁ μ₂ M N r s := by
        unfold S2'; rw [sum_comm]
      rw [e]
      refine (weight_re_le (mem_Ico.1 hs).2 _).trans (le_of_eq ?_)
      rw [norm_mul, norm_ee, one_mul]
    linarith
  calc ‖S1' f μ₂ M N b ϑ r‖ ^ 2 ≤ N * ∑ n ∈ dyad N, ‖W n‖ ^ 2 := hCS
    _ ≤ N * (5 * M / (2 * S) * (M * N + 2 * ∑ s ∈ Ico 1 S, ‖S2' f μ₁ μ₂ M N r s‖)) :=
        mul_le_mul_of_nonneg_left hsumW (by linarith)
    _ = _ := by ring

/-- **Step 3** ((54*)): `Σ_{1≤r<R} |S₁'(r)|² ≤ (5/2) M²N²R/S + (5MN/S) Σ_r Σ_s |S₂'(r,s)|`.
Paper: MU26 Part P4a, Step 3, (`P4a:54`). Fully covered. -/
theorem step3 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) (μ₁ μ₂ σ : ℕ) (hμ : μ₁ + σ = Mexp M) (R : ℕ) :
    ∑ r ∈ Ico 1 R, ‖S1' f μ₂ M N b ϑ r‖ ^ 2 ≤ 5 / 2 * M ^ 2 * N ^ 2 * R / (2 ^ σ : ℕ) +
      5 * M * N / (2 ^ σ : ℕ) * ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 (2 ^ σ), ‖S2' f μ₁ μ₂ M N r s‖ := by
  have hSR : (0 : ℝ) < ((2 ^ σ : ℕ) : ℝ) := by positivity
  refine (sum_le_sum (fun r _ => step3_one hf hM hN hb ϑ μ₁ μ₂ σ hμ r)).trans ?_
  have e : ∀ r, 5 * M / (2 * (2 ^ σ : ℕ)) * N * (M * N + 2 * ∑ s ∈ Ico 1 (2 ^ σ),
      ‖S2' f μ₁ μ₂ M N r s‖) = 5 / 2 * M ^ 2 * N ^ 2 / (2 ^ σ : ℕ) + 5 * M * N / (2 ^ σ : ℕ) *
      ∑ s ∈ Ico 1 (2 ^ σ), ‖S2' f μ₁ μ₂ M N r s‖ := by
    intro r; field_simp
  simp only [e]
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]
  have : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
  have h0 : 0 ≤ 5 / 2 * M ^ 2 * N ^ 2 / ((2 ^ σ : ℕ) : ℝ) := by positivity
  have : ((R - 1 : ℕ) : ℝ) * (5 / 2 * M ^ 2 * N ^ 2 / ((2 ^ σ : ℕ) : ℝ)) ≤
      5 / 2 * M ^ 2 * N ^ 2 * R / ((2 ^ σ : ℕ) : ℝ) := by
    calc ((R - 1 : ℕ) : ℝ) * (5 / 2 * M ^ 2 * N ^ 2 / ((2 ^ σ : ℕ) : ℝ)) ≤
        R * (5 / 2 * M ^ 2 * N ^ 2 / ((2 ^ σ : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right this h0
      _ = 5 / 2 * M ^ 2 * N ^ 2 * R / ((2 ^ σ : ℕ) : ℝ) := by ring
  linarith

/-- **Step 4** ((55*)): with `μ = Mexp M`, `ν = Mexp N`, `R = 2^ρ ≤ N/2`, `2ρ < ν`,
`μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ` (`2ρ ≤ μ`), `S = 2^{2ρ}`:
`|S_{II}|⁴ ≤ (2(1+4K₈C)² + 20) 2^{4μ+4ν-2ρ} + (40M³N³/(RS)) Σ_{1≤r<R} Σ_{1≤s<S} |S₂'(r,s)|`.
Paper: MU26 Part P4a, Step 4, (`P4a:55`). Fully covered. -/
theorem step4 {C : ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hC1 : 1 ≤ C)
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {ρ : ℕ} (hρν : 2 * ρ < Mexp N) (hρμ : 2 * ρ ≤ Mexp M)
    (hRN : ((2 ^ ρ : ℕ) : ℝ) ≤ N / 2) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤ (2 * (1 + 4 * K8 * C) ^ 2 + 20) *
        ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
      40 * M ^ 3 * N ^ 3 / ((2 ^ ρ : ℕ) * (2 ^ (2 * ρ) : ℕ)) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S2' f (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N r s‖ := by
  have h2 := step2 hf hC hC1 hM hN ha hb ϑ hρν hRN
  have h3 := step3 hf hM hN hb ϑ (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) (2 * ρ) (by omega) (2 ^ ρ)
  set Z := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
    ‖S2' f (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N r s‖
  set R : ℝ := ((2 ^ ρ : ℕ) : ℝ) with hR
  set S : ℝ := ((2 ^ (2 * ρ) : ℕ) : ℝ) with hS
  have hRpos : 0 < R := by positivity
  have hSpos : 0 < S := by positivity
  have hSR : S = R ^ 2 := by rw [hS, hR]; push_cast; ring
  have hMl : M < 2 ^ Mexp M := (Mexp_spec hM).2
  have hNl : N < 2 ^ Mexp N := (Mexp_spec hN).2
  have hMN4 : M ^ 4 * N ^ 4 ≤ (2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) := by
    rw [pow_add, mul_comm 4 (Mexp M), mul_comm 4 (Mexp N), pow_mul, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hMl.le 4)
      (pow_le_pow_left₀ (by linarith) hNl.le 4) (by positivity) (by positivity)
  have hpowS : (2 : ℝ) ^ (2 * ρ) = S := by rw [hS]; push_cast; ring
  have hmul : 8 * M ^ 2 * N ^ 2 / R * (5 / 2 * M ^ 2 * N ^ 2 * R / S + 5 * M * N / S * Z) =
      20 * (M ^ 4 * N ^ 4 / S) + 40 * M ^ 3 * N ^ 3 / (R * S) * Z := by
    field_simp; ring
  have h4 : 8 * M ^ 2 * N ^ 2 / R * ∑ r ∈ Ico 1 (2 ^ ρ),
      ‖S1' f (Mexp M + 2 * ρ) M N b ϑ r‖ ^ 2 ≤
      20 * (M ^ 4 * N ^ 4 / S) + 40 * M ^ 3 * N ^ 3 / (R * S) * Z := by
    rw [← hmul]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : M ^ 4 * N ^ 4 / S ≤ (2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ) := by
    rw [hpowS]; exact div_le_div_of_nonneg_right hMN4 hSpos.le
  have : (2 * (1 + 4 * K8 * C) ^ 2 + 20) * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) =
      2 * (1 + 4 * K8 * C) ^ 2 * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
        20 * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) := by ring
  linarith

/-! ## Part 4 (W32). Step 5: the four-set truncation by Lemma 9*, and `g` -/

/-- `g(k) = f_{μ₁,μ₂}(2^{μ₀} k)` ([MR15, (62)]), on `ℤ`; it is `2^{μ₂-μ₀}`-periodic. -/
noncomputable def gg (f : ℕ → ℂ) (μ₀ μ₁ μ₂ : ℕ) (k : ℤ) : ℂ := fmu12 f μ₁ μ₂ (2 ^ μ₀ * k)

theorem norm_gg {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (μ₀ μ₁ μ₂ : ℕ) (k : ℤ) :
    ‖gg f μ₀ μ₁ μ₂ k‖ = 1 := norm_fmu12 hf _ _ _

theorem gg_add_mul (f : ℕ → ℂ) {μ₀ μ₁ μ₂ : ℕ} (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (k j : ℤ) :
    gg f μ₀ μ₁ μ₂ (k + j * 2 ^ (μ₂ - μ₀)) = gg f μ₀ μ₁ μ₂ k := by
  unfold gg
  rw [show (2 : ℤ) ^ μ₀ * (k + j * 2 ^ (μ₂ - μ₀)) = 2 ^ μ₀ * k + j * 2 ^ μ₂ by
    rw [show μ₂ = μ₀ + (μ₂ - μ₀) by omega, pow_add]; simp only [Nat.add_sub_cancel_left]; ring]
  exact fmu12_periodic f h12 _ _

/-- The digit shift used in Step 5: `g(r_{μ₀,μ₂}(x + 2^{μ₀}t)) = g(r_{μ₀,μ₂}(x) + t)`, since
`r_{μ₀,μ₂}(x + 2^{μ₀}t) ≡ r_{μ₀,μ₂}(x) + t (mod 2^{μ₂-μ₀})` and `g` is periodic. -/
theorem gg_rdig_shift (f : ℕ → ℂ) {μ₀ μ₁ μ₂ : ℕ} (h02 : μ₀ ≤ μ₂) (h12 : μ₁ ≤ μ₂) (x t : ℤ) :
    gg f μ₀ μ₁ μ₂ (rdig μ₀ μ₂ (x + 2 ^ μ₀ * t)) = gg f μ₀ μ₁ μ₂ ((rdig μ₀ μ₂ x : ℤ) + t) := by
  obtain ⟨hlt, hdec⟩ := rdig_spec h02 x
  set v := rdig μ₀ μ₂ x
  set P : ℤ := 2 ^ (μ₂ - μ₀) with hP
  have hP0 : 0 < P := by positivity
  set v' := ((v : ℤ) + t) % P
  set j := ((v : ℤ) + t) / P
  have hv'0 : 0 ≤ v' := Int.emod_nonneg _ hP0.ne'
  have hv'1 : v' < P := Int.emod_lt_of_pos _ hP0
  have hvt : (v : ℤ) + t = v' + j * P := by
    have := Int.emod_add_mul_ediv ((v : ℤ) + t) P; linarith [mul_comm P j]
  have h0 : (0 : ℤ) < 2 ^ μ₀ := by positivity
  have hw0 : 0 ≤ x % 2 ^ μ₀ := Int.emod_nonneg _ h0.ne'
  have hw1 : x % 2 ^ μ₀ < 2 ^ μ₀ := Int.emod_lt_of_pos _ h0
  have hpow : (2 : ℤ) ^ μ₂ = 2 ^ μ₀ * P := by rw [hP, ← pow_add]; congr 1; omega
  have hr : rdig μ₀ μ₂ (x + 2 ^ μ₀ * t) = v'.toNat := by
    apply rdig_eq_of_decomp h02 (k := x / 2 ^ μ₂ + j) (v := x % 2 ^ μ₀)
    · have : (v'.toNat : ℤ) < ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hv'0]; push_cast; exact hv'1
      exact_mod_cast this
    · exact hw0
    · exact hw1
    · rw [Int.toNat_of_nonneg hv'0]
      have e1 : (v' : ℤ) = v + t - j * P := by linarith
      rw [e1]
      conv_lhs => rw [hdec]
      rw [hpow]; ring
  rw [hr, Int.toNat_of_nonneg hv'0, hvt]
  exact (gg_add_mul f h02 h12 v' j).symm

/-- Detection ([MR15, (11)]): for `0 ≤ u < 2^{μ₂-μ₀}` and `α = 2^{μ₀-μ₂}`,
`χ_α(k/2^{μ₂} - uα) = 1` if `u = r_{μ₀,μ₂}(k)` and `0` otherwise. -/
theorem chi_detect {μ₀ μ₂ : ℕ} (h : μ₀ ≤ μ₂) (k : ℤ) {u : ℕ} (hu : u < 2 ^ (μ₂ - μ₀)) :
    chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ ((k : ℝ) / 2 ^ μ₂ - (u : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) =
      if rdig μ₀ μ₂ k = u then 1 else 0 := by
  split_ifs with hku
  · rw [← hku]; exact UstarLemma9.chi_rdig h k
  · obtain ⟨hlt, -⟩ := rdig_spec h k
    set v := rdig μ₀ μ₂ k
    set P : ℝ := 2 ^ (μ₂ - μ₀) with hPdef
    have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
    have hP0 : (0 : ℝ) < P := by linarith
    -- `P ≥ 2`, since otherwise `u = v = 0`
    have hP2 : 2 ≤ 2 ^ (μ₂ - μ₀) := by
      rcases Nat.eq_zero_or_pos (μ₂ - μ₀) with h0 | h0
      · rw [h0] at hu hlt; simp at hu hlt; omega
      · calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (μ₂ - μ₀) := Nat.pow_le_pow_right (by norm_num) h0
    have hP2' : (2 : ℝ) ≤ P := by rw [hPdef]; exact_mod_cast hP2
    have hα0 : (0 : ℝ) ≤ P⁻¹ := by positivity
    have hα1 : P⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [chi_eq hα0 hα1, if_neg]
    have hfr := (rdig_eq_iff_fract h k v).1 rfl
    rw [← hPdef] at hfr
    set y := Int.fract ((k : ℝ) / 2 ^ μ₂)
    have hy0 : 0 ≤ y := Int.fract_nonneg _
    have hy1 : y < 1 := Int.fract_lt_one _
    have huR : (u : ℝ) + 1 ≤ P := by rw [hPdef]; exact_mod_cast hu
    have hvR : (v : ℝ) + 1 ≤ P := by rw [hPdef]; exact_mod_cast hlt
    have hx : (k : ℝ) / 2 ^ μ₂ - u * P⁻¹ = ⌊(k : ℝ) / 2 ^ μ₂⌋ + (y - u / P) := by
      have hy : y = (k : ℝ) / 2 ^ μ₂ - ⌊(k : ℝ) / 2 ^ μ₂⌋ := rfl
      rw [hy, div_eq_mul_inv (u : ℝ)]; ring
    rw [hx]
    rcases lt_or_gt_of_ne hku with hvu | hvu
    · -- `v < u`
      have hvu' : (v : ℝ) + 1 ≤ u := by exact_mod_cast hvu
      have e : Int.fract ((⌊(k : ℝ) / 2 ^ μ₂⌋ : ℝ) + (y - u / P)) = y - u / P + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨?_, ?_, ⌊(k : ℝ) / 2 ^ μ₂⌋ - 1, by push_cast; ring⟩
        · have : (u : ℝ) / P < 1 := by rw [div_lt_one hP0]; linarith
          linarith
        · have : y < ((v : ℝ) + 1) / P := hfr.2
          have : ((v : ℝ) + 1) / P ≤ u / P := div_le_div_of_nonneg_right hvu' hP0.le
          linarith
      rw [e, not_lt]
      have h1 : (v : ℝ) / P ≤ y := hfr.1
      have h2 : ((u : ℝ) - v + 1) / P ≤ 1 := by
        rw [div_le_one hP0]
        have : (0 : ℝ) ≤ v := Nat.cast_nonneg _
        linarith
      have : ((u : ℝ) - v + 1) / P = u / P - v / P + P⁻¹ := by field_simp
      linarith
    · -- `u < v`
      have huv : (u : ℝ) + 1 ≤ v := by exact_mod_cast hvu
      have e : Int.fract ((⌊(k : ℝ) / 2 ^ μ₂⌋ : ℝ) + (y - u / P)) = y - u / P := by
        rw [Int.fract_eq_iff]
        refine ⟨?_, ?_, ⌊(k : ℝ) / 2 ^ μ₂⌋, by ring⟩
        · have : (u : ℝ) / P ≤ v / P := div_le_div_of_nonneg_right (by linarith) hP0.le
          linarith [hfr.1]
        · have : (0 : ℝ) ≤ u / P := by positivity
          linarith
      rw [e, not_lt]
      have h1 : (v : ℝ) / P ≤ y := hfr.1
      have : ((u : ℝ) + 1) / P ≤ v / P := div_le_div_of_nonneg_right huv hP0.le
      have : ((u : ℝ) + 1) / P = u / P + P⁻¹ := by field_simp
      linarith

/-- `Σ_{0≤u<P} χ_α(k/2^{μ₂} - uα) G(u) = G(r_{μ₀,μ₂}(k))`. -/
theorem sum_chi_mul {β : Type*} [AddCommMonoid β] [Module ℝ β] {μ₀ μ₂ : ℕ} (h : μ₀ ≤ μ₂)
    (k : ℤ) (G : ℕ → β) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹
      ((k : ℝ) / 2 ^ μ₂ - (u : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) • G u = G (rdig μ₀ μ₂ k) := by
  rw [sum_congr rfl (fun u hu => by rw [chi_detect h k (mem_range.1 hu)])]
  simp only [ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq]
  rw [if_pos (mem_range.2 (rdig_spec h k).1)]

/-- The product of the four values of `g` in `S₃(r,s)` and `S₄(r,s)`:
`g(u₁ + 2^{μ₁-μ₀}sn + 2^{μ₁-μ₀}sr) conj g(u₁) conj g(u₀ + 2^{μ₁-μ₀}sn) g(u₀)`. -/
noncomputable def Gt (f : ℕ → ℂ) (μ₀ μ₁ μ₂ r s n u₀ u₁ : ℕ) : ℂ :=
  gg f μ₀ μ₁ μ₂ ((u₁ + 2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r : ℕ) : ℤ) *
    conj (gg f μ₀ μ₁ μ₂ (u₁ : ℤ)) *
    conj (gg f μ₀ μ₁ μ₂ ((u₀ + 2 ^ (μ₁ - μ₀) * s * n : ℕ) : ℤ)) * gg f μ₀ μ₁ μ₂ (u₀ : ℤ)

theorem norm_Gt {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (μ₀ μ₁ μ₂ r s n u₀ u₁ : ℕ) :
    ‖Gt f μ₀ μ₁ μ₂ r s n u₀ u₁‖ = 1 := by
  unfold Gt; simp only [norm_mul, RCLike.norm_conj, norm_gg hf, mul_one]

/-- `S₃(r,s)` of [MR15, (63)] (Step 5): `S₂'(r,s)` after the truncation, written with the
indicators `χ_α`, `α = 2^{μ₀-μ₂}`, `P = 2^{μ₂-μ₀}`. -/
noncomputable def S3 (f : ℕ → ℂ) (μ₀ μ₁ μ₂ : ℕ) (M N : ℝ) (r s : ℕ) : ℂ :=
  ∑ m ∈ IM M μ₁ s, ∑ n ∈ dyad N, ∑ u₀ ∈ range (2 ^ (μ₂ - μ₀)), ∑ u₁ ∈ range (2 ^ (μ₂ - μ₀)),
    (chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (((m * n : ℕ) : ℝ) / 2 ^ μ₂ -
        (u₀ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) : ℂ) *
      (chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ -
        (u₁ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) : ℂ) * Gt f μ₀ μ₁ μ₂ r s n u₀ u₁

/-- `S₃(r,s)` summand, after detection: `Gt(r_{μ₀,μ₂}(mn), r_{μ₀,μ₂}(mn+mr))`. -/
theorem S3_inner {f : ℕ → ℂ} {μ₀ μ₁ μ₂ : ℕ} (h02 : μ₀ ≤ μ₂) (r s m n : ℕ) :
    ∑ u₀ ∈ range (2 ^ (μ₂ - μ₀)), ∑ u₁ ∈ range (2 ^ (μ₂ - μ₀)),
      (chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (((m * n : ℕ) : ℝ) / 2 ^ μ₂ -
          (u₀ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) : ℂ) *
        (chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ -
          (u₁ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) : ℂ) * Gt f μ₀ μ₁ μ₂ r s n u₀ u₁ =
      Gt f μ₀ μ₁ μ₂ r s n (rdig μ₀ μ₂ ((m * n : ℕ) : ℤ)) (rdig μ₀ μ₂ ((m * n + m * r : ℕ) : ℤ)) := by
  have h1 : ∀ u₀ : ℕ, ∑ u₁ ∈ range (2 ^ (μ₂ - μ₀)),
      (chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (((m * n : ℕ) : ℝ) / 2 ^ μ₂ -
          (u₀ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) : ℂ) *
        (chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ -
          (u₁ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) : ℂ) * Gt f μ₀ μ₁ μ₂ r s n u₀ u₁ =
      (chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (((m * n : ℕ) : ℝ) / 2 ^ μ₂ -
          (u₀ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) : ℝ) •
        Gt f μ₀ μ₁ μ₂ r s n u₀ (rdig μ₀ μ₂ ((m * n + m * r : ℕ) : ℤ)) := by
    intro u₀
    have := sum_chi_mul h02 ((m * n + m * r : ℕ) : ℤ) (fun u₁ => Gt f μ₀ μ₁ μ₂ r s n u₀ u₁)
    simp only [Int.cast_natCast] at this
    rw [← this, smul_sum]
    refine sum_congr rfl (fun u₁ _ => ?_)
    simp only [Complex.real_smul]; push_cast; ring
  simp only [h1]
  have := sum_chi_mul h02 ((m * n : ℕ) : ℤ)
    (fun u₀ => Gt f μ₀ μ₁ μ₂ r s n u₀ (rdig μ₀ μ₂ ((m * n + m * r : ℕ) : ℤ)))
  simp only [Int.cast_natCast] at this
  exact this

/-- The four shifts `(a,b,c)` of change C5: `k₁ = mn + mr + 2^{μ₁}sn + 2^{μ₁}rs`, `k₂ = mn + mr`,
`k₃ = mn + 2^{μ₁}sn`, `k₄ = mn`. -/
def shifts (μ₁ r s : ℕ) : Fin 4 → ℤ × ℤ × ℤ :=
  ![((r : ℤ), 2 ^ μ₁ * (s : ℤ), 2 ^ μ₁ * (s : ℤ) * r), ((r : ℤ), 0, 0), (0, 2 ^ μ₁ * (s : ℤ), 0),
    (0, 0, 0)]

/-- The four factors are `id, conj, conj, id`. -/
noncomputable def phis : Fin 4 → ℂ → ℂ := ![id, conj, conj, id]

theorem phis_le (i : Fin 4) (x : ℂ) (hx : ‖x‖ = 1) : ‖phis i x‖ ≤ 1 := by
  fin_cases i <;> simp [phis, hx]

theorem prod_phis (F : Fin 4 → ℂ) :
    ∏ i : Fin 4, phis i (F i) = F 0 * conj (F 1) * conj (F 2) * F 3 := by
  rw [Fin.prod_univ_four]; simp [phis]

/-- `F_{r,s}(m,n) = f_{μ₁,μ₂}(k₁) conj f_{μ₁,μ₂}(k₂) conj f_{μ₁,μ₂}(k₃) f_{μ₁,μ₂}(k₄)` (Step 4). -/
theorem Frs_eq {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (μ₁ μ₂ r s m n : ℕ) :
    Frs f μ₁ μ₂ r s m n = ∏ i : Fin 4, phis i (fmu12 f μ₁ μ₂
      (UstarLemma9.kfun (shifts μ₁ r s i).1 (shifts μ₁ r s i).2.1 (shifts μ₁ r s i).2.2 m n)) := by
  have s0 : shifts μ₁ r s 0 = ((r : ℤ), 2 ^ μ₁ * (s : ℤ), 2 ^ μ₁ * (s : ℤ) * r) := rfl
  have s1 : shifts μ₁ r s 1 = ((r : ℤ), 0, 0) := rfl
  have s2 : shifts μ₁ r s 2 = (0, 2 ^ μ₁ * (s : ℤ), 0) := rfl
  have s3 : shifts μ₁ r s 3 = (0, 0, 0) := rfl
  rw [prod_phis, s0, s1, s2, s3]
  simp only [UstarLemma9.kfun]
  have hu : ∀ z : ℤ, fper f μ₁ z * conj (fper f μ₁ z) = 1 := by
    intro z
    rw [Complex.mul_conj', norm_fper hf]; norm_num
  have p1 : fper f μ₁ (((m + 2 ^ μ₁ * s) * (n + r) : ℕ) : ℤ) = fper f μ₁ ((m * (n + r) : ℕ) : ℤ) := by
    rw [show (((m + 2 ^ μ₁ * s) * (n + r) : ℕ) : ℤ) = ((m * (n + r) : ℕ) : ℤ) +
      ((s * (n + r) : ℕ) : ℤ) * 2 ^ μ₁ by push_cast; ring, fper_add_mul]
  have p2 : fper f μ₁ (((m + 2 ^ μ₁ * s) * n : ℕ) : ℤ) = fper f μ₁ ((m * n : ℕ) : ℤ) := by
    rw [show (((m + 2 ^ μ₁ * s) * n : ℕ) : ℤ) = ((m * n : ℕ) : ℤ) +
      ((s * n : ℕ) : ℤ) * 2 ^ μ₁ by push_cast; ring, fper_add_mul]
  have e1 : (m : ℤ) * n + r * m + 2 ^ μ₁ * s * n + 2 ^ μ₁ * s * r =
      (((m + 2 ^ μ₁ * s) * (n + r) : ℕ) : ℤ) := by push_cast; ring
  have e2 : (m : ℤ) * n + r * m + 0 * n + 0 = ((m * (n + r) : ℕ) : ℤ) := by push_cast; ring
  have e3 : (m : ℤ) * n + 0 * m + 2 ^ μ₁ * s * n + 0 = (((m + 2 ^ μ₁ * s) * n : ℕ) : ℤ) := by
    push_cast; ring
  have e4 : (m : ℤ) * n + 0 * m + 0 * n + 0 = ((m * n : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3, e4]
  unfold Frs fmu12
  simp only [map_mul, Complex.conj_conj]
  rw [p1, p2]
  have hA := hu ((m * (n + r) : ℕ) : ℤ)
  have hB := hu ((m * n : ℕ) : ℤ)
  linear_combination (-(fper f μ₂ (((m + 2 ^ μ₁ * s) * (n + r) : ℕ) : ℤ) *
    conj (fper f μ₂ (((m + 2 ^ μ₁ * s) * n : ℕ) : ℤ)) * conj (fper f μ₂ ((m * (n + r) : ℕ) : ℤ)) *
      fper f μ₂ ((m * n : ℕ) : ℤ) * fper f μ₁ ((m * n : ℕ) : ℤ) *
        conj (fper f μ₁ ((m * n : ℕ) : ℤ)))) * hA -
    (fper f μ₂ (((m + 2 ^ μ₁ * s) * (n + r) : ℕ) : ℤ) *
    conj (fper f μ₂ (((m + 2 ^ μ₁ * s) * n : ℕ) : ℤ)) * conj (fper f μ₂ ((m * (n + r) : ℕ) : ℤ)) *
      fper f μ₂ ((m * n : ℕ) : ℤ)) * hB

/-- The `S₃` summand after detection is the product of `g` at the four truncated arguments:
`g(r(k₁)) conj g(r(k₂)) conj g(r(k₃)) g(r(k₄))` (Step 5, using `r(a + 2^{μ₀}t) ≡ r(a) + t`). -/
theorem Gt_rdig_eq (f : ℕ → ℂ) {μ₀ μ₁ μ₂ : ℕ} (h01 : μ₀ ≤ μ₁) (h12 : μ₁ ≤ μ₂) (r s m n : ℕ) :
    Gt f μ₀ μ₁ μ₂ r s n (rdig μ₀ μ₂ ((m * n : ℕ) : ℤ)) (rdig μ₀ μ₂ ((m * n + m * r : ℕ) : ℤ)) =
      ∏ i : Fin 4, phis i (fmu12 f μ₁ μ₂ (2 ^ μ₀ * (rdig μ₀ μ₂
        (UstarLemma9.kfun (shifts μ₁ r s i).1 (shifts μ₁ r s i).2.1 (shifts μ₁ r s i).2.2 m n) : ℤ))) := by
  have s0 : shifts μ₁ r s 0 = ((r : ℤ), 2 ^ μ₁ * (s : ℤ), 2 ^ μ₁ * (s : ℤ) * r) := rfl
  have s1 : shifts μ₁ r s 1 = ((r : ℤ), 0, 0) := rfl
  have s2 : shifts μ₁ r s 2 = (0, 2 ^ μ₁ * (s : ℤ), 0) := rfl
  have s3 : shifts μ₁ r s 3 = (0, 0, 0) := rfl
  rw [prod_phis, s0, s1, s2, s3]
  simp only [UstarLemma9.kfun]
  have hpow : (2 : ℤ) ^ μ₁ = 2 ^ μ₀ * 2 ^ (μ₁ - μ₀) := by rw [← pow_add]; congr 1; omega
  have e1 : (m : ℤ) * n + r * m + 2 ^ μ₁ * s * n + 2 ^ μ₁ * s * r =
      ((m * n + m * r : ℕ) : ℤ) + 2 ^ μ₀ * ((2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r : ℕ) : ℤ) := by
    rw [hpow]; push_cast; ring
  have e2 : (m : ℤ) * n + r * m + 0 * n + 0 = ((m * n + m * r : ℕ) : ℤ) := by push_cast; ring
  have e3 : (m : ℤ) * n + 0 * m + 2 ^ μ₁ * s * n + 0 =
      ((m * n : ℕ) : ℤ) + 2 ^ μ₀ * ((2 ^ (μ₁ - μ₀) * s * n : ℕ) : ℤ) := by rw [hpow]; push_cast; ring
  have e4 : (m : ℤ) * n + 0 * m + 0 * n + 0 = ((m * n : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3, e4]
  have g1 := gg_rdig_shift f (le_trans h01 h12) h12 ((m * n + m * r : ℕ) : ℤ)
    ((2 ^ (μ₁ - μ₀) * s * n + 2 ^ (μ₁ - μ₀) * s * r : ℕ) : ℤ)
  have g3 := gg_rdig_shift f (le_trans h01 h12) h12 ((m * n : ℕ) : ℤ)
    ((2 ^ (μ₁ - μ₀) * s * n : ℕ) : ℤ)
  unfold gg at g1 g3
  unfold Gt gg
  rw [g1, g3]
  push_cast
  ring_nf

theorem sum_IM_eq_DZ {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (μ₁ s : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ m ∈ IM M μ₁ s, ∑ n ∈ dyad N, F m n = ∑ p ∈ DZ M ×ˢ DZ N,
      (if p.1.toNat + 2 ^ μ₁ * s ∈ dyad M then (1 : ℂ) else 0) * F p.1.toNat p.2.toNat := by
  unfold IM
  rw [sum_filter, sum_product]
  have : ∀ m, (if m + 2 ^ μ₁ * s ∈ dyad M then ∑ n ∈ dyad N, F m n else 0) =
      ∑ n ∈ DZ N, (if m + 2 ^ μ₁ * s ∈ dyad M then (1 : ℂ) else 0) * F m n.toNat := by
    intro m
    rw [← mul_sum, ← sum_dyad_eq_DZ hN]
    split_ifs <;> simp
  simp only [this]
  exact sum_dyad_eq_DZ hM (fun m => ∑ n ∈ DZ N,
    (if m + 2 ^ μ₁ * s ∈ dyad M then (1 : ℂ) else 0) * F m n.toNat)

/-- `K₉ = 28 + 8 log 2 ≤ 38` (Lemma 9*, `UstarLemma9.K9`). -/
theorem K9_le : UstarLemma9.K9 ≤ 38 := UstarLemma9.K9_le_38

/-- **Step 5** ((63*), change C5): with `μ = Mexp M ≥ 1`, `ν = Mexp N ≥ μ`, (H) `6ρ + 2ρ' ≤ μ`,
`μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`, `μ₀ = μ₁ - 2ρ'`, for all `r, s`:
`|S₂'(r,s) - S₃(r,s)| ≤ 8K₉Cμ₂2^{μ+ν-2ρ'}`, where the exceptional set is the union of the four sets
of Lemma 9* at `k₁, …, k₄` (`UstarLemma9.use_U2`, whose two inputs are discharged above).
Here `K₉ = 28 + 8 log 2 ≤ 38`. Paper: MU26 Part P4a, Step 5, (`P4a:63`). Fully covered. -/
theorem step5 {C : ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hC1 : 1 ≤ C)
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hμν : Mexp M ≤ Mexp N) {ρ ρ' : ℕ}
    (hH : 6 * ρ + 2 * ρ' ≤ Mexp M) (r s : ℕ) :
    ‖S2' f (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N r s -
        S3 f (Mexp M - 2 * ρ - 2 * ρ') (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N r s‖ ≤
      8 * UstarLemma9.K9 * C * (Mexp M + 2 * ρ : ℕ) * (2 : ℝ) ^ (Mexp M + Mexp N - 2 * ρ') := by
  set μ := Mexp M
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hcardM : (dyad M).card ≤ 2 ^ μ :=
    (Cnt1_card_dyad hM).2.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hcardN : (dyad N).card ≤ 2 ^ Mexp N :=
    (Cnt1_card_dyad hN).2.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  set ω : ℤ × ℤ → ℂ := fun p => if p.1.toNat + 2 ^ (μ - 2 * ρ) * s ∈ dyad M then (1 : ℂ) else 0
    with hωdef
  have hω : ∀ p, ‖ω p‖ ≤ 1 := by intro p; simp only [hωdef]; split_ifs <;> simp
  have h := UstarLemma9.use_U2 vaalerCore_holds l4Explicit_holds hf hC hC1 (one_le_Mexp M) hμν hH
    (lo M) (lo N) (dyad M).card (dyad N).card hcardM hcardN (shifts (μ - 2 * ρ) r s) phis phis_le
    ω hω
  have hnn : ∀ p ∈ DZ M ×ˢ DZ N, ((p.1.toNat : ℕ) : ℤ) = p.1 ∧ ((p.2.toNat : ℕ) : ℤ) = p.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact ⟨Int.toNat_of_nonneg (mem_DZ_nonneg h1), Int.toNat_of_nonneg (mem_DZ_nonneg h2)⟩
  have e2 : S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s = ∑ p ∈ Ico (lo M) (lo M + (dyad M).card) ×ˢ
      Ico (lo N) (lo N + (dyad N).card), ω p * ∏ i : Fin 4, phis i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ)
        (UstarLemma9.kfun (shifts (μ - 2 * ρ) r s i).1 (shifts (μ - 2 * ρ) r s i).2.1
          (shifts (μ - 2 * ρ) r s i).2.2 p.1 p.2)) := by
    unfold S2'
    rw [sum_IM_eq_DZ hM0 hN0]
    refine sum_congr rfl (fun p hp => ?_)
    rw [Frs_eq hf, (hnn p hp).1, (hnn p hp).2]
  have e3 : S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s =
      ∑ p ∈ Ico (lo M) (lo M + (dyad M).card) ×ˢ Ico (lo N) (lo N + (dyad N).card),
        ω p * ∏ i : Fin 4, phis i (fmu12 f (μ - 2 * ρ) (μ + 2 * ρ) (2 ^ (μ - 2 * ρ - 2 * ρ') *
          (rdig (μ - 2 * ρ - 2 * ρ') (μ + 2 * ρ)
            (UstarLemma9.kfun (shifts (μ - 2 * ρ) r s i).1 (shifts (μ - 2 * ρ) r s i).2.1
              (shifts (μ - 2 * ρ) r s i).2.2 p.1 p.2) : ℤ))) := by
    unfold S3
    simp only [S3_inner (f := f) (μ₁ := μ - 2 * ρ) (show μ - 2 * ρ - 2 * ρ' ≤ μ + 2 * ρ by omega)]
    rw [sum_IM_eq_DZ hM0 hN0]
    refine sum_congr rfl (fun p hp => ?_)
    rw [Gt_rdig_eq f (by omega) (by omega), (hnn p hp).1, (hnn p hp).2]
  rw [e2, e3]
  exact h

/-! ## Part 5 (W33a). Step 6: two-dimensional Vaaler; `S₄`, `E₄`, `E₄'` -/

/-- A trigonometric polynomial `Σ_{|h|≤H} c_h e(hx)`. -/
noncomputable def Avl (c : ℤ → ℂ) (H : ℕ) (x : ℝ) : ℂ := ∑ h ∈ Icc (-(H : ℤ)) H, c h * ee (h * x)

/-- **A Vaaler pair** at `(α, H)` ((V1) of Part P4a, the part used here): `B = Σ b_h e(h·)` and
`A = Σ a_h e(h·)` are real, `|b_h| ≤ 1/(H+1)`, and `|χ_α - A| ≤ B`. Proposition `propA` holds for
*every* Vaaler pair; `exists_VPair` provides one (Vaaler's theorem) with the remaining clauses of
(V1) (`a₀ = α`, `|a_h| ≤ min(α, 1/(π|h|))`, support in `|h| ≤ H`), as Part P4b needs. -/
structure VPair (α : ℝ) (H : ℕ) (a b : ℤ → ℂ) : Prop where
  b_le : ∀ h, ‖b h‖ ≤ 1 / ((H : ℝ) + 1)
  A_im : ∀ x, (Avl a H x).im = 0
  B_im : ∀ x, (Avl b H x).im = 0
  approx : ∀ x, |chi α x - (Avl a H x).re| ≤ (Avl b H x).re

/-- Vaaler pairs exist (from `Vaaler.vaalerStrong`, through `vaalerCore_holds`), with all the
clauses of (V1). -/
theorem exists_VPair {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) {H : ℕ} (hH : 1 ≤ H) :
    ∃ a b : ℤ → ℂ, VPair α H a b ∧ a 0 = α ∧ b 0 = 1 / ((H : ℂ) + 1) ∧
      (∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ min α (1 / (π * |(h : ℝ)|))) ∧
      (∀ h : ℤ, (H : ℤ) < |h| → a h = 0 ∧ b h = 0) := by
  obtain ⟨a, b, ha0, hb0, ha, hb, hsupp, hAim, hBim, hv⟩ := vaalerCore_holds α h0 h1 H hH
  exact ⟨a, b, ⟨hb, hAim, hBim, hv⟩, ha0, hb0, ha, hsupp⟩

theorem VPair.B_nonneg {α : ℝ} {H : ℕ} {a b : ℤ → ℂ} (hV : VPair α H a b) (x : ℝ) :
    0 ≤ (Avl b H x).re := (abs_nonneg _).trans (hV.approx x)

/-- `S₄(r,s)` of [MR15, p. 2614] (§`P4a:output`): `S₃(r,s)` with `χ_α` replaced by `A_{α,H}`. -/
noncomputable def S4 (f : ℕ → ℂ) (μ₀ μ₁ μ₂ : ℕ) (M N : ℝ) (a : ℤ → ℂ) (H r s : ℕ) : ℂ :=
  ∑ m ∈ IM M μ₁ s, ∑ n ∈ dyad N, ∑ u₀ ∈ range (2 ^ (μ₂ - μ₀)), ∑ u₁ ∈ range (2 ^ (μ₂ - μ₀)),
    Avl a H (((m * n : ℕ) : ℝ) / 2 ^ μ₂ - (u₀ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) *
      Avl a H (((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ - (u₁ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) *
        Gt f μ₀ μ₁ μ₂ r s n u₀ u₁

/-- `E₄(t) = Σ_{M/2<m≤M} Σ_{N/2<n≤N} Σ_{0≤u<P} B_{α,H}((mn+mt)/2^{μ₂} - u/P)` (Step 6). -/
noncomputable def E4 (μ₀ μ₂ : ℕ) (M N : ℝ) (b : ℤ → ℂ) (H t : ℕ) : ℝ :=
  ∑ m ∈ dyad M, ∑ n ∈ dyad N, ∑ u ∈ range (2 ^ (μ₂ - μ₀)),
    (Avl b H (((m * n + m * t : ℕ) : ℝ) / 2 ^ μ₂ - (u : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)).re

/-- `E₄'(r)` (Step 6): the sum of `B(mn/2^{μ₂} - u₀/P) B((mn+mr)/2^{μ₂} - u₁/P)`. -/
noncomputable def E4' (μ₀ μ₂ : ℕ) (M N : ℝ) (b : ℤ → ℂ) (H r : ℕ) : ℝ :=
  ∑ m ∈ dyad M, ∑ n ∈ dyad N, ∑ u₀ ∈ range (2 ^ (μ₂ - μ₀)), ∑ u₁ ∈ range (2 ^ (μ₂ - μ₀)),
    (Avl b H (((m * n : ℕ) : ℝ) / 2 ^ μ₂ - (u₀ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)).re *
      (Avl b H (((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ - (u₁ : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)).re

theorem sum_chi_one {μ₀ μ₂ : ℕ} (h : μ₀ ≤ μ₂) (k : ℤ) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), chi ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹
      ((k : ℝ) / 2 ^ μ₂ - (u : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) = 1 := by
  have := sum_chi_mul h k (fun _ => (1 : ℝ))
  simpa using this

/-- **Step 6** ((64*), change C6, constant 1): for a Vaaler pair at `(α, H)`, `α = 2^{μ₀-μ₂}`,
`|S₃(r,s) - S₄(r,s)| ≤ E₄(r) + E₄(0) + E₄'(r)`.
Paper: MU26 Part P4a, Step 6, (`P4a:64`). Fully covered. -/
theorem step6 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {μ₀ μ₁ μ₂ : ℕ} (h02 : μ₀ ≤ μ₂) {M N : ℝ}
    {a b : ℤ → ℂ} {H : ℕ} (hV : VPair ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ H a b) (r s : ℕ) :
    ‖S3 f μ₀ μ₁ μ₂ M N r s - S4 f μ₀ μ₁ μ₂ M N a H r s‖ ≤
      E4 μ₀ μ₂ M N b H r + E4 μ₀ μ₂ M N b H 0 + E4' μ₀ μ₂ M N b H r := by
  set α : ℝ := ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹
  set P := 2 ^ (μ₂ - μ₀)
  have hα0 : 0 ≤ α := by positivity
  -- pointwise
  set X : ℕ → ℕ → ℕ → ℝ := fun m n u => ((m * n : ℕ) : ℝ) / 2 ^ μ₂ - (u : ℝ) * α
  set Y : ℕ → ℕ → ℕ → ℝ := fun m n u => ((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ - (u : ℝ) * α
  set Bv : ℝ → ℝ := fun x => (Avl b H x).re
  have hAre : ∀ x, Avl a H x = (((Avl a H x).re : ℝ) : ℂ) := by
    intro x; apply Complex.ext <;> simp [hV.A_im x]
  have hchi0 : ∀ x, 0 ≤ chi α x := by
    intro x; unfold chi
    have h1 := Int.floor_le_floor (show x - α ≤ x by linarith)
    have : ((⌊x - α⌋ : ℤ) : ℝ) ≤ ⌊x⌋ := by exact_mod_cast h1
    linarith
  have hpt : ∀ m n u₀ u₁, ‖((chi α (X m n u₀) : ℂ) * (chi α (Y m n u₁) : ℂ) -
      Avl a H (X m n u₀) * Avl a H (Y m n u₁)) * Gt f μ₀ μ₁ μ₂ r s n u₀ u₁‖ ≤
      chi α (X m n u₀) * Bv (Y m n u₁) + Bv (X m n u₀) * chi α (Y m n u₁) +
        Bv (X m n u₀) * Bv (Y m n u₁) := by
    intro m n u₀ u₁
    rw [norm_mul, norm_Gt hf, mul_one, hAre (X m n u₀), hAre (Y m n u₁)]
    have e : ((chi α (X m n u₀) : ℂ) * (chi α (Y m n u₁) : ℂ) -
        (((Avl a H (X m n u₀)).re : ℝ) : ℂ) * (((Avl a H (Y m n u₁)).re : ℝ) : ℂ)) =
        (((chi α (X m n u₀) * chi α (Y m n u₁) -
          (Avl a H (X m n u₀)).re * (Avl a H (Y m n u₁)).re) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact vaaler2D_step (hchi0 _) (hchi0 _) (hV.approx _) (hV.approx _)
  have hdiff : S3 f μ₀ μ₁ μ₂ M N r s - S4 f μ₀ μ₁ μ₂ M N a H r s =
      ∑ m ∈ IM M μ₁ s, ∑ n ∈ dyad N, ∑ u₀ ∈ range P, ∑ u₁ ∈ range P,
        ((chi α (X m n u₀) : ℂ) * (chi α (Y m n u₁) : ℂ) -
          Avl a H (X m n u₀) * Avl a H (Y m n u₁)) * Gt f μ₀ μ₁ μ₂ r s n u₀ u₁ := by
    unfold S3 S4
    simp only [← sum_sub_distrib]
    refine sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => sum_congr rfl (fun u₀ _ =>
      sum_congr rfl (fun u₁ _ => ?_))))
    ring
  set T : ℕ → ℕ → ℝ := fun m n => ∑ u₀ ∈ range P, ∑ u₁ ∈ range P,
    (chi α (X m n u₀) * Bv (Y m n u₁) + Bv (X m n u₀) * chi α (Y m n u₁) +
      Bv (X m n u₀) * Bv (Y m n u₁)) with hTdef
  have hT0 : ∀ m n, 0 ≤ T m n := by
    intro m n
    refine sum_nonneg (fun u₀ _ => sum_nonneg (fun u₁ _ => ?_))
    have := hchi0 (X m n u₀); have := hchi0 (Y m n u₁)
    have := hV.B_nonneg (X m n u₀); have := hV.B_nonneg (Y m n u₁)
    positivity
  have hle1 : ‖S3 f μ₀ μ₁ μ₂ M N r s - S4 f μ₀ μ₁ μ₂ M N a H r s‖ ≤
      ∑ m ∈ dyad M, ∑ n ∈ dyad N, T m n := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show IM M μ₁ s ⊆ dyad M from filter_subset _ _)
      (fun m _ _ => sum_nonneg (fun n _ => hT0 m n)))
    refine sum_le_sum (fun m _ => (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_)))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun u₀ _ => ?_))
    exact (norm_sum_le _ _).trans (sum_le_sum (fun u₁ _ => hpt m n u₀ u₁))
  -- collapse the `χ` sums
  have hcX : ∀ m n, ∑ u ∈ range P, chi α (X m n u) = 1 := by
    intro m n; have := sum_chi_one h02 ((m * n : ℕ) : ℤ)
    simp only [Int.cast_natCast] at this; exact this
  have hcY : ∀ m n, ∑ u ∈ range P, chi α (Y m n u) = 1 := by
    intro m n; have := sum_chi_one h02 ((m * n + m * r : ℕ) : ℤ)
    simp only [Int.cast_natCast] at this; exact this
  have hTeq : ∀ m n, T m n = ∑ u ∈ range P, Bv (Y m n u) + ∑ u ∈ range P, Bv (X m n u) +
      ∑ u₀ ∈ range P, ∑ u₁ ∈ range P, Bv (X m n u₀) * Bv (Y m n u₁) := by
    intro m n
    have a1 : ∑ u₀ ∈ range P, ∑ u₁ ∈ range P, chi α (X m n u₀) * Bv (Y m n u₁) =
        ∑ u ∈ range P, Bv (Y m n u) := by rw [← sum_mul_sum, hcX, one_mul]
    have a2 : ∑ u₀ ∈ range P, ∑ u₁ ∈ range P, Bv (X m n u₀) * chi α (Y m n u₁) =
        ∑ u ∈ range P, Bv (X m n u) := by rw [← sum_mul_sum, hcY, mul_one]
    simp only [hTdef, sum_add_distrib]
    rw [a1, a2]
  have hE : ∑ m ∈ dyad M, ∑ n ∈ dyad N, T m n =
      E4 μ₀ μ₂ M N b H r + E4 μ₀ μ₂ M N b H 0 + E4' μ₀ μ₂ M N b H r := by
    simp only [hTeq, sum_add_distrib]
    unfold E4 E4'
    simp only [Nat.mul_zero, Nat.add_zero]
    rfl
  rw [← hE]; exact hle1

/-! ## Part 6 (W33b). Steps 7–8: `E₄(t)` and `E₄'(r)` -/

theorem ee_intCast (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Orthogonality: `Σ_{0≤u<P} e(-hu/P) = P·1_{P ∣ h}`. -/
theorem sum_ee_orth {P : ℕ} (hP : 1 ≤ P) (h : ℤ) :
    ∑ u ∈ range P, ee ((h : ℝ) * (-(u : ℝ) * (P : ℝ)⁻¹)) = if (P : ℤ) ∣ h then (P : ℂ) else 0 := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  set z := ee (-(h : ℝ) / P)
  have hz : ∀ u : ℕ, ee ((h : ℝ) * (-(u : ℝ) * (P : ℝ)⁻¹)) = z ^ u := by
    intro u; rw [← ee_natMul']; congr 1; field_simp
  simp only [hz]
  split_ifs with hd
  · obtain ⟨j, hj⟩ := hd
    have : z = 1 := by
      simp only [z]
      rw [show -(h : ℝ) / P = ((-j : ℤ) : ℝ) by rw [hj]; push_cast; field_simp]
      exact ee_intCast _
    simp [this]
  · have hz1 : z ≠ 1 := by
      intro h1
      have := norm_ee_sub_one (-(h : ℝ) / P)
      rw [← show z = ee (-(h : ℝ) / P) from rfl, h1, sub_self, norm_zero] at this
      have hs : Real.sin (π * (-(h : ℝ) / P)) = 0 := by
        have h2 : |Real.sin (π * (-(h : ℝ) / P))| = 0 := by linarith
        exact abs_eq_zero.1 h2
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨n, hn⟩ := hs
      apply hd
      refine ⟨-n, ?_⟩
      have : (n : ℝ) = -(h : ℝ) / P := by
        have hpi := Real.pi_pos
        field_simp at hn ⊢
        nlinarith [hn]
      have : (h : ℝ) = (P : ℝ) * (-n : ℤ) := by push_cast; rw [this]; field_simp
      exact_mod_cast this
    have hzP : z ^ P = 1 := by
      simp only [z]; rw [← ee_natMul', show (P : ℝ) * (-(h : ℝ) / P) = ((-h : ℤ) : ℝ) by
        push_cast; field_simp]
      exact ee_intCast _
    rw [geom_sum_eq hz1, hzP, sub_self, zero_div]

/-- Reindexing `h = h'P`: `Σ_{|h|≤KP} 1_{P∣h} F(h) = Σ_{|h'|≤K} F(h'P)`. -/
theorem sum_Icc_dvd {β : Type*} [AddCommMonoid β] {P : ℕ} (hP : 1 ≤ P) (K : ℕ) (F : ℤ → β) :
    ∑ h ∈ Icc (-((K * P : ℕ) : ℤ)) ((K * P : ℕ) : ℤ), (if (P : ℤ) ∣ h then F h else 0) =
      ∑ h' ∈ Icc (-(K : ℤ)) K, F (h' * P) := by
  rw [← sum_filter]
  have hP0 : (0 : ℤ) < P := by exact_mod_cast hP
  have himg : (Icc (-((K * P : ℕ) : ℤ)) ((K * P : ℕ) : ℤ)).filter (fun h => (P : ℤ) ∣ h) =
      (Icc (-(K : ℤ)) K).image (fun h' : ℤ => h' * (P : ℤ)) := by
    ext h
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      refine ⟨j, ⟨?_, ?_⟩, by ring⟩
      · push_cast at h1; by_contra hc; push_neg at hc; nlinarith
      · push_cast at h2; by_contra hc; push_neg at hc; nlinarith
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨j, by ring⟩⟩
      · push_cast; nlinarith
      · push_cast; nlinarith
  rw [himg, sum_image]
  intro x _ y _ hxy
  exact mul_right_cancel₀ hP0.ne' hxy

/-- **The `u`-sum of `B_{α,H}`** (Steps 7–8, "summing over `u`, which gives `P` if `P ∣ h`"):
for `H = KP`, `Σ_{0≤u<P} B(y - u/P) = P Σ_{|h'|≤K} b_{h'P} e(h'Py)`. -/
theorem sumU_Avl (c : ℤ → ℂ) {P : ℕ} (hP : 1 ≤ P) (K : ℕ) (y : ℝ) :
    ∑ u ∈ range P, Avl c (K * P) (y - (u : ℝ) * (P : ℝ)⁻¹) =
      (P : ℂ) * ∑ h' ∈ Icc (-(K : ℤ)) K, c (h' * P) * ee (((h' * P : ℤ) : ℝ) * y) := by
  unfold Avl
  rw [sum_comm]
  have : ∀ h : ℤ, ∑ u ∈ range P, c h * ee (h * (y - (u : ℝ) * (P : ℝ)⁻¹)) =
      (if (P : ℤ) ∣ h then (P : ℂ) * (c h * ee (h * y)) else 0) := by
    intro h
    have e : ∀ u : ℕ, c h * ee (h * (y - (u : ℝ) * (P : ℝ)⁻¹)) =
        c h * ee (h * y) * ee ((h : ℝ) * (-(u : ℝ) * (P : ℝ)⁻¹)) := by
      intro u; rw [mul_assoc, ← ee_add]; congr 2; ring
    simp only [e]
    rw [← mul_sum, sum_ee_orth hP]
    split_ifs <;> ring
  simp only [this]
  rw [sum_Icc_dvd hP K (fun h => (P : ℂ) * (c h * ee (h * y))), mul_sum]

/-- (G) over `(N/2, N]`, with an extra phase: `|Σ_{N/2<n≤N} e(nξ + φ)| ≤ min(N, |sin πξ|⁻¹)`. -/
theorem geom_dyad_le {N : ℝ} (hN : 1 ≤ N) (ξ φ : ℝ) :
    ‖∑ n ∈ dyad N, ee ((n : ℝ) * ξ + φ)‖ ≤ minSin N ξ := by
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have e : ∑ n ∈ dyad N, ee ((n : ℝ) * ξ + φ) = ee φ * ∑ n ∈ DZ N, ee ((n : ℝ) * ξ) := by
    rw [sum_dyad_eq_DZ hN0, mul_sum]
    refine sum_congr rfl (fun n hn => ?_)
    rw [ee_add, mul_comm]
    congr 3
    have := mem_DZ_nonneg hn
    exact_mod_cast Int.toNat_of_nonneg this
  rw [e, norm_mul, norm_ee, one_mul]
  unfold DZ
  exact (geom_sum_le _ _ ξ).trans (minSin_mono' (card_dyad_le hN) ξ)
where
  minSin_mono' {U U' : ℝ} (h : U ≤ U') (ξ : ℝ) : minSin U ξ ≤ minSin U' ξ :=
    UstarLemma9.minSin_mono h ξ

/-- `G(h) = Σ_{M/2<m≤M} min(N, |sin(πhm/2^{μ₀})|⁻¹)`. -/
noncomputable def Gs (M N : ℝ) (μ₀ : ℕ) (h : ℤ) : ℝ :=
  ∑ m ∈ dyad M, minSin N ((h : ℝ) * m / 2 ^ μ₀)

theorem Gs_nonneg {M N : ℝ} (hN : 0 ≤ N) (μ₀ : ℕ) (h : ℤ) : 0 ≤ Gs M N μ₀ h :=
  sum_nonneg (fun _ _ => minSin_nonneg hN _)

/-- **The `h`-sum** of Steps 7–8 ((Cnt2) in `m`, then (L5) with `m = 2^{μ₀}`, `U = N`):
for `μ₀ + 1 ≤ μ = Mexp M`,
`Σ_{|h|≤A} G(h) ≤ MN + 2^{μ-μ₀} A (μ₀+1)(N + 2^{μ₀})`. -/
theorem sum_Gs_le {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {μ₀ : ℕ} (hμ₀ : μ₀ + 1 ≤ Mexp M)
    (A : ℕ) :
    ∑ h ∈ Icc (-(A : ℤ)) A, Gs M N μ₀ h ≤
      M * N + 2 ^ (Mexp M - μ₀) * A * ((μ₀ + 1) * (N + 2 ^ μ₀)) := by
  rw [UstarLemma9.sum_Icc_symm]
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hG0 : Gs M N μ₀ 0 ≤ M * N := by
    unfold Gs
    have : ∀ m ∈ dyad M, minSin N (((0 : ℤ) : ℝ) * m / 2 ^ μ₀) = N := by
      intro m _; unfold minSin; simp
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_dyad_le hM) hN0
  set F : ℤ → ℕ → ℝ := fun h m => minSin N ((h : ℝ) * m / 2 ^ μ₀) with hFdef
  have hper : ∀ h : ℤ, ∀ m, F h (m + 2 ^ μ₀) = F h m := by
    intro h m; simp only [hFdef]
    rw [show (h : ℝ) * ((m + 2 ^ μ₀ : ℕ) : ℝ) / 2 ^ μ₀ = (h : ℝ) * m / 2 ^ μ₀ + ((h : ℤ) : ℝ) by
      push_cast; field_simp]
    exact UstarLemma9.minSin_add_int _ _ _
  have hcnt : ∀ a : ℕ, Gs M N μ₀ a + Gs M N μ₀ (-(a : ℤ)) ≤ 2 ^ (Mexp M - 1 - μ₀) *
      (∑ m ∈ range (2 ^ μ₀), F a m + ∑ m ∈ range (2 ^ μ₀), F (-(a : ℤ)) m) := by
    intro a
    have := Cnt2_periodic_sum hM (η := μ₀) (by omega) (F := fun m => F a m + F (-(a : ℤ)) m)
      (fun m => add_nonneg (minSin_nonneg hN0 _) (minSin_nonneg hN0 _))
      (fun m => by simp only [hper])
    rw [sum_add_distrib, sum_add_distrib] at this
    exact this
  have hL5 := UstarPrimes.L5_two (m := 2 ^ μ₀) Nat.one_le_two_pow (A := (A : ℝ)) (by positivity)
    hN0 (fun _ => 0)
  rw [Nat.floor_natCast] at hL5
  have hL5' : ∑ a ∈ Icc 1 A, (∑ m ∈ range (2 ^ μ₀), F a m + ∑ m ∈ range (2 ^ μ₀), F (-(a : ℤ)) m) ≤
      2 * A * (UstarTools.tau (2 ^ μ₀) * N + (2 ^ μ₀ : ℕ) * (1 + Real.log (2 ^ μ₀ : ℕ))) := by
    have key : ∀ (h : ℤ) (m : ℕ), F h m = minSin N (((h : ℝ) * (m : ℝ) + 0) / ((2 ^ μ₀ : ℕ) : ℝ)) := by
      intro h m; simp only [hFdef]; congr 1; push_cast; ring
    beta_reduce at hL5
    refine le_trans (le_of_eq (sum_congr rfl (fun a _ => ?_))) hL5
    rw [sum_congr rfl (fun m _ => key (a : ℤ) m), sum_congr rfl (fun m _ => key (-(a : ℤ)) m)]
    push_cast; rfl
  rw [tau_two_pow] at hL5'
  have hlog : (1 + Real.log ((2 ^ μ₀ : ℕ) : ℝ)) ≤ μ₀ + 1 := by
    push_cast; rw [Real.log_pow]
    have := Real.log_two_lt_d9
    have : Real.log 2 ≤ 1 := by linarith
    have : (μ₀ : ℝ) * Real.log 2 ≤ μ₀ := by
      have : (0 : ℝ) ≤ μ₀ := Nat.cast_nonneg _
      nlinarith
    linarith
  have hpow : (2 : ℝ) ^ (Mexp M - 1 - μ₀) * 2 = 2 ^ (Mexp M - μ₀) := by
    rw [← pow_succ]; congr 1; omega
  have hsum : ∑ a ∈ Icc 1 A, (Gs M N μ₀ a + Gs M N μ₀ (-(a : ℤ))) ≤
      2 ^ (Mexp M - μ₀) * A * ((μ₀ + 1) * (N + 2 ^ μ₀)) := by
    refine (sum_le_sum (fun a _ => hcnt a)).trans ?_
    rw [← mul_sum]
    have h2 : (2 : ℝ) ^ (Mexp M - 1 - μ₀) * (2 * A * (((μ₀ + 1 : ℕ) : ℝ) * N + (2 ^ μ₀ : ℕ) *
        (1 + Real.log (2 ^ μ₀ : ℕ)))) ≤ 2 ^ (Mexp M - μ₀) * A * ((μ₀ + 1) * (N + 2 ^ μ₀)) := by
      rw [← hpow]
      have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
      have hp : (0 : ℝ) < 2 ^ (Mexp M - 1 - μ₀) := by positivity
      have hq : (0 : ℝ) ≤ ((2 ^ μ₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      have : ((2 ^ μ₀ : ℕ) : ℝ) * (1 + Real.log (2 ^ μ₀ : ℕ)) ≤ (2 ^ μ₀ : ℕ) * (μ₀ + 1) :=
        mul_le_mul_of_nonneg_left hlog hq
      have e : ((2 ^ μ₀ : ℕ) : ℝ) = 2 ^ μ₀ := by push_cast; rfl
      rw [e] at this
      push_cast
      have : ((μ₀ : ℝ) + 1) * N + 2 ^ μ₀ * (1 + Real.log (2 ^ μ₀)) ≤ (μ₀ + 1) * (N + 2 ^ μ₀) := by
        push_cast at this; nlinarith
      have h3 : 0 ≤ 2 ^ (Mexp M - 1 - μ₀) * (2 * (A : ℝ)) := by positivity
      calc (2 : ℝ) ^ (Mexp M - 1 - μ₀) * (2 * A * ((μ₀ + 1) * N + 2 ^ μ₀ * (1 + Real.log (2 ^ μ₀))))
          = 2 ^ (Mexp M - 1 - μ₀) * (2 * A) * ((μ₀ + 1) * N + 2 ^ μ₀ * (1 + Real.log (2 ^ μ₀))) := by
            ring
        _ ≤ 2 ^ (Mexp M - 1 - μ₀) * (2 * A) * ((μ₀ + 1) * (N + 2 ^ μ₀)) :=
            mul_le_mul_of_nonneg_left this h3
        _ = _ := by ring
    have h4 : (0 : ℝ) ≤ 2 ^ (Mexp M - 1 - μ₀) := by positivity
    exact (mul_le_mul_of_nonneg_left hL5' h4).trans h2
  linarith

/-- The `u`-sum of `B_{α,H}` at `(mn+mt)/2^{μ₂}`, with `H = 2^{μ₂-μ₀+σ}`:
`P Σ_{|h|≤2^σ} b_{hP} e(n·hm/2^{μ₀} + hmt/2^{μ₀})`. -/
theorem uform (c : ℤ → ℂ) {μ₀ μ₂ : ℕ} (h02 : μ₀ ≤ μ₂) (σ m n t : ℕ) :
    ∑ u ∈ range (2 ^ (μ₂ - μ₀)), Avl c (2 ^ (μ₂ - μ₀ + σ))
        (((m * n + m * t : ℕ) : ℝ) / 2 ^ μ₂ - (u : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) =
      ((2 ^ (μ₂ - μ₀) : ℕ) : ℂ) * ∑ h ∈ Icc (-((2 ^ σ : ℕ) : ℤ)) ((2 ^ σ : ℕ) : ℤ),
        c (h * ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ)) *
          ee ((n : ℝ) * ((h : ℝ) * m / 2 ^ μ₀) + (h : ℝ) * m * t / 2 ^ μ₀) := by
  have hH : 2 ^ (μ₂ - μ₀ + σ) = 2 ^ σ * 2 ^ (μ₂ - μ₀) := by rw [pow_add, mul_comm]
  have hα : ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ = (((2 ^ (μ₂ - μ₀) : ℕ) : ℝ))⁻¹ := by push_cast; rfl
  rw [hH, hα, sumU_Avl c Nat.one_le_two_pow (2 ^ σ)]
  refine congrArg (fun z => ((2 ^ (μ₂ - μ₀) : ℕ) : ℂ) * z) (sum_congr rfl (fun h _ => ?_))
  refine congrArg (fun w => c (h * ((2 ^ (μ₂ - μ₀) : ℕ) : ℤ)) * ee w) ?_
  have hpow : (2 : ℝ) ^ μ₂ = 2 ^ μ₀ * 2 ^ (μ₂ - μ₀) := by rw [← pow_add]; congr 1; omega
  rw [hpow]; push_cast; field_simp

/-- `P/(H+1) ≤ 1/K` for `H = KP`. -/
theorem P_div_le {P K : ℕ} (hP : 1 ≤ P) (hK : 1 ≤ K) :
    (P : ℝ) * (1 / (((K * P : ℕ) : ℝ) + 1)) ≤ 1 / K := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hKR]
  push_cast; nlinarith

/-- The exponent bookkeeping of Steps 7–8: `2^{μ-μ₀}(N + 2^{μ₀}) ≤ 2 · 2^{μ+ν-σ}` for
`σ ≤ μ₀ ≤ μ`, `σ ≤ ν`, `N ≤ 2^ν`. -/
theorem pow_book {μ ν μ₀ σ : ℕ} (h1 : μ₀ ≤ μ) (h2 : σ ≤ μ₀) (h3 : σ ≤ ν) {N : ℝ}
    (hN : N ≤ 2 ^ ν) :
    (2 : ℝ) ^ (μ - μ₀) * (N + 2 ^ μ₀) ≤ 2 * ((2 : ℝ) ^ (μ + ν) / 2 ^ σ) := by
  have hs : (0 : ℝ) < 2 ^ σ := by positivity
  have a1 : (2 : ℝ) ^ (μ - μ₀) * 2 ^ ν ≤ 2 ^ (μ + ν) / 2 ^ σ := by
    rw [le_div_iff₀ hs, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have a2 : (2 : ℝ) ^ (μ - μ₀) * 2 ^ μ₀ ≤ 2 ^ (μ + ν) / 2 ^ σ := by
    rw [le_div_iff₀ hs, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have : (2 : ℝ) ^ (μ - μ₀) * N ≤ 2 ^ (μ - μ₀) * 2 ^ ν :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  nlinarith

/-- **Step 7** ((65)–(68*), change C7): for a Vaaler pair at `(α, H)`, `α = 2^{μ₀-μ₂}`,
`H = 2^{μ₂-μ₀+σ}`, and `σ ≤ μ₀ ≤ μ - 1`, `σ ≤ ν` (`μ = Mexp M`, `ν = Mexp N`), for every `t`:
`E₄(t) ≤ 3(μ₀+1) 2^{μ+ν-σ}`. In the application `σ = 2ρ`.
Paper: MU26 Part P4a, Step 7, (`P4a:68`). Fully covered. -/
theorem step7 {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {μ₀ μ₂ σ : ℕ} (h02 : μ₀ ≤ μ₂)
    (hμ₀ : μ₀ + 1 ≤ Mexp M) (hσ0 : σ ≤ μ₀) (hσν : σ ≤ Mexp N) {a b : ℤ → ℂ}
    (hV : VPair ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (2 ^ (μ₂ - μ₀ + σ)) a b) (t : ℕ) :
    E4 μ₀ μ₂ M N b (2 ^ (μ₂ - μ₀ + σ)) t ≤
      3 * (μ₀ + 1) * ((2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ) := by
  set P : ℕ := 2 ^ (μ₂ - μ₀) with hPdef
  set K : ℕ := 2 ^ σ with hKdef
  set H : ℕ := 2 ^ (μ₂ - μ₀ + σ) with hHdef
  have hHKP : H = K * P := by rw [hHdef, hKdef, hPdef, pow_add, mul_comm]
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set W : ℤ → ℂ := fun h => ∑ m ∈ dyad M, ∑ n ∈ dyad N,
    ee ((n : ℝ) * ((h : ℝ) * m / 2 ^ μ₀) + (h : ℝ) * m * t / 2 ^ μ₀) with hWdef
  have hW : ∀ h, ‖W h‖ ≤ Gs M N μ₀ h := by
    intro h
    refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
    exact geom_dyad_le hN _ _
  have hE : E4 μ₀ μ₂ M N b H t = ((P : ℂ) * ∑ h ∈ Icc (-(K : ℤ)) K,
      b (h * (P : ℤ)) * W h).re := by
    unfold E4
    simp only [← Complex.re_sum]
    refine congrArg Complex.re ?_
    calc ∑ m ∈ dyad M, ∑ n ∈ dyad N, ∑ u ∈ range (2 ^ (μ₂ - μ₀)), Avl b H
          (((m * n + m * t : ℕ) : ℝ) / 2 ^ μ₂ - (u : ℝ) * ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
        = ∑ m ∈ dyad M, ∑ n ∈ dyad N, ∑ h ∈ Icc (-(K : ℤ)) K, (P : ℂ) * (b (h * (P : ℤ)) *
            ee ((n : ℝ) * ((h : ℝ) * m / 2 ^ μ₀) + (h : ℝ) * m * t / 2 ^ μ₀)) := by
          refine sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => ?_))
          rw [uform b h02 σ m n t, Finset.mul_sum]
      _ = ∑ h ∈ Icc (-(K : ℤ)) K, ∑ m ∈ dyad M, ∑ n ∈ dyad N, (P : ℂ) * (b (h * (P : ℤ)) *
            ee ((n : ℝ) * ((h : ℝ) * m / 2 ^ μ₀) + (h : ℝ) * m * t / 2 ^ μ₀)) := by
          rw [sum_congr rfl (fun m _ => Finset.sum_comm)]; exact Finset.sum_comm
      _ = _ := by
          simp only [hWdef, Finset.mul_sum]
  have hbound : E4 μ₀ μ₂ M N b H t ≤ 1 / K * ∑ h ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ h := by
    rw [hE]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    have h1 : ‖∑ h ∈ Icc (-(K : ℤ)) K, b (h * (P : ℤ)) * W h‖ ≤
        1 / ((H : ℝ) + 1) * ∑ h ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ h := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum (fun h _ => ?_))
      rw [norm_mul]
      exact mul_le_mul (hV.b_le _) (hW h) (norm_nonneg _) (by positivity)
    have hG : 0 ≤ ∑ h ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ h :=
      sum_nonneg (fun h _ => Gs_nonneg hN0 μ₀ h)
    calc (P : ℝ) * ‖∑ h ∈ Icc (-(K : ℤ)) K, b (h * (P : ℤ)) * W h‖
        ≤ P * (1 / ((H : ℝ) + 1) * ∑ h ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ h) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (P * (1 / ((H : ℝ) + 1))) * ∑ h ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ h := by ring
      _ ≤ 1 / K * ∑ h ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ h := by
          apply mul_le_mul_of_nonneg_right _ hG
          rw [hHKP]; exact P_div_le hP1 hK1
  have hG := sum_Gs_le hM hN hμ₀ K
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKpow : (K : ℝ) = 2 ^ σ := by rw [hKdef]; push_cast; rfl
  have hMl : M < 2 ^ Mexp M := (Mexp_spec hM).2
  have hNl : N < 2 ^ Mexp N := (Mexp_spec hN).2
  have hMN : M * N ≤ 2 ^ (Mexp M + Mexp N) := by
    rw [pow_add]; exact mul_le_mul hMl.le hNl.le hN0 (by positivity)
  have hbook := pow_book (μ := Mexp M) (ν := Mexp N) (by omega) hσ0 hσν hNl.le
  refine hbound.trans ?_
  rw [hKpow] at hG ⊢
  have hQ : (0 : ℝ) ≤ (2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ := by positivity
  have e : 1 / (2 : ℝ) ^ σ * (M * N + 2 ^ (Mexp M - μ₀) * 2 ^ σ * ((μ₀ + 1) * (N + 2 ^ μ₀))) =
      M * N / 2 ^ σ + (μ₀ + 1) * (2 ^ (Mexp M - μ₀) * (N + 2 ^ μ₀)) := by
    field_simp
  have h1 : 1 / (2 : ℝ) ^ σ * ∑ h ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ h ≤
      M * N / 2 ^ σ + (μ₀ + 1) * (2 ^ (Mexp M - μ₀) * (N + 2 ^ μ₀)) := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hG (by positivity)
  have h2 : M * N / 2 ^ σ ≤ (2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ :=
    div_le_div_of_nonneg_right hMN (by positivity)
  have h3 : ((μ₀ : ℝ) + 1) * (2 ^ (Mexp M - μ₀) * (N + 2 ^ μ₀)) ≤
      (μ₀ + 1) * (2 * ((2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ)) :=
    mul_le_mul_of_nonneg_left hbook (by positivity)
  have h4 : (2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ ≤ (μ₀ + 1) * ((2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ) := by
    have : (1 : ℝ) ≤ μ₀ + 1 := by have : (0 : ℝ) ≤ μ₀ := Nat.cast_nonneg _
                                  linarith
    nlinarith
  nlinarith

theorem swap4 {β : Type*} [AddCommMonoid β] (F : ℕ → ℕ → ℤ → ℤ → β) (s t : Finset ℕ)
    (u v : Finset ℤ) :
    ∑ m ∈ s, ∑ n ∈ t, ∑ a ∈ u, ∑ b ∈ v, F m n a b = ∑ a ∈ u, ∑ b ∈ v, ∑ m ∈ s, ∑ n ∈ t, F m n a b := by
  calc ∑ m ∈ s, ∑ n ∈ t, ∑ a ∈ u, ∑ b ∈ v, F m n a b
      = ∑ m ∈ s, ∑ a ∈ u, ∑ n ∈ t, ∑ b ∈ v, F m n a b :=
        sum_congr rfl (fun m _ => Finset.sum_comm)
    _ = ∑ m ∈ s, ∑ a ∈ u, ∑ b ∈ v, ∑ n ∈ t, F m n a b :=
        sum_congr rfl (fun m _ => sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ a ∈ u, ∑ m ∈ s, ∑ b ∈ v, ∑ n ∈ t, F m n a b := Finset.sum_comm
    _ = _ := sum_congr rfl (fun a _ => Finset.sum_comm)

/-- `Σ_{|h₀|,|h₁|≤K} G(h₀+h₁) ≤ (2K+1) Σ_{|h|≤2K} G(h)` for `G ≥ 0`. -/
theorem sum_sum_add_le (G : ℤ → ℝ) (hG : ∀ h, 0 ≤ G h) (K : ℕ) :
    ∑ h₀ ∈ Icc (-(K : ℤ)) K, ∑ h₁ ∈ Icc (-(K : ℤ)) K, G (h₀ + h₁) ≤
      (2 * K + 1) * ∑ h ∈ Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), G h := by
  have h1 : ∀ h₀ ∈ Icc (-(K : ℤ)) K, ∑ h₁ ∈ Icc (-(K : ℤ)) K, G (h₀ + h₁) ≤
      ∑ h ∈ Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), G h := by
    intro h₀ hh₀
    rw [← sum_image (s := Icc (-(K : ℤ)) K) (g := fun h₁ => h₀ + h₁) (f := G)
      (fun x _ y _ hxy => by simpa using hxy)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro h hh
      rw [mem_image] at hh
      obtain ⟨h₁, hh₁, rfl⟩ := hh
      rw [mem_Icc] at hh₀ hh₁ ⊢; push_cast; omega
    · intro h _ _; exact hG h
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_const, Int.card_Icc, nsmul_eq_mul]
  congr 1
  rw [show (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast; ring

/-- **Step 8** ((69*)–(70*), change C8): for a Vaaler pair at `(α, H)`, `α = 2^{μ₀-μ₂}`,
`H = 2^{μ₂-μ₀+σ}`, `2 ≤ μ₀`, `σ ≤ μ₀ ≤ μ - 1`, `σ ≤ ν`, for every `r`:
`E₄'(r) ≤ 13(μ₀+1) 2^{μ+ν-σ}`. (The diagonal terms `h₀' + h₁' = 0` are bounded trivially by
`3·2^{μ+ν-σ} ≤ (μ₀+1)2^{μ+ν-σ}`, instead of the note's (L4) argument; the constant 13 is the same.)
Paper: MU26 Part P4a, Step 8, (`P4a:69`). Fully covered. -/
theorem step8 {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) {μ₀ μ₂ σ : ℕ} (h02 : μ₀ ≤ μ₂)
    (hμ₀ : μ₀ + 1 ≤ Mexp M) (hμ₀2 : 2 ≤ μ₀) (hσ0 : σ ≤ μ₀) (hσν : σ ≤ Mexp N) {a b : ℤ → ℂ}
    (hV : VPair ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (2 ^ (μ₂ - μ₀ + σ)) a b) (r : ℕ) :
    E4' μ₀ μ₂ M N b (2 ^ (μ₂ - μ₀ + σ)) r ≤
      13 * (μ₀ + 1) * ((2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ) := by
  set P : ℕ := 2 ^ (μ₂ - μ₀) with hPdef
  set K : ℕ := 2 ^ σ with hKdef
  set H : ℕ := 2 ^ (μ₂ - μ₀ + σ) with hHdef
  have hHKP : H = K * P := by rw [hHdef, hKdef, hPdef, pow_add, mul_comm]
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set α : ℝ := ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹
  set Z0 : ℕ → ℕ → ℂ := fun m n => ∑ u ∈ range P,
    Avl b H (((m * n : ℕ) : ℝ) / 2 ^ μ₂ - (u : ℝ) * α) with hZ0
  set Z1 : ℕ → ℕ → ℂ := fun m n => ∑ u ∈ range P,
    Avl b H (((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ - (u : ℝ) * α) with hZ1
  have hZ0im : ∀ m n, (Z0 m n).im = 0 := by
    intro m n; simp only [hZ0, Complex.im_sum, hV.B_im, sum_const_zero]
  have hterm : ∀ m n, ∑ u₀ ∈ range P, ∑ u₁ ∈ range P,
      (Avl b H (((m * n : ℕ) : ℝ) / 2 ^ μ₂ - (u₀ : ℝ) * α)).re *
        (Avl b H (((m * n + m * r : ℕ) : ℝ) / 2 ^ μ₂ - (u₁ : ℝ) * α)).re = (Z0 m n * Z1 m n).re := by
    intro m n
    rw [← sum_mul_sum, Complex.mul_re, hZ0im, zero_mul, sub_zero, hZ0, hZ1, Complex.re_sum,
      Complex.re_sum]
  -- the Fourier forms
  have hZ0f : ∀ m n, Z0 m n = (P : ℂ) * ∑ h ∈ Icc (-(K : ℤ)) K, b (h * (P : ℤ)) *
      ee ((n : ℝ) * ((h : ℝ) * m / 2 ^ μ₀) + (h : ℝ) * m * (0 : ℕ) / 2 ^ μ₀) := by
    intro m n
    have := uform b h02 σ m n 0
    simp only [Nat.mul_zero, Nat.add_zero] at this
    exact this
  have hZ1f : ∀ m n, Z1 m n = (P : ℂ) * ∑ h ∈ Icc (-(K : ℤ)) K, b (h * (P : ℤ)) *
      ee ((n : ℝ) * ((h : ℝ) * m / 2 ^ μ₀) + (h : ℝ) * m * r / 2 ^ μ₀) :=
    fun m n => uform b h02 σ m n r
  set V : ℤ → ℤ → ℂ := fun h₀ h₁ => ∑ m ∈ dyad M, ∑ n ∈ dyad N,
    ee ((n : ℝ) * (((h₀ + h₁ : ℤ) : ℝ) * m / 2 ^ μ₀) + (h₁ : ℝ) * m * r / 2 ^ μ₀) with hVdef
  have hprod : ∑ m ∈ dyad M, ∑ n ∈ dyad N, Z0 m n * Z1 m n =
      ∑ h₀ ∈ Icc (-(K : ℤ)) K, ∑ h₁ ∈ Icc (-(K : ℤ)) K,
        (P : ℂ) * P * (b (h₀ * (P : ℤ)) * b (h₁ * (P : ℤ))) * V h₀ h₁ := by
    have e : ∀ m n, Z0 m n * Z1 m n = ∑ h₀ ∈ Icc (-(K : ℤ)) K, ∑ h₁ ∈ Icc (-(K : ℤ)) K,
        (P : ℂ) * P * (b (h₀ * (P : ℤ)) * b (h₁ * (P : ℤ))) *
          ee ((n : ℝ) * (((h₀ + h₁ : ℤ) : ℝ) * m / 2 ^ μ₀) + (h₁ : ℝ) * m * r / 2 ^ μ₀) := by
      intro m n
      rw [hZ0f, hZ1f, mul_mul_mul_comm, sum_mul_sum, Finset.mul_sum]
      refine sum_congr rfl (fun h₀ _ => ?_)
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun h₁ _ => ?_)
      have : ee ((n : ℝ) * ((h₀ : ℝ) * m / 2 ^ μ₀) + (h₀ : ℝ) * m * ((0 : ℕ) : ℝ) / 2 ^ μ₀) *
          ee ((n : ℝ) * ((h₁ : ℝ) * m / 2 ^ μ₀) + (h₁ : ℝ) * m * r / 2 ^ μ₀) =
          ee ((n : ℝ) * (((h₀ + h₁ : ℤ) : ℝ) * m / 2 ^ μ₀) + (h₁ : ℝ) * m * r / 2 ^ μ₀) := by
        rw [← ee_add]; congr 1; push_cast; ring
      rw [← this]; ring
    simp only [e]
    rw [swap4]
    refine sum_congr rfl (fun h₀ _ => sum_congr rfl (fun h₁ _ => ?_))
    simp only [hVdef, Finset.mul_sum]
  have hVle : ∀ h₀ h₁, ‖V h₀ h₁‖ ≤ Gs M N μ₀ (h₀ + h₁) := by
    intro h₀ h₁
    refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
    exact geom_dyad_le hN _ _
  set pK : ℝ := (P : ℝ) * (1 / ((H : ℝ) + 1)) with hpK
  have hpK0 : 0 ≤ pK := by positivity
  have hpK1 : pK ≤ 1 / K := by rw [hpK, hHKP]; exact P_div_le hP1 hK1
  have hGsum := sum_sum_add_le (Gs M N μ₀) (fun h => Gs_nonneg hN0 μ₀ h) K
  set SG := ∑ h ∈ Icc (-((2 * K : ℕ) : ℤ)) ((2 * K : ℕ) : ℤ), Gs M N μ₀ h
  have hSG0 : 0 ≤ SG := sum_nonneg (fun h _ => Gs_nonneg hN0 μ₀ h)
  have hbound : E4' μ₀ μ₂ M N b H r ≤ pK ^ 2 * ((2 * K + 1) * SG) := by
    have hE : E4' μ₀ μ₂ M N b H r = ∑ m ∈ dyad M, ∑ n ∈ dyad N, (Z0 m n * Z1 m n).re := by
      unfold E4'; exact sum_congr rfl (fun m _ => sum_congr rfl (fun n _ => hterm m n))
    rw [hE]
    simp only [← Complex.re_sum]
    rw [hprod]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ h₀ ∈ Icc (-(K : ℤ)) K, ‖∑ h₁ ∈ Icc (-(K : ℤ)) K,
        (P : ℂ) * P * (b (h₀ * (P : ℤ)) * b (h₁ * (P : ℤ))) * V h₀ h₁‖ ≤
        pK ^ 2 * ∑ h₁ ∈ Icc (-(K : ℤ)) K, Gs M N μ₀ (h₀ + h₁) := by
      intro h₀ _
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum (fun h₁ _ => ?_))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
      have hb0 := hV.b_le (h₀ * (P : ℤ))
      have hb1 := hV.b_le (h₁ * (P : ℤ))
      have hv := hVle h₀ h₁
      have : ‖b (h₀ * (P : ℤ))‖ * ‖b (h₁ * (P : ℤ))‖ ≤ (1 / ((H : ℝ) + 1)) ^ 2 := by
        rw [sq]; exact mul_le_mul hb0 hb1 (norm_nonneg _) (by positivity)
      calc (P : ℝ) * P * (‖b (h₀ * (P : ℤ))‖ * ‖b (h₁ * (P : ℤ))‖) * ‖V h₀ h₁‖
          ≤ (P : ℝ) * P * (1 / ((H : ℝ) + 1)) ^ 2 * Gs M N μ₀ (h₀ + h₁) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left this (by positivity)) hv
              (norm_nonneg _) (by positivity)
        _ = pK ^ 2 * Gs M N μ₀ (h₀ + h₁) := by rw [hpK]; ring
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hGsum (by positivity)
  have hG := sum_Gs_le hM hN hμ₀ (2 * K)
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKpow : (K : ℝ) = 2 ^ σ := by rw [hKdef]; push_cast; rfl
  have hMl : M < 2 ^ Mexp M := (Mexp_spec hM).2
  have hNl : N < 2 ^ Mexp N := (Mexp_spec hN).2
  have hMN : M * N ≤ 2 ^ (Mexp M + Mexp N) := by
    rw [pow_add]; exact mul_le_mul hMl.le hNl.le hN0 (by positivity)
  have hbook := pow_book (μ := Mexp M) (ν := Mexp N) (by omega) hσ0 hσν hNl.le
  set Q : ℝ := (2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ σ with hQdef
  -- `pK² (2K+1) ≤ 3/K`
  have hcoef : pK ^ 2 * (2 * K + 1) ≤ 3 / K := by
    have : pK ^ 2 ≤ (1 / K) ^ 2 := pow_le_pow_left₀ hpK0 hpK1 2
    have hKpos : (0 : ℝ) < K := by linarith
    calc pK ^ 2 * (2 * K + 1) ≤ (1 / K) ^ 2 * (2 * K + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (1 / K) ^ 2 * (3 * K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 / K := by field_simp
  have h1 : E4' μ₀ μ₂ M N b H r ≤ 3 / K * SG := by
    refine hbound.trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef hSG0
  push_cast at hG
  have h2 : 3 / (K : ℝ) * SG ≤ 3 * (M * N / K) + 6 * ((μ₀ + 1) * (2 ^ (Mexp M - μ₀) * (N + 2 ^ μ₀))) := by
    have hKpos : (0 : ℝ) < K := by linarith
    have e : 3 / (K : ℝ) * (M * N + 2 ^ (Mexp M - μ₀) * (2 * K) * ((μ₀ + 1) * (N + 2 ^ μ₀))) =
        3 * (M * N / K) + 6 * ((μ₀ + 1) * (2 ^ (Mexp M - μ₀) * (N + 2 ^ μ₀))) := by
      field_simp; ring
    rw [← e]; exact mul_le_mul_of_nonneg_left hG (by positivity)
  have h3 : M * N / (K : ℝ) ≤ Q := by
    rw [hQdef, ← hKpow]; exact div_le_div_of_nonneg_right hMN (by linarith)
  have h4 : ((μ₀ : ℝ) + 1) * (2 ^ (Mexp M - μ₀) * (N + 2 ^ μ₀)) ≤ (μ₀ + 1) * (2 * Q) :=
    mul_le_mul_of_nonneg_left hbook (by positivity)
  have hQ0 : 0 ≤ Q := by positivity
  have h5 : (3 : ℝ) ≤ μ₀ + 1 := by have : (2 : ℝ) ≤ μ₀ := by exact_mod_cast hμ₀2
                                   linarith
  nlinarith

/-! ## Part 7 (W33c). Step 9: the assembly; Proposition `propA`; Lemma R0; Remark rem-choice -/

/-- `K_A = 2(1 + 4K₈)² + 20 + 40K₇₀` with `K₇₀ = 19`. -/
noncomputable def KA : ℝ := 2 * (1 + 4 * K8) ^ 2 + 20 + 40 * 19

/-- `K_B = 320 K₉` with the note's round value `K₉ = 38`. -/
def KB : ℝ := 320 * 38

theorem KA_le : KA ≤ 1060 := by
  unfold KA K8
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_two_gt_d9
  nlinarith

theorem KB_eq : KB = 12160 := by unfold KB; norm_num

/-- `|S₃ - S₄| ≤ 19(μ₀+1)2^{μ+ν-2ρ}` ((70*), `K₇₀ = 2·3 + 13 = 19`), in the set-up of `propA`. -/
theorem step70 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hμν : Mexp M ≤ Mexp N) {ρ ρ' : ℕ} (hρ : 1 ≤ ρ) (hH : 6 * ρ + 2 * ρ' ≤ Mexp M)
    {a b : ℤ → ℂ}
    (hV : VPair ((2 : ℝ) ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ')))⁻¹
      (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) a b) (r s : ℕ) :
    ‖S3 f (Mexp M - 2 * ρ - 2 * ρ') (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N r s -
        S4 f (Mexp M - 2 * ρ - 2 * ρ') (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N a
          (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ ≤
      19 * ((Mexp M - 2 * ρ - 2 * ρ' : ℕ) + 1) * ((2 : ℝ) ^ (Mexp M + Mexp N) / 2 ^ (2 * ρ)) := by
  have h6 := step6 hf (μ₁ := Mexp M - 2 * ρ) (M := M) (N := N) (by omega) hV r s
  have h7r := step7 hM hN (μ₀ := Mexp M - 2 * ρ - 2 * ρ') (μ₂ := Mexp M + 2 * ρ) (σ := 2 * ρ)
    (by omega) (by omega) (by omega) (by omega) hV r
  have h70 := step7 hM hN (μ₀ := Mexp M - 2 * ρ - 2 * ρ') (μ₂ := Mexp M + 2 * ρ) (σ := 2 * ρ)
    (by omega) (by omega) (by omega) (by omega) hV 0
  have h8 := step8 hM hN (μ₀ := Mexp M - 2 * ρ - 2 * ρ') (μ₂ := Mexp M + 2 * ρ) (σ := 2 * ρ)
    (by omega) (by omega) (by omega) (by omega) (by omega) hV r
  linarith

/-- The `C`-bookkeeping of Step 9: `(2(1+4K₈C)² + 20)Q + 760mQ ≤ K_A C² m Q` for `C ≥ 1`, `m ≥ 1`. -/
theorem first_term_le {C k m Q : ℝ} (hC1 : 1 ≤ C) (hk : 0 ≤ k) (hm : 1 ≤ m) (hQ : 0 ≤ Q) :
    (2 * (1 + 4 * k * C) ^ 2 + 20) * Q + 760 * m * Q ≤
      (2 * (1 + 4 * k) ^ 2 + 20 + 40 * 19) * C ^ 2 * m * Q := by
  have hc1 : 1 + 4 * k * C ≤ (1 + 4 * k) * C := by nlinarith
  have h0 : 0 ≤ 1 + 4 * k * C := by positivity
  have hc2 : (1 + 4 * k * C) ^ 2 ≤ (1 + 4 * k) ^ 2 * C ^ 2 := by
    calc (1 + 4 * k * C) ^ 2 ≤ ((1 + 4 * k) * C) ^ 2 := pow_le_pow_left₀ h0 hc1 2
      _ = _ := by ring
  have hC2 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
  have hA : 0 ≤ (1 + 4 * k) ^ 2 * C ^ 2 := by positivity
  have e1 : 2 * (1 + 4 * k * C) ^ 2 ≤ 2 * ((1 + 4 * k) ^ 2 * C ^ 2) * m := by nlinarith
  have e2 : (20 : ℝ) ≤ 20 * C ^ 2 * m := by nlinarith
  have e3 : 760 * m ≤ 760 * C ^ 2 * m := by nlinarith
  have key : 2 * (1 + 4 * k * C) ^ 2 + 20 + 760 * m ≤
      (2 * (1 + 4 * k) ^ 2 + 20 + 40 * 19) * C ^ 2 * m := by nlinarith
  have := mul_le_mul_of_nonneg_right key hQ
  linarith

/-- **Proposition 2.A*** (`P4a:propA`; uniform form of [MR15, (48)–(70)]). Set-up: `C ≥ 1`, `f`
unimodular with the carry property with constant `C`, real `1 ≤ M ≤ N`, `μ = Mexp M ≤ ν = Mexp N`
(`2^{μ-1} ≤ M < 2^μ`; `μ ≤ ν` is the part of (46) used), `|a_m|, |b_n| ≤ 1`, any `ϑ`; integers
`ρ, ρ'` with (48) `1 ≤ ρ`, `7ρ ≤ μ`, (59) `ρ' ≤ ρ`, (H) `6ρ + 2ρ' ≤ μ`; `R = 2^ρ`, `S = 2^{2ρ}`,
`μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`, `μ₀ = μ₁ - 2ρ'`, `H = 2^{μ₂-μ₀+2ρ}`, `α = 2^{μ₀-μ₂}`, and
`(A, B) = (Σ a_h e(h·), Σ b_h e(h·))` *any* Vaaler pair at `(α, H)` (`VPair`; one exists by
`exists_VPair`). Then
`|S_{II}(ϑ)|⁴ ≤ K_A C²(μ+ν) 2^{4μ+4ν-2ρ} + K_B C(μ+ν) 2^{4μ+4ν-2ρ'}
   + (40·2^{3μ+3ν}/(RS)) Σ_{1≤r<R} Σ_{1≤s<S} |S₄(r,s)|`,
with `K_A = 2(1+4K₈)² + 20 + 40·19 ≤ 1060` (`KA_le`) and `K_B = 320·38 = 12160` (`KB_eq`);
`2^{4μ+4ν-2ρ}` is written `2^{4μ+4ν}/2^{2ρ}`. Neither `γ` nor (7) is used.
Paper: MU26 Part P4a, Proposition `P4a:propA` (label `P4a:propA`), Steps 1–9.
Fully covered: no hypothesis beyond the set-up (Vaaler's theorem and Lemma `P1:L4` enter through
`vaalerCore_holds` and `l4Explicit_holds`, both proved). -/
theorem propA {C : ℝ} (hC1 : 1 ≤ C) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ)
    {ρ ρ' : ℕ} (h48 : 1 ≤ ρ ∧ 7 * ρ ≤ Mexp M) (h59 : ρ' ≤ ρ) (hH : 6 * ρ + 2 * ρ' ≤ Mexp M)
    {A B : ℤ → ℂ}
    (hV : VPair ((2 : ℝ) ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ')))⁻¹
      (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) A B) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤
      KA * C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
      KB * C * ((Mexp M + Mexp N : ℕ) : ℝ) *
        ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ')) +
      40 * (2 : ℝ) ^ (3 * Mexp M + 3 * Mexp N) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4 f (Mexp M - 2 * ρ - 2 * ρ') (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N A
            (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ := by
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  have hN : 1 ≤ N := le_trans hM hMN
  obtain ⟨hρ1, h7⟩ := h48
  have hμ1 : 1 ≤ μ := one_le_Mexp M
  -- (cons): `R ≤ N/2`, `2ρ < ν`
  have hρν : 2 * ρ < ν := by omega
  have hRN : ((2 ^ ρ : ℕ) : ℝ) ≤ N / 2 := by
    have h1 := (Mexp_spec hN).1
    have : (2 : ℝ) ^ ρ * 2 ≤ 2 ^ (ν - 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  have h4 := step4 hf hC hC1 hM hN ha hb ϑ hρν (by omega) hRN
  set S4' := fun r s => S4 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N A
    (2 ^ ((μ + 2 * ρ) - (μ - 2 * ρ - 2 * ρ') + 2 * ρ)) r s with hS4'
  set Q2 : ℝ := (2 : ℝ) ^ (μ + ν) with hQ2
  set Rr : ℝ := ((2 ^ ρ : ℕ) : ℝ) with hRr
  set Ss : ℝ := ((2 ^ (2 * ρ) : ℕ) : ℝ) with hSs
  have hRpos : 0 < Rr := by positivity
  have hSpos : 0 < Ss := by positivity
  set X : ℝ := 8 * 38 * C * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ')) +
    19 * ((μ + ν : ℕ) : ℝ) * (Q2 / Ss) with hXdef
  have hpt : ∀ r s, ‖S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤ ‖S4' r s‖ + X := by
    intro r s
    have h5 := step5 hf hC hC1 hM hN hμν hH (ρ := ρ) (ρ' := ρ') r s
    have h70 := step70 hf hM hN hμν hρ1 hH hV r s
    have e5 : (2 : ℝ) ^ (μ + ν - 2 * ρ') = (2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ') := by
      rw [pow_sub₀ _ (by norm_num) (by omega), div_eq_mul_inv]
    rw [e5] at h5
    have hK9 := K9_le
    have hK90 : 0 ≤ UstarLemma9.K9 := by unfold UstarLemma9.K9; have := Real.log_nonneg
                                           (show (1 : ℝ) ≤ 2 by norm_num); linarith
    have hP0 : (0 : ℝ) ≤ (2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ') := by positivity
    have hm2 : ((μ + 2 * ρ : ℕ) : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := by exact_mod_cast (by omega : μ + 2 * ρ ≤ μ + ν)
    have hm0 : ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ) + 1 ≤ ((μ + ν : ℕ) : ℝ) := by
      have : μ - 2 * ρ - 2 * ρ' + 1 ≤ μ + ν := by omega
      exact_mod_cast this
    have hSS : (2 : ℝ) ^ (2 * ρ) = Ss := by rw [hSs]; push_cast; rfl
    rw [hSS] at h70
    have hC0 : 0 ≤ C := by linarith
    have a1 : 8 * UstarLemma9.K9 * C * ((μ + 2 * ρ : ℕ) : ℝ) * ((2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ')) ≤
        8 * 38 * C * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (μ + ν) / 2 ^ (2 * ρ')) := by
      have : 8 * UstarLemma9.K9 * C * ((μ + 2 * ρ : ℕ) : ℝ) ≤ 8 * 38 * C * ((μ + ν : ℕ) : ℝ) := by
        have : 0 ≤ ((μ + 2 * ρ : ℕ) : ℝ) := Nat.cast_nonneg _
        have : UstarLemma9.K9 * ((μ + 2 * ρ : ℕ) : ℝ) ≤ 38 * ((μ + ν : ℕ) : ℝ) :=
          mul_le_mul hK9 hm2 this (by norm_num)
        nlinarith
      exact mul_le_mul_of_nonneg_right this hP0
    have a2 : 19 * (((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ) + 1) * (Q2 / Ss) ≤
        19 * ((μ + ν : ℕ) : ℝ) * (Q2 / Ss) := by
      have : (0 : ℝ) ≤ Q2 / Ss := by positivity
      nlinarith
    have tri : ‖S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤ ‖S4' r s‖ +
        ‖S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ +
        ‖S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s‖ := by
      have := norm_sub_le (S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s -
        S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s)
        (-(S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s))
      have e : S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s = S4' r s +
          (S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s -
            S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s) +
          (S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s) := by ring
      calc _ = ‖S4' r s + (S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s -
            S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s) +
          (S3 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N r s - S4' r s)‖ := by rw [← e]
        _ ≤ _ := norm_add₃_le
    simp only [hS4'] at tri ⊢
    rw [hXdef]
    linarith
  -- sum over `(r, s)`
  have hsum : ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤
      ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), ‖S4' r s‖ + Rr * Ss * X := by
    have hC0' : 0 ≤ C := by linarith
    have hX0 : 0 ≤ X := by rw [hXdef]; positivity
    calc _ ≤ ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), (‖S4' r s‖ + X) :=
          sum_le_sum (fun r _ => sum_le_sum (fun s _ => hpt r s))
      _ = ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), ‖S4' r s‖ +
          ((2 ^ ρ - 1 : ℕ) : ℝ) * (((2 ^ (2 * ρ) - 1 : ℕ) : ℝ) * X) := by
          simp only [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ _ := by
          have e1 : ((2 ^ ρ - 1 : ℕ) : ℝ) ≤ Rr := by rw [hRr]; exact_mod_cast Nat.sub_le _ _
          have e2 : ((2 ^ (2 * ρ) - 1 : ℕ) : ℝ) ≤ Ss := by rw [hSs]; exact_mod_cast Nat.sub_le _ _
          have : ((2 ^ ρ - 1 : ℕ) : ℝ) * (((2 ^ (2 * ρ) - 1 : ℕ) : ℝ) * X) ≤ Rr * (Ss * X) :=
            mul_le_mul e1 (mul_le_mul_of_nonneg_right e2 hX0) (by positivity) hRpos.le
          linarith
  -- the outer factor
  have hMl : M < 2 ^ μ := (Mexp_spec hM).2
  have hNl : N < 2 ^ ν := (Mexp_spec hN).2
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hMN3 : M ^ 3 * N ^ 3 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) := by
    rw [pow_add, mul_comm 3 μ, mul_comm 3 ν, pow_mul, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ hM0 hMl.le 3) (pow_le_pow_left₀ hN0 hNl.le 3)
      (by positivity) (by positivity)
  have hRS : ((2 ^ ρ : ℕ) : ℝ) * ((2 ^ (2 * ρ) : ℕ) : ℝ) = (2 : ℝ) ^ ρ * 2 ^ (2 * ρ) := by push_cast; ring
  set T4 := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), ‖S4' r s‖ with hT4
  have hT40 : 0 ≤ T4 := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
  have hC0'' : 0 ≤ C := by linarith
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hout : 40 * M ^ 3 * N ^ 3 / (Rr * Ss) * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S2' f (μ - 2 * ρ) (μ + 2 * ρ) M N r s‖ ≤
      40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * T4 +
        40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * X := by
    rw [← hRS]
    have hc : 0 ≤ 40 * M ^ 3 * N ^ 3 / (Rr * Ss) := by positivity
    refine (mul_le_mul_of_nonneg_left hsum hc).trans ?_
    have e : 40 * M ^ 3 * N ^ 3 / (Rr * Ss) * (T4 + Rr * Ss * X) =
        40 * M ^ 3 * N ^ 3 / (Rr * Ss) * T4 + 40 * (M ^ 3 * N ^ 3) * X := by
      field_simp
    rw [e]
    have b1 : 40 * M ^ 3 * N ^ 3 / (Rr * Ss) * T4 ≤
        40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / (Rr * Ss) * T4 := by
      apply mul_le_mul_of_nonneg_right _ hT40
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    have b2 : 40 * (M ^ 3 * N ^ 3) * X ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * X := by
      apply mul_le_mul_of_nonneg_right _ hX0; nlinarith
    linarith
  -- the error terms
  have hQ4 : (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ (μ + ν) = 2 ^ (4 * μ + 4 * ν) := by
    rw [← pow_add]; congr 1; ring
  have hSS : Ss = (2 : ℝ) ^ (2 * ρ) := by rw [hSs]; push_cast; rfl
  have hXterm : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * X =
      KB * C * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) +
        760 * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) := by
    rw [hXdef, hQ2, hSS, ← hQ4, KB]; field_simp; ring
  -- `C`-bookkeeping of the first term
  have hK8 : 0 ≤ K8 := by unfold K8; have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
  have hmn : (1 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ μ + ν)
  have hP4 : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ) := by positivity
  have hfirst : (2 * (1 + 4 * K8 * C) ^ 2 + 20) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) +
      760 * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤
      KA * C ^ 2 * ((μ + ν : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) := by
    have := first_term_le hC1 hK8 hmn hP4
    unfold KA; linarith
  rw [hRr, hSs] at hout
  linarith

/-- `propA` with the numerical constants: `K_A ≤ 1060`, `K_B = 12160`. -/
theorem propA_num {C : ℝ} (hC1 : 1 ≤ C) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ)
    {ρ ρ' : ℕ} (h48 : 1 ≤ ρ ∧ 7 * ρ ≤ Mexp M) (h59 : ρ' ≤ ρ) (hH : 6 * ρ + 2 * ρ' ≤ Mexp M)
    {A B : ℤ → ℂ}
    (hV : VPair ((2 : ℝ) ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ')))⁻¹
      (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) A B) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤
      1060 * C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) +
      12160 * C * ((Mexp M + Mexp N : ℕ) : ℝ) *
        ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ')) +
      40 * (2 : ℝ) ^ (3 * Mexp M + 3 * Mexp N) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) *
        ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4 f (Mexp M - 2 * ρ - 2 * ρ') (Mexp M - 2 * ρ) (Mexp M + 2 * ρ) M N A
            (2 ^ ((Mexp M + 2 * ρ) - (Mexp M - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ := by
  have h := propA hC1 hf hC hM hMN hμν ha hb ϑ h48 h59 hH hV
  rw [KB_eq] at h
  have hP : 0 ≤ C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) *
      ((2 : ℝ) ^ (4 * Mexp M + 4 * Mexp N) / 2 ^ (2 * ρ)) := by positivity
  have := KA_le
  nlinarith

/-- **Remark `P4a:rem-choice`**: for `μ ≥ 15`, `ρ = ⌊μ/15⌋` and any `ρ'` with `10ρ' ≤ ρ`, the
hypotheses (48), (59), (H) of `propA` hold. Paper: MU26 Part P4a, Remark `P4a:rem-choice`. -/
theorem rem_choice {μ ρ ρ' : ℕ} (hμ : 15 ≤ μ) (hρ : ρ = μ / 15) (hρ' : 10 * ρ' ≤ ρ) :
    (1 ≤ ρ ∧ 7 * ρ ≤ μ) ∧ ρ' ≤ ρ ∧ 6 * ρ + 2 * ρ' ≤ μ := by
  subst hρ; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- **Remark `P4a:rem-choice`**, uniform part: for every `f ∈ 𝓕` (unimodular with (7) for some
`c ≥ 0`), the choice `ρ' = max(0, ⌊γ(2ρ)/10⌋) = ⌊γ(2ρ)/10⌋₊` (repair M1b) has `10ρ' ≤ ρ` by (26),
so (48), (59), (H) hold with `ρ = ⌊μ/15⌋` for every `μ ≥ 15`. -/
theorem rem_choice_gamma {γ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ c f) {μ : ℕ} (hμ : 15 ≤ μ) :
    (1 ≤ μ / 15 ∧ 7 * (μ / 15) ≤ μ) ∧ ⌊γ (2 * ((μ / 15 : ℕ) : ℝ)) / 10⌋₊ ≤ μ / 15 ∧
      6 * (μ / 15) + 2 * ⌊γ (2 * ((μ / 15 : ℕ) : ℝ)) / 10⌋₊ ≤ μ := by
  have h := UstarLemma9.rho'_le_of_InF hc hf hF (μ / 15)
  exact rem_choice hμ rfl h

/-- **Lemma `P4a:R0`** (small `μ`): if `μ = Mexp M ≤ 14` and `K_II ≥ 1`, the bound (47*) holds,
in the exact form of `UstarPrimes.HypHII`. Uses only (26) at `λ = 0` (`γ(0) ≤ 0`) and the trivial
bound `|S_{II}| ≤ MN < 2^{μ+ν}`. Paper: MU26 Part P4a, Lemma `P4a:R0`. Fully covered. -/
theorem R0 {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ 10 f) {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμ14 : Mexp M ≤ 14)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {KII : ℝ} (hK : 1 ≤ KII) :
    ‖SII f M N a b ϑ‖ ≤ KII * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  have hN : 1 ≤ N := le_trans hM hMN
  have h0 : Mexp M / 15 = 0 := by omega
  have hγ0 : γ 0 ≤ 0 := by have := gamma_le_half (by norm_num) hf hF 0; simpa using this
  rw [h0]; simp only [Nat.cast_zero, mul_zero]
  have hMl : M < 2 ^ Mexp M := (Mexp_spec hM).2
  have hNl : N < 2 ^ Mexp N := (Mexp_spec hN).2
  -- trivial bound
  have htriv : ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ (Mexp M + Mexp N) := by
    unfold SII
    have : ‖∑ m ∈ dyad M, ∑ n ∈ dyad N, a m * b n * f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
        ∑ m ∈ dyad M, ∑ n ∈ dyad N, (1 : ℝ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
      refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
      rw [norm_mul, norm_mul, norm_mul, hf, norm_ee, mul_one, mul_one]
      exact mul_le_one₀ (ha m) (norm_nonneg _) (hb n)
    refine this.trans ?_
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [pow_add]
    exact mul_le_mul ((card_dyad_le hM).trans hMl.le) ((card_dyad_le hN).trans hNl.le)
      (by positivity) (by positivity)
  refine htriv.trans ?_
  have hmn : (1 : ℝ) ≤ ((Mexp M + Mexp N : ℕ) : ℝ) := by
    have := one_le_Mexp M; exact_mod_cast (by omega : 1 ≤ Mexp M + Mexp N)
  have h1 : (1 : ℝ) ≤ ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow hmn (by norm_num)
  have h2 : (1 : ℝ) ≤ Real.sqrt C := by rw [Real.one_le_sqrt]; exact hC1
  have h3 : (2 : ℝ) ^ (Mexp M + Mexp N) ≤
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ 0 / 20) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h4 : 1 ≤ KII * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    have := mul_le_mul hK h2 (by norm_num) (by linarith)
    nlinarith
  have h5 : (0 : ℝ) ≤ (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ 0 / 20) := by positivity
  nlinarith

end DigitSums.UstarTypeIIa

#print axioms DigitSums.UstarTypeIIa.l4Explicit_holds
#print axioms DigitSums.UstarTypeIIa.vaalerCore_holds
#print axioms DigitSums.UstarTypeIIa.vdc_dyad
#print axioms DigitSums.UstarTypeIIa.step1
#print axioms DigitSums.UstarTypeIIa.step2_trunc
#print axioms DigitSums.UstarTypeIIa.step2
#print axioms DigitSums.UstarTypeIIa.step3_one
#print axioms DigitSums.UstarTypeIIa.step3
#print axioms DigitSums.UstarTypeIIa.step4
#print axioms DigitSums.UstarTypeIIa.gg_rdig_shift
#print axioms DigitSums.UstarTypeIIa.chi_detect
#print axioms DigitSums.UstarTypeIIa.Frs_eq
#print axioms DigitSums.UstarTypeIIa.Gt_rdig_eq
#print axioms DigitSums.UstarTypeIIa.step5
#print axioms DigitSums.UstarTypeIIa.exists_VPair
#print axioms DigitSums.UstarTypeIIa.step6
#print axioms DigitSums.UstarTypeIIa.sum_ee_orth
#print axioms DigitSums.UstarTypeIIa.sumU_Avl
#print axioms DigitSums.UstarTypeIIa.sum_Gs_le
#print axioms DigitSums.UstarTypeIIa.step7
#print axioms DigitSums.UstarTypeIIa.step8
#print axioms DigitSums.UstarTypeIIa.step70
#print axioms DigitSums.UstarTypeIIa.KA_le
#print axioms DigitSums.UstarTypeIIa.KB_eq
#print axioms DigitSums.UstarTypeIIa.first_term_le
#print axioms DigitSums.UstarTypeIIa.propA
#print axioms DigitSums.UstarTypeIIa.propA_num
#print axioms DigitSums.UstarTypeIIa.rem_choice
#print axioms DigitSums.UstarTypeIIa.rem_choice_gamma
#print axioms DigitSums.UstarTypeIIa.R0
