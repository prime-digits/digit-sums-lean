import Mathlib

/-!
# D11 (level 1/2 paper): the elementary counting core of §§2–5

Paper: `papers/D11-level-half/level_half.tex` (work package W1b). Everything here is a finite
counting statement, proved for every base `g` (composite allowed), in the form "explicit count
`≤` explicit expression". The asymptotic bookkeeping (`X^{cδ}` exponents, `≪`) is not formalized;
each docstring says which inequality of the paper the theorem is and what is left.

Core tools:
* `card_le_of_diam` (spread lemma), `card_nearInt_le` (monotone step / integer-crossing count),
  `card_filter_comp_le` (multiplicity transfer), `card_pairs_le` (union bound over pairs).

Paper statements:
* Prop. `prop:coupled_j2`: `coupled_j2_k1_count`, `coupled_j2_interval_length`,
  `coupled_j2_mprime_sum`; the assembly with the `k₂` count is `card_pairs_le`, with the `k₂` count
  (Prop. `prop:k2_universal`) as hypothesis.
* Prop. `prop:coupled_j3`: `coupled_j3_C1C3_count`, `coupled_j3_window_separated`,
  `coupled_j3_gcd_bookkeeping`.
* §5.1 carry-bad count over `U = q k_i`: `carry_bad_count`; the error witness
  `carry_bad_count_lower`, `carry_bad_count_exceeds`; top boundary `top_boundary_count`;
  eq. `eq:carry_total`: `carry_total`.
* Lemma `lem:diag_g0`: `diag_gcd_pairs_card`, `diag_sum_g0`, `diag_g0_diagonal`,
  `offdiag_congruent_pairs`, `offdiag_term`, `offdiag_tail_sum`; §2 truncation:
  `smooth_truncation_count`.
* Prop. `prop:k2_universal`, the monotone bullet of eq. `eq:k2_bound`: `k2_monotone_count`.

No exponential-sum input is used: every theorem here is elementary. The Erdős–Turán steps of the
paper (Lemmas `quadA`–`quadC`, the first bullet of `k2_universal`, the overflow density) are not in
this file.
-/

namespace DigitSums
namespace D11

open Finset

/-- **Spread lemma.** A finite set of integers, all congruent modulo `P > 0`, whose differences are
at most `D`, has at most `D / P + 1` elements. -/
theorem card_le_of_diam (S : Finset ℤ) (P : ℤ) (hP : 0 < P) (D : ℝ) (hD : 0 ≤ D)
    (hcong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [ZMOD P])
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ D) :
    (S.card : ℝ) ≤ D / P + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  set m := S.min' hne
  have hm : m ∈ S := S.min'_mem hne
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  set B : ℤ := ⌊D / P⌋
  have hB0 : 0 ≤ B := Int.floor_nonneg.mpr (div_nonneg hD hPr.le)
  have hdvd : ∀ x ∈ S, P ∣ x - m := fun x hx => (hcong m hm x hx).dvd
  have hmap : ∀ x ∈ S, (x - m) / P ∈ Finset.Icc (0:ℤ) B := by
    intro x hx
    obtain ⟨c, hc⟩ := hdvd x hx
    have hxm : m ≤ x := S.min'_le x hx
    have hcq : (x - m) / P = c := by rw [hc]; exact Int.mul_ediv_cancel_left c hP.ne'
    rw [hcq, Finset.mem_Icc]
    constructor
    · by_contra h; rw [not_le] at h; nlinarith
    · apply Int.le_floor.mpr
      rw [le_div_iff₀ hPr]
      have := hdiam x hx m hm
      rw [hc] at this; push_cast at this; linarith
  have hinj : Set.InjOn (fun x => (x - m) / P) (S : Set ℤ) := by
    intro x hx y hy hxy
    simp only at hxy
    have h1 := Int.ediv_mul_cancel (hdvd x hx)
    have h2 := Int.ediv_mul_cancel (hdvd y hy)
    rw [hxy] at h1; linarith
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Int.card_Icc] at hc
  have : ((B + 1 - 0).toNat : ℝ) = (B : ℝ) + 1 := by
    rw [sub_zero]; have : (0:ℤ) ≤ B + 1 := by omega
    exact_mod_cast Int.toNat_of_nonneg this
  have hBle : (B : ℝ) ≤ D / P := Int.floor_le _
  calc (S.card : ℝ) ≤ ((B + 1 - 0).toNat : ℝ) := by exact_mod_cast hc
    _ ≤ D / P + 1 := by rw [this]; linarith

/-- `nearInt w y`: the real `y` is within `w` of an integer, i.e. `‖y‖ ≤ w`. -/
def nearInt (w y : ℝ) : Prop := ∃ n : ℤ, |y - n| ≤ w

open scoped Classical in
/-- **Monotone step count** (the "integer crossings" count used throughout §§3–5).
Let `S` be a finite set of integers of diameter at most `ℓ`, and `θ > 0`. The number of `t ∈ S` with
`‖x₀ + t θ‖ ≤ w` is at most `(ℓ θ + 2 w + 1) (2 w / θ + 1)`: at most `ℓ θ + 2 w + 1` integers are
crossed, each capturing at most `2 w / θ + 1` values of `t`. -/
theorem card_nearInt_le (S : Finset ℤ) (ℓ θ w x₀ : ℝ) (hθ : 0 < θ) (hw : 0 ≤ w) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ) :
    ((S.filter (fun t : ℤ => nearInt w (x₀ + t * θ))).card : ℝ) ≤
      (ℓ * θ + 2 * w + 1) * (2 * w / θ + 1) := by
  classical
  set Bad := S.filter (fun t : ℤ => nearInt w (x₀ + t * θ))
  let f : ℤ → ℤ := fun t => if h : nearInt w (x₀ + t * θ) then h.choose else 0
  have hf : ∀ t ∈ Bad, |x₀ + t * θ - f t| ≤ w := by
    intro t ht
    have h : nearInt w (x₀ + t * θ) := (Finset.mem_filter.mp ht).2
    simp only [f, h, ↓reduceDIte]; exact h.choose_spec
  have hfib : ∀ b ∈ Bad.image f, ((Bad.filter (fun t => f t = b)).card : ℝ) ≤ 2 * w / θ + 1 := by
    intro b _
    have := card_le_of_diam (Bad.filter (fun t => f t = b)) 1 one_pos (2 * w / θ)
      (by positivity) (fun x _ y _ => Int.modEq_one) ?_
    · simpa using this
    intro x hx y hy
    obtain ⟨hxB, hxb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyB, hyb⟩ := Finset.mem_filter.mp hy
    have h1 := hf x hxB; have h2 := hf y hyB
    rw [hxb] at h1; rw [hyb] at h2
    rw [le_div_iff₀ hθ]; push_cast
    have := abs_le.mp h1; have := abs_le.mp h2
    linarith
  have himg : ((Bad.image f).card : ℝ) ≤ ℓ * θ + 2 * w + 1 := by
    rcases Bad.eq_empty_or_nonempty with h | h
    · rw [h]; simp; positivity
    have := card_le_of_diam (Bad.image f) 1 one_pos (ℓ * θ + 2 * w) (by positivity)
      (fun x _ y _ => Int.modEq_one) ?_
    · simpa using this
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have h1 := abs_le.mp (hf x hx); have h2 := abs_le.mp (hf y hy)
    have hxy := hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    push_cast at hxy ⊢
    have : ((x:ℝ) - y) * θ ≤ ℓ * θ := mul_le_mul_of_nonneg_right hxy hθ.le
    nlinarith
  rw [Finset.card_eq_sum_card_image f Bad]
  push_cast
  calc ∑ b ∈ Bad.image f, ((Bad.filter (fun t => f t = b)).card : ℝ)
      ≤ ∑ _b ∈ Bad.image f, (2 * w / θ + 1) := Finset.sum_le_sum hfib
    _ = (Bad.image f).card * (2 * w / θ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ℓ * θ + 2 * w + 1) * (2 * w / θ + 1) :=
        mul_le_mul_of_nonneg_right himg (by positivity)

/-- `‖y / M‖ ≤ E / M` written without division: `|y - n M| ≤ E` for some integer `n`. -/
theorem nearInt_div_iff (y M E : ℝ) (hM : 0 < M) :
    nearInt (E / M) (y / M) ↔ ∃ n : ℤ, |y - n * M| ≤ E := by
  unfold nearInt
  refine exists_congr fun n => ?_
  have : y / M - n = (y - n * M) / M := by field_simp
  rw [this, abs_div, abs_of_pos hM, div_le_div_iff_of_pos_right hM]

/-! ## §4, Proposition `prop:coupled_j2`: the per-modulus count in `k₁'` -/

open scoped Classical in
/-- **Divisibility count** (the core of the replacement proof of Proposition `prop:coupled_j2`).
Let `a > 0`, `G > 0`, `P > 0`, `E > 0` be integers and `S` a finite set of integers of diameter
at most `ℓ`. The number of `k ∈ S` for which there is an integer `c` with `P ∣ c` and
`|a k - c G| ≤ E` is at most `(ℓ a / (P G) + 2 E / (P G) + 1) (2 E / a + 1)`.

In the paper: `a k = K₂ ξ₁ = K₂ q k₁` (or `S S₁ m' q k₁'` after the substitution `k₁ = S₁ k₁'`),
`G = g^{b₂}`, `P = p^{e_p t}`, `E = g^{b₂ - W}`; `c = c₁`. -/
theorem card_divisible_near_le (S : Finset ℤ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ)
    (a G P E : ℤ) (ha : 0 < a) (hG : 0 < G) (hP : 0 < P) (hE : 0 ≤ E) :
    ((S.filter (fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E)).card : ℝ) ≤
      (ℓ * a / (P * G) + 2 * E / (P * G) + 1) * (2 * E / a + 1) := by
  have hPG : (0 : ℝ) < (P : ℝ) * G := by positivity
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hEr : (0 : ℝ) ≤ E := by exact_mod_cast hE
  have hsub : S.filter (fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E) ⊆
      S.filter (fun t : ℤ => nearInt (E / (P * G)) (0 + t * (a / (P * G)))) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    obtain ⟨c, ⟨n, rfl⟩, hc⟩ := hk.2
    have : (0 : ℝ) + k * (a / (P * G)) = (a * k : ℝ) / (P * G) := by ring
    rw [this, nearInt_div_iff _ _ _ hPG]
    refine ⟨n, ?_⟩
    have : ((a * k - P * n * G : ℤ) : ℝ) = (a * k : ℝ) - n * (P * G) := by push_cast; ring
    rw [← this]; exact_mod_cast hc
  have h := card_nearInt_le S ℓ (a / (P * G)) (E / (P * G)) 0 (by positivity) (by positivity) hℓ hS
  have e1 : ℓ * (a / (P * G)) + 2 * (E / (P * G)) + 1 = ℓ * a / (P * G) + 2 * E / (P * G) + 1 := by
    ring
  have e2 : 2 * ((E : ℝ) / (P * G)) / ((a : ℝ) / (P * G)) + 1 = 2 * (E : ℝ) / a + 1 := by
    field_simp
  rw [e1, e2] at h
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) h

open scoped Classical in
/-- **Proposition `prop:coupled_j2`, the count of bad `k₁'` in the paper's form.**
Paper: D11 §4, Proposition \ref{prop:coupled_j2} (label `prop:coupled_j2`), the display
`(1 + X^{-90δ}) (32 K ε' / (S₁ M₂) + 4 ε' / (m' q))`.

For `k` in `[1, N]`, if `2 E ≤ P G` then the number of `k` with `|a k - c G| ≤ E` for some `c`
divisible by `P` is at most `(1 + a / (2E)) (2 E N / (P G) + 4 E / a)`. With `a = S S₁ m' q`,
`G = g^{b₂}`, `P = p^{e_p t}`, `E = g^{b₂-W}`, `N = 16 K / S₁` this is the paper's display
(`ε' = E / (S S₁)`, `M₂ = P G / (S S₁)`), and `a / (2E) ≤ X^{-90δ}` is the paper's interval-length
bound (see `coupled_j2_interval_length`). Covered: the elementary count, for every base `g`.
Not covered: nothing is asymptotic here; the `X^{-90δ}` comes from `coupled_j2_interval_length`. -/
theorem coupled_j2_k1_count (N : ℕ) (a G P E : ℤ) (ha : 0 < a) (hG : 0 < G) (hP : 0 < P)
    (hE : 0 < E) (h2E : 2 * E ≤ P * G) :
    (((Finset.Icc (1 : ℤ) N).filter
        (fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E)).card : ℝ) ≤
      (1 + a / (2 * E)) * (2 * E * N / (P * G) + 4 * E / a) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  have hPG : (0 : ℝ) < (P : ℝ) * G := by positivity
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := card_divisible_near_le (Finset.Icc (1 : ℤ) N) ((N : ℝ) - 1) (by linarith)
    (fun x hx y hy => by
      rw [Finset.mem_Icc] at hx hy; push_cast
      have : (x : ℝ) ≤ N := by exact_mod_cast hx.2
      have : (1 : ℝ) ≤ y := by exact_mod_cast hy.1
      linarith) a G P E ha hG hP hE.le
  refine le_trans h ?_
  have h2Er : 2 * (E : ℝ) ≤ P * G := by exact_mod_cast h2E
  have key1 : ((N : ℝ) - 1) * a / (P * G) + 2 * E / (P * G) + 1 ≤ N * a / (P * G) + 2 := by
    have : 2 * (E : ℝ) / (P * G) ≤ 1 := by rw [div_le_one hPG]; exact h2Er
    have : ((N : ℝ) - 1) * a / (P * G) ≤ N * a / (P * G) := by
      apply div_le_div_of_nonneg_right _ hPG.le; nlinarith
    linarith
  have key2 : (1 + (a : ℝ) / (2 * E)) * (2 * E * N / (P * G) + 4 * E / a) =
      (N * (a : ℝ) / (P * G) + 2) * (2 * E / a + 1) := by
    field_simp; ring
  rw [key2]
  exact mul_le_mul_of_nonneg_right key1 (by positivity)

/-- **The interval-length bound in Proposition `prop:coupled_j2`.** Paper: "this length is at least
`K g^{-3W} / (8 S₁)`". If `g^{b₂} ≥ Q K`, `S m' = K₂ ≤ g^{2W}` and `q ≤ 16 Q`, then
`2 ε' / (m' q) = 2 g^{b₂-W} / (S S₁ m' q) ≥ K g^{-3W} / (8 S₁)`. Here `gW = g^W`, `gb = g^{b₂}`. -/
theorem coupled_j2_interval_length (gW gb Q K S S₁ m' q : ℝ) (hgW : 0 < gW)
    (hK : 0 < K) (hS : 0 < S) (hS₁ : 0 < S₁) (hm : 0 < m') (hq : 0 < q)
    (hgb : Q * K ≤ gb) (hK₂ : S * m' ≤ gW ^ 2) (hqQ : q ≤ 16 * Q) :
    K / (gW ^ 3 * (8 * S₁)) ≤ 2 * (gb / gW) / (S * S₁ * m' * q) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : S * m' * q ≤ gW ^ 2 * (16 * Q) :=
    mul_le_mul hK₂ hqQ hq.le (by positivity)
  have h2 : K * (S * S₁ * m' * q) ≤ K * S₁ * (gW ^ 2 * (16 * Q)) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ K * S₁)
    nlinarith
  have h3 : K * S₁ * (gW ^ 2 * (16 * Q)) ≤ 2 * (gb / gW) * (gW ^ 3 * (8 * S₁)) := by
    have : 2 * (gb / gW) * (gW ^ 3 * (8 * S₁)) = 16 * S₁ * gW ^ 2 * gb := by
      field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hgb (by positivity : (0:ℝ) ≤ 16 * S₁ * gW ^ 2)
    nlinarith
  linarith

/-! ## §5.1, the carry-bad count over `U = q k_i` -/

open scoped Classical in
/-- **Residue count.** Let `h = d h'`, `G = d P` with `d, P > 0` and `h'` coprime to `P`. A set of
residues `r ∈ [0, P)` with `‖h r / G‖ ≤ Δ` for each has at most `2 Δ P + 1` elements. -/
theorem card_residues_nearInt_le (R : Finset ℤ) (h G d h' P : ℤ) (hd : 0 < d) (hP : 0 < P)
    (hh : h = d * h') (hG : G = d * P) (hcop : IsCoprime h' P) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hR : ∀ r ∈ R, 0 ≤ r ∧ r < P) (hbad : ∀ r ∈ R, nearInt Δ ((h * r : ℤ) / (G : ℝ))) :
    (R.card : ℝ) ≤ 2 * Δ * P + 1 := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  -- the centred representative `h' r - n P`, `|h' r - n P| ≤ Δ P`
  let n : ℤ → ℤ := fun r => if hr : nearInt Δ ((h * r : ℤ) / (G : ℝ)) then hr.choose else 0
  have hn : ∀ r ∈ R, |((h' * r - n r * P : ℤ) : ℝ)| ≤ Δ * P := by
    intro r hr
    have hb := hbad r hr
    have hs : |((h * r : ℤ) : ℝ) / G - n r| ≤ Δ := by
      simp only [n, hb, ↓reduceDIte]; exact hb.choose_spec
    have : ((h * r : ℤ) : ℝ) / G - n r = ((h' * r - n r * P : ℤ) : ℝ) / P := by
      rw [hh, hG]; push_cast; field_simp
    rw [this, abs_div, abs_of_pos hPr, div_le_iff₀ hPr] at hs
    exact hs
  let c : ℤ → ℤ := fun r => h' * r - n r * P
  have hinj : Set.InjOn c (R : Set ℤ) := by
    intro x hx y hy hxy
    simp only [c] at hxy
    have hdv : P ∣ h' * (x - y) := ⟨n x - n y, by linarith⟩
    have hPxy : P ∣ x - y := hcop.symm.dvd_of_dvd_mul_left hdv
    have hx' := hR x hx; have hy' := hR y hy
    have : x - y = 0 := Int.eq_zero_of_abs_lt_dvd hPxy (by rw [abs_lt]; constructor <;> omega)
    omega
  have hcard := card_le_of_diam (R.image c) 1 one_pos (2 * Δ * P) (by positivity)
    (fun _ _ _ _ => Int.modEq_one) (by
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have h1 := abs_le.mp (hn x hx); have h2 := abs_le.mp (hn y hy)
      simp only [c] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      linarith)
  rw [Finset.card_image_of_injOn hinj] at hcard
  simpa using hcard

open scoped Classical in
/-- **Carry-bad count over `U`** (§5.1, item 2, as rewritten after referee B: "count over the whole
tuple through `U := ξ_i = q k_i`").
Paper: D11 §5.1, item 2 (the sentence "the condition is `‖h U / g^{b_j'}‖ ≤ X^{-9.80δ}`, a
condition on `U` modulo `g^{b_j'} / gcd(h, g^{b_j'})` ...").

Let `h = d h'`, `G = d P` (`d, P > 0`, `h'` coprime to `P`; e.g. `d = gcd(h, G)`), `Δ ≥ 0`, and `S` a
finite set of integers of diameter at most `ℓ`. Then
`#{U ∈ S : ‖h U / G‖ ≤ Δ} ≤ (ℓ / P + 1)(2 Δ P + 1)`.
As a proportion of an interval of length `N ≥ ℓ` this is `≤ (1 + P/N)(2Δ + 1/P)`: the correct
form of the paper's "proportion of bad `U` is `≤ 3 X^{-9.80δ}`" is `2Δ + 1/P` up to the factor
`1 + P/N`; the `1/P` term cannot be dropped (see `carry_bad_count_lower`). -/
theorem carry_bad_count (S : Finset ℤ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ)
    (h G d h' P : ℤ) (hd : 0 < d) (hP : 0 < P)
    (hh : h = d * h') (hG : G = d * P) (hcop : IsCoprime h' P) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ((S.filter (fun U : ℤ => nearInt Δ ((h * U : ℤ) / (G : ℝ)))).card : ℝ) ≤
      (ℓ / P + 1) * (2 * Δ * P + 1) := by
  set Bad := S.filter (fun U : ℤ => nearInt Δ ((h * U : ℤ) / (G : ℝ)))
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  -- periodicity: the condition only depends on `U mod P`
  have hper : ∀ U : ℤ, nearInt Δ ((h * U : ℤ) / (G : ℝ)) →
      nearInt Δ ((h * (U % P) : ℤ) / (G : ℝ)) := by
    intro U ⟨m, hm⟩
    refine ⟨m - h' * (U / P), ?_⟩
    have hU : U % P = U - P * (U / P) := by rw [Int.emod_def]
    have : ((h * (U % P) : ℤ) : ℝ) / G - ((m - h' * (U / P) : ℤ) : ℝ) =
        ((h * U : ℤ) : ℝ) / G - m := by
      rw [hU, hh, hG]; push_cast; field_simp; ring
    rw [this]; exact hm
  have hfib : ∀ b ∈ Bad.image (· % P), ((Bad.filter (fun U => U % P = b)).card : ℝ) ≤ ℓ / P + 1 := by
    intro b _
    exact card_le_of_diam _ P hP ℓ hℓ
      (fun x hx y hy => by
        have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2
        unfold Int.ModEq; omega)
      (fun x hx y hy => hS x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1 y
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
  have himg : ((Bad.image (· % P)).card : ℝ) ≤ 2 * Δ * P + 1 :=
    card_residues_nearInt_le _ h G d h' P hd hP hh hG hcop Δ hΔ
      (fun r hr => by
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP⟩)
      (fun r hr => by
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hr
        exact hper U (Finset.mem_filter.mp hU).2)
  rw [Finset.card_eq_sum_card_image (· % P) Bad]
  push_cast
  calc ∑ b ∈ Bad.image (· % P), ((Bad.filter (fun U => U % P = b)).card : ℝ)
      ≤ ∑ _b ∈ Bad.image (· % P), (ℓ / P + 1) := Finset.sum_le_sum hfib
    _ = (Bad.image (· % P)).card * (ℓ / P + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Δ * P + 1) * (ℓ / P + 1) := mul_le_mul_of_nonneg_right himg (by positivity)
    _ = (ℓ / P + 1) * (2 * Δ * P + 1) := by ring

open scoped Classical in
/-- **The `1/P` term is real.** Every multiple of `P` is carry-bad, for every `Δ ≥ 0`:
with `h = d h'`, `G = d P`, the number of `U ∈ [1, N]` with `‖h U / G‖ ≤ Δ` is at least `⌊N / P⌋`. -/
theorem carry_bad_count_lower (N : ℕ) (h G d h' P : ℤ) (hd : 0 < d) (hP : 0 < P)
    (hh : h = d * h') (hG : G = d * P) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    ((N : ℤ) / P : ℤ) ≤ (((Finset.Icc (1 : ℤ) N).filter
        (fun U : ℤ => nearInt Δ ((h * U : ℤ) / (G : ℝ)))).card : ℤ) := by
  have hsub : (Finset.Icc (1 : ℤ) ((N : ℤ) / P)).image (fun i => P * i) ⊆
      (Finset.Icc (1 : ℤ) N).filter (fun U : ℤ => nearInt Δ ((h * U : ℤ) / (G : ℝ))) := by
    intro U hU
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hU
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by nlinarith, ?_⟩, ⟨h' * i, ?_⟩⟩
    · have := Int.mul_ediv_add_emod (N : ℤ) P
      have := Int.emod_nonneg (N : ℤ) hP.ne'
      nlinarith
    · have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
      have : ((h * (P * i) : ℤ) : ℝ) / (G : ℝ) - ((h' * i : ℤ) : ℝ) = 0 := by
        rw [hh, hG]; push_cast; field_simp; ring
      rw [this, abs_zero]; exact hΔ
  have hinj : Set.InjOn (fun i => P * i) ((Finset.Icc (1 : ℤ) ((N : ℤ) / P)) : Set ℤ) :=
    fun x _ y _ hxy => by simpa [hP.ne'] using hxy
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at this
  have h0 : (0 : ℤ) ≤ (N : ℤ) / P := Int.ediv_nonneg (by positivity) hP.le
  omega

open scoped Classical in
/-- **Error witness for §5.1 item 2.** If `N ≥ 2 P` and `6 Δ P < 1`, then more than `3 Δ N` of the
`U ∈ [1, N]` satisfy `‖h U / G‖ ≤ Δ`. In the paper, at `j = s`, `P ≤ g^{b_s'} ≤ X^{8.5δ}` while
`Δ = X^{-9.80δ}`, so the paper's "the proportion of bad `U` is `≤ 3 X^{-9.80δ}`" fails there. -/
theorem carry_bad_count_exceeds (N : ℕ) (h G d h' P : ℤ) (hd : 0 < d) (hP : 0 < P)
    (hh : h = d * h') (hG : G = d * P) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hN : 2 * P ≤ N)
    (hsmall : 6 * Δ * P < 1) :
    3 * Δ * N < ((Finset.Icc (1 : ℤ) N).filter
        (fun U : ℤ => nearInt Δ ((h * U : ℤ) / (G : ℝ)))).card := by
  classical
  have hlow := carry_bad_count_lower N h G d h' P hd hP hh hG Δ hΔ
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  -- `N / P ≥ N / (2P)` as reals: `P * (N / P) > N - P ≥ N / 2`
  have hq : (N : ℤ) - P < P * ((N : ℤ) / P) := by
    have := Int.mul_ediv_add_emod (N : ℤ) P
    have := Int.emod_lt_of_pos (N : ℤ) hP
    linarith
  have hqr : ((N : ℝ) - P) < P * (((N : ℤ) / P : ℤ) : ℝ) := by exact_mod_cast hq
  have hNr : 2 * (P : ℝ) ≤ N := by exact_mod_cast hN
  have hlowr : ((((N : ℤ) / P : ℤ)) : ℝ) ≤ ((Finset.Icc (1 : ℤ) N).filter
        (fun U : ℤ => nearInt Δ ((h * U : ℤ) / (G : ℝ)))).card := by exact_mod_cast hlow
  have : 3 * Δ * N * P < P * (((N : ℤ) / P : ℤ) : ℝ) := by nlinarith
  have : 3 * Δ * N < (((N : ℤ) / P : ℤ) : ℝ) := by nlinarith
  linarith

/-! ## Generic transfer lemmas: multiplicity, and the union bound over pairs -/

open scoped Classical in
/-- **Multiplicity transfer** (§5.1 and Lemma `lem:j0_equi`: "each `U` arises from at most
`τ₅(U)` tuples"). If every value `u` of `φ` is taken by at most `μ` elements of `T`, then the number
of `x ∈ T` with `φ x` bad is at most `μ` times the number of bad values. -/
theorem card_filter_comp_le {α β : Type*} [DecidableEq β] (T : Finset α) (φ : α → β)
    (bad : β → Prop) (μ : ℕ) (hμ : ∀ u, (T.filter (fun x => φ x = u)).card ≤ μ) :
    (T.filter (fun x => bad (φ x))).card ≤ μ * ((T.image φ).filter bad).card := by
  calc (T.filter (fun x => bad (φ x))).card
      ≤ μ * ((T.filter (fun x => bad (φ x))).image φ).card := by
        apply Finset.card_le_mul_card_image
        intro u _
        refine le_trans (Finset.card_le_card ?_) (hμ u)
        intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1, hx.2⟩
    _ ≤ μ * ((T.image φ).filter bad).card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_image_of_mem φ hx.1, hx.2⟩

/-- **Union bound over pairs** (the assembly of Propositions `prop:coupled_j3` and
`prop:coupled_j2`: "multiplying and summing over `m'` and `(S, S₁)`"). If every bad pair `(k₁, k₂)`
lies, for some index `i ∈ I`, in `A i` in its first coordinate and in `B i k₁` in its second, and
`#A i ≤ a i`, `#B i k₁ ≤ b i` for `k₁ ∈ A i`, then `#Bad ≤ Σ_{i ∈ I} a i b i`. -/
theorem card_pairs_le {ι α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset ι) (Bad : Finset (α × β)) (A : ι → Finset α) (B : ι → α → Finset β)
    (hcover : ∀ x ∈ Bad, ∃ i ∈ I, x.1 ∈ A i ∧ x.2 ∈ B i x.1)
    (a b : ι → ℝ) (hb0 : ∀ i ∈ I, 0 ≤ b i)
    (hA : ∀ i ∈ I, ((A i).card : ℝ) ≤ a i) (hB : ∀ i ∈ I, ∀ x ∈ A i, ((B i x).card : ℝ) ≤ b i) :
    (Bad.card : ℝ) ≤ ∑ i ∈ I, a i * b i := by
  classical
  let T : ι → Finset (α × β) := fun i => (A i).biUnion (fun x => (B i x).image (fun y => (x, y)))
  have hsub : Bad ⊆ I.biUnion T := by
    intro x hx
    obtain ⟨i, hi, h1, h2⟩ := hcover x hx
    rw [Finset.mem_biUnion]
    refine ⟨i, hi, Finset.mem_biUnion.mpr ⟨x.1, h1, Finset.mem_image.mpr ⟨x.2, h2, rfl⟩⟩⟩
  have hT : ∀ i ∈ I, ((T i).card : ℝ) ≤ a i * b i := by
    intro i hi
    calc ((T i).card : ℝ) ≤ ∑ x ∈ A i, (((B i x).image (fun y => (x, y))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ A i, b i := by
          apply Finset.sum_le_sum; intro x hx
          exact le_trans (by exact_mod_cast Finset.card_image_le) (hB i hi x hx)
      _ = (A i).card * b i := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ a i * b i := mul_le_mul_of_nonneg_right (hA i hi) (hb0 i hi)
  calc (Bad.card : ℝ) ≤ ((I.biUnion T).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i ∈ I, ((T i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, a i * b i := Finset.sum_le_sum hT

/-! ## §3, Proposition `prop:k2_universal`, the monotone bullet; §5.1 item 1 (top boundary) -/

open scoped Classical in
/-- **Proposition `prop:k2_universal`, second bullet** (`M₁ > g^{3W} (q d₁ g₀)`).
Paper: D11 §3, Proposition \ref{prop:k2_universal}, eq. \eqref{eq:k2_bound}, second bullet:
"Counting `≤ L_ℓ θ₂ + 1` integer crossings yields `≪ L_ℓ γ₀ (1 + (L_ℓ θ₂)^{-1})`".
For `t₂ ∈ [1, L]` and the map `t₂ ↦ x₀ + t₂ θ` (`x₀ = m' q a₀ / M₁`, `θ = θ₂ = m' q d₁ g₀ / M₁`),
if `0 < θ ≤ γ ≤ 1/2` then `#{t₂ : ‖x₀ + t₂ θ‖ ≤ γ} ≤ 6 L γ (1 + 1/(L θ))`.
The hypothesis `θ ≤ γ` holds in the paper (`θ₂ < m' g^{-3W} ≤ γ₀` from `M₁ > g^{3W} q d₁ g₀`); the
paper's own stated bound `θ₂ ≤ 16 g^{-W+2ρ} G₀` would not suffice for the `≪`, but the sharper
`θ₂ < γ₀` follows from the case hypothesis. -/
theorem k2_monotone_count (L : ℕ) (hL : 1 ≤ L) (x₀ θ γ : ℝ) (hθ : 0 < θ) (hθγ : θ ≤ γ)
    (hγ : γ ≤ 1 / 2) :
    (((Finset.Icc (1 : ℤ) L).filter (fun t : ℤ => nearInt γ (x₀ + t * θ))).card : ℝ) ≤
      6 * L * γ * (1 + 1 / (L * θ)) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h := card_nearInt_le (Finset.Icc (1 : ℤ) L) ((L : ℝ) - 1) θ γ x₀ hθ (by linarith)
    (by linarith) (fun x hx y hy => by
      rw [Finset.mem_Icc] at hx hy; push_cast
      have : (x : ℝ) ≤ L := by exact_mod_cast hx.2
      have : (1 : ℝ) ≤ y := by exact_mod_cast hy.1
      linarith)
  refine le_trans h ?_
  have h1 : ((L : ℝ) - 1) * θ + 2 * γ + 1 ≤ 2 * (L * θ + 1) := by nlinarith
  have h2 : 2 * γ / θ + 1 ≤ 3 * γ / θ := by
    rw [div_add_one hθ.ne', div_le_div_iff_of_pos_right hθ]; linarith
  have h3 : 6 * L * γ * (1 + 1 / (L * θ)) = 2 * (L * θ + 1) * (3 * γ / θ) := by
    field_simp; ring
  rw [h3]
  have hγ0 : 0 ≤ γ := le_trans hθ.le hθγ
  calc (((L : ℝ) - 1) * θ + 2 * γ + 1) * (2 * γ / θ + 1)
      ≤ (2 * (L * θ + 1)) * (2 * γ / θ + 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 2 * (L * θ + 1) * (3 * γ / θ) := mul_le_mul_of_nonneg_left h2 (by positivity)

open scoped Classical in
/-- **Top boundary, §5.1 item 1.** Paper: "it enters the endpoint interval for at most
`(T θ_i + 1)(g^{-ρ₁}/θ_i + 1) ≤ 4 T g^{-ρ₁}` values of `t ≤ T`". Here the endpoint interval is
taken two-sided (`‖Z/g^{B_top}‖ ≤ w`, which contains both the carry and the borrow case), and the
bound obtained is `(T θ + 2 w + 1)(2 w / θ + 1) ≤ 6 T w` when `T θ ≥ 2` and `θ ≤ w ≤ 1/2`.
The constant is `6` instead of the paper's `4` because the window is two-sided and the number of
windows crossed is `(T-1)θ + 2w + 1`, not `Tθ + 1`; only the order `O(T w)` is used in the paper. -/
theorem top_boundary_count (T : ℕ) (hT : 1 ≤ T) (x₀ θ w : ℝ) (hθ : 0 < θ) (hθw : θ ≤ w)
    (hw : w ≤ 1 / 2) (hTθ : 2 ≤ T * θ) :
    (((Finset.Icc (1 : ℤ) T).filter (fun t : ℤ => nearInt w (x₀ + t * θ))).card : ℝ) ≤
      6 * T * w := by
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h := card_nearInt_le (Finset.Icc (1 : ℤ) T) ((T : ℝ) - 1) θ w x₀ hθ (by linarith)
    (by linarith) (fun x hx y hy => by
      rw [Finset.mem_Icc] at hx hy; push_cast
      have : (x : ℝ) ≤ T := by exact_mod_cast hx.2
      have : (1 : ℝ) ≤ y := by exact_mod_cast hy.1
      linarith)
  refine le_trans h ?_
  have h1 : ((T : ℝ) - 1) * θ + 2 * w + 1 ≤ 2 * (T * θ) := by nlinarith
  have h2 : 2 * w / θ + 1 ≤ 3 * w / θ := by
    rw [div_add_one hθ.ne', div_le_div_iff_of_pos_right hθ]; linarith
  have hw0 : 0 ≤ w := le_trans hθ.le hθw
  calc (((T : ℝ) - 1) * θ + 2 * w + 1) * (2 * w / θ + 1)
      ≤ (2 * (T * θ)) * (3 * w / θ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 6 * T * w := by field_simp; ring

/-! ## §4, Proposition `prop:coupled_j3`: the joint (C1)+(C3) count -/

open scoped Classical in
/-- **Proposition `prop:coupled_j3`, the count of `U₁'` satisfying (C1) and (C3).**
Paper: D11 §4, Proposition \ref{prop:coupled_j3} (label `prop:coupled_j3`), display
`#{U₁' ∈ [1, QK/S₁] : (C1) and (C3)} ≪ (QK/S₁) g^{1.25ρ+ρ₁} g^{-W+2ρ} R^{-1/2}`.

Let `M₃ > 0`, `m'` coprime to `M₃`, `F > 0` (in the paper `F = g^{B_top - b_j}`), and `S` a finite
set of integers of diameter at most `ℓ`. With `x = m' U / M₃`, the number of `U ∈ S` with
`‖x‖ ≤ ε₃` (C3) and `‖F x‖ ≤ ε₁` (C1) is at most
`(ℓ / M₃ + 1) (2 ε₃ F + 2 ε₁ + 1) (2 ε₁ M₃ / F + 1)`.
When the windows are separated (`ε₃ F ≥ 1` and `ε₁ M₃ ≥ F`, which is the paper's "(C1) and (C3)
digit windows are strictly separated") this is `≤ 15 (ℓ + M₃) ε₁ ε₃` up to the `ℓ/M₃+1` rounding,
i.e. the paper's `(ℓ + M₃) ε₁ ε₃` with `M₃ ≤ g^{1.25ρ+ρ₁} (Q K / S₁)`. Covered: the residue
counting, for every base. Not covered: the multiplicity `τ₅(U₁')`, the factor `G₀`, and the final
exponent arithmetic. -/
theorem coupled_j3_C1C3_count (S : Finset ℤ) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ)
    (M₃ m' F : ℤ) (hM : 0 < M₃) (hF : 0 < F) (hcop : IsCoprime m' M₃) (ε₁ ε₃ : ℝ)
    (hε₁ : 0 ≤ ε₁) (hε₃ : 0 ≤ ε₃) :
    ((S.filter (fun U : ℤ => nearInt ε₃ ((m' * U : ℤ) / (M₃ : ℝ)) ∧
        nearInt ε₁ ((F * (m' * U) : ℤ) / (M₃ : ℝ)))).card : ℝ) ≤
      (ℓ / M₃ + 1) * ((2 * ε₃ * F + 2 * ε₁ + 1) * (2 * ε₁ * M₃ / F + 1)) := by
  set Bad := S.filter (fun U : ℤ => nearInt ε₃ ((m' * U : ℤ) / (M₃ : ℝ)) ∧
        nearInt ε₁ ((F * (m' * U) : ℤ) / (M₃ : ℝ)))
  have hMr : (0 : ℝ) < M₃ := by exact_mod_cast hM
  have hFr : (0 : ℝ) < F := by exact_mod_cast hF
  let n : ℤ → ℤ := fun U => if h : nearInt ε₃ ((m' * U : ℤ) / (M₃ : ℝ)) then h.choose else 0
  let c : ℤ → ℤ := fun U => m' * U - n U * M₃
  have hc3 : ∀ U ∈ Bad, |((c U : ℤ) : ℝ)| ≤ ε₃ * M₃ := by
    intro U hU
    have hb := (Finset.mem_filter.mp hU).2.1
    have hs : |((m' * U : ℤ) : ℝ) / M₃ - n U| ≤ ε₃ := by
      simp only [n, hb, ↓reduceDIte]; exact hb.choose_spec
    have : ((m' * U : ℤ) : ℝ) / M₃ - n U = ((c U : ℤ) : ℝ) / M₃ := by
      simp only [c]; push_cast; field_simp
    rw [this, abs_div, abs_of_pos hMr, div_le_iff₀ hMr] at hs
    exact hs
  have hc1 : ∀ U ∈ Bad, nearInt ε₁ (0 + (c U : ℤ) * ((F : ℝ) / M₃)) := by
    intro U hU
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hU).2.2
    refine ⟨k - F * n U, ?_⟩
    have : (0 : ℝ) + ((c U : ℤ) : ℝ) * ((F : ℝ) / M₃) - ((k - F * n U : ℤ) : ℝ) =
        ((F * (m' * U) : ℤ) : ℝ) / M₃ - k := by
      simp only [c]; push_cast; field_simp; ring
    rw [this]; exact hk
  have hfib : ∀ b ∈ Bad.image c, ((Bad.filter (fun U => c U = b)).card : ℝ) ≤ ℓ / M₃ + 1 := by
    intro b _
    exact card_le_of_diam _ M₃ hM ℓ hℓ
      (fun x hx y hy => by
        have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
        simp only [c] at hx' hy'
        have hdv : M₃ ∣ m' * (y - x) := ⟨n y - n x, by linarith⟩
        exact (Int.modEq_iff_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left hdv)))
      (fun x hx y hy => hS x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1 y
        (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
  have himg : ((Bad.image c).card : ℝ) ≤ (2 * ε₃ * F + 2 * ε₁ + 1) * (2 * ε₁ * M₃ / F + 1) := by
    have hdiam : ∀ x ∈ Bad.image c, ∀ y ∈ Bad.image c, ((x - y : ℤ) : ℝ) ≤ 2 * ε₃ * M₃ := by
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have h1 := abs_le.mp (hc3 x hx); have h2 := abs_le.mp (hc3 y hy)
      push_cast; linarith
    have h := card_nearInt_le (Bad.image c) (2 * ε₃ * M₃) ((F : ℝ) / M₃) ε₁ 0 (by positivity) hε₁
      (by positivity) hdiam
    have hfeq : (Bad.image c).filter (fun t : ℤ => nearInt ε₁ (0 + t * ((F : ℝ) / M₃))) =
        Bad.image c := by
      apply Finset.filter_true_of_mem
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact hc1 x hx
    rw [hfeq] at h
    have e1 : 2 * ε₃ * M₃ * ((F : ℝ) / M₃) = 2 * ε₃ * F := by field_simp
    have e2 : 2 * ε₁ / ((F : ℝ) / M₃) = 2 * ε₁ * M₃ / F := by field_simp
    rw [e1, e2] at h; exact h
  rw [Finset.card_eq_sum_card_image c Bad]
  push_cast
  calc ∑ b ∈ Bad.image c, ((Bad.filter (fun U => c U = b)).card : ℝ)
      ≤ ∑ _b ∈ Bad.image c, (ℓ / M₃ + 1) := Finset.sum_le_sum hfib
    _ = (Bad.image c).card * (ℓ / M₃ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * ε₃ * F + 2 * ε₁ + 1) * (2 * ε₁ * M₃ / F + 1)) * (ℓ / M₃ + 1) :=
        mul_le_mul_of_nonneg_right himg (by positivity)
    _ = _ := by ring

/-- The `F x` / `x` window count `(2 ε₃ F + 2 ε₁ + 1)(2 ε₁ M₃ / F + 1)` is at most
`15 ε₁ ε₃ M₃` when the windows are separated (`ε₃ F ≥ 1`, `ε₁ M₃ ≥ F`, `ε₁ ≤ 1`). -/
theorem coupled_j3_window_separated (ε₁ ε₃ F M₃ : ℝ) (hF : 0 < F) (h3 : 1 ≤ ε₃ * F)
    (h1 : F ≤ ε₁ * M₃) (hε₁ : ε₁ ≤ 1) :
    (2 * ε₃ * F + 2 * ε₁ + 1) * (2 * ε₁ * M₃ / F + 1) ≤ 15 * ε₁ * ε₃ * M₃ := by
  have hε₃ : 0 < ε₃ := by
    by_contra h; rw [not_lt] at h; nlinarith
  have hA : 2 * ε₃ * F + 2 * ε₁ + 1 ≤ 5 * ε₃ * F := by nlinarith
  have hB : 2 * ε₁ * M₃ / F + 1 ≤ 3 * ε₁ * M₃ / F := by
    rw [div_add_one hF.ne', div_le_div_iff_of_pos_right hF]; linarith
  have hM0 : 0 ≤ ε₁ * M₃ := le_trans hF.le h1
  calc (2 * ε₃ * F + 2 * ε₁ + 1) * (2 * ε₁ * M₃ / F + 1)
      ≤ (5 * ε₃ * F) * (3 * ε₁ * M₃ / F) :=
        mul_le_mul hA hB (by
          have := div_nonneg (by linarith : (0:ℝ) ≤ 2 * ε₁ * M₃) hF.le; linarith) (by nlinarith)
    _ = 15 * ε₁ * ε₃ * M₃ := by field_simp; ring

/-- **`gcd` bookkeeping in `prop:coupled_j3` / `prop:k2_universal`** (referee A, F5): with
`S := gcd(h K_j, g^{b_j})` and `m' := h K_j / S`, `m'` is coprime to `g^{b_j} / S`. -/
theorem coupled_j3_gcd_bookkeeping (hK N : ℕ) (hN : 0 < N) :
    Nat.Coprime (hK / Nat.gcd hK N) (N / Nat.gcd hK N) ∧ Nat.gcd hK N ∣ N ∧
      hK = Nat.gcd hK N * (hK / Nat.gcd hK N) :=
  ⟨Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hN), Nat.gcd_dvd_right _ _,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm⟩

/-! ## Elementary sums: harmonic and `Σ 1/n²` -/

/-- `Σ_{n=1}^{D} 1/n ≤ 1 + log D`. -/
theorem sum_inv_le_one_add_log (D : ℕ) (hD : 1 ≤ D) :
    ∑ n ∈ Finset.Icc 1 D, (1 : ℝ) / n ≤ 1 + Real.log D := by
  induction D with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := ih hk
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
      rw [← Real.log_div (by positivity) hkr.ne']
      have h := Real.one_sub_inv_le_log_of_pos (x := ((k + 1 : ℕ) : ℝ) / k) (by positivity)
      have : 1 - (((k + 1 : ℕ) : ℝ) / k)⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- `Σ_{n=1}^{D} 1/n² ≤ 2 - 1/D`. -/
theorem sum_inv_sq_le_two (D : ℕ) (hD : 1 ≤ D) :
    ∑ n ∈ Finset.Icc 1 D, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / D := by
  induction D with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := ih hk
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / k - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-- Tail: `Σ_{n=G+1}^{D} 1/n² ≤ 1/G` for `G ≥ 1`. -/
theorem sum_inv_sq_tail (G D : ℕ) (hG : 1 ≤ G) :
    ∑ n ∈ Finset.Icc (G + 1) D, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / G - 1 / max D G := by
  induction D with
  | zero =>
    simp
  | succ k ih =>
    rcases Nat.lt_or_ge k G with hk | hk
    · have : Finset.Icc (G + 1) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, max_eq_right (by omega)]; simp
    rw [Finset.sum_Icc_succ_top (by omega), max_eq_left (by omega)]
    rw [max_eq_left hk] at ih
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hG hk
    have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / k - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-! ## §2, Lemma `lem:diag_g0` -/

/-- **Lemma `lem:diag_g0` (1), the pair count.** The number of `(d₂, d₂') ∈ [1, D]²` with
`gcd(d₂, d₂') = g₀` is at most `⌊D / g₀⌋²` (both are multiples of `g₀`). -/
theorem diag_gcd_pairs_card (D g₀ : ℕ) (hg : 1 ≤ g₀) :
    ((Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun x : ℕ × ℕ => Nat.gcd x.1 x.2 = g₀)).card ≤
      (D / g₀) ^ 2 := by
  have hsub : (Finset.Icc 1 D ×ˢ Finset.Icc 1 D).filter (fun x : ℕ × ℕ => Nat.gcd x.1 x.2 = g₀) ⊆
      (Finset.Icc 1 (D / g₀) ×ˢ Finset.Icc 1 (D / g₀)).image (fun p => (g₀ * p.1, g₀ * p.2)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hg0⟩ := hx
    have d1 : g₀ ∣ x.1 := hg0 ▸ Nat.gcd_dvd_left _ _
    have d2 : g₀ ∣ x.2 := hg0 ▸ Nat.gcd_dvd_right _ _
    obtain ⟨a, ha⟩ := d1; obtain ⟨b, hb⟩ := d2
    rw [Finset.mem_image]
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos a with h | h
        · rw [h] at ha; omega
        · exact h
      · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
      · rcases Nat.eq_zero_or_pos b with h | h
        · rw [h] at hb; omega
        · exact h
      · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    · ext <;> simp [ha, hb]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (D / g₀) ×ˢ Finset.Icc 1 (D / g₀)).card := Finset.card_image_le
    _ = (D / g₀) ^ 2 := by simp [sq]

/-- **Lemma `lem:diag_g0` (1), the sum over `g₀`.** For `D ≥ 1` and `c ≥ 0`:
`Σ_{g₀=1}^{D} (D/g₀)² (c g₀ / D² + 1) ≤ c (1 + log D) + 2 D²`. With `c = M / D₁'` and the prefactor
`(D₁' M)(D₁' K)` this is the paper's `(D₁'M)·D₁'K Σ_{g₀} (D₂'/g₀)²(M g₀/(D₁' D₂'²) + 1)
≪ X² D₁' log X / K + X (D₁')² (D₂')²` (see `diag_g0_diagonal`). -/
theorem diag_sum_g0 (D : ℕ) (hD : 1 ≤ D) (c : ℝ) (hc : 0 ≤ c) :
    ∑ g ∈ Finset.Icc 1 D, ((D : ℝ) / g) ^ 2 * (c * g / (D : ℝ) ^ 2 + 1) ≤
      c * (1 + Real.log D) + 2 * (D : ℝ) ^ 2 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have h : ∀ g ∈ Finset.Icc 1 D, ((D : ℝ) / g) ^ 2 * (c * g / (D : ℝ) ^ 2 + 1) =
      c * (1 / (g : ℝ)) + (D : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2) := by
    intro g hg
    have : (0 : ℝ) < g := by exact_mod_cast (Finset.mem_Icc.mp hg).1
    field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := sum_inv_le_one_add_log D hD
  have h2 := sum_inv_sq_le_two D hD
  have : (0 : ℝ) ≤ 1 / D := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 (sq_nonneg (D : ℝ))]

/-- **Lemma `lem:diag_g0` (1)** (the diagonal `k₁ = k₂`). Paper: D11 §2, Lemma \ref{lem:diag_g0}
(label `lem:diag_g0`), part (1). With `D` the range of `d₂, d₂'` (the paper's `D₂'`; for a dyadic
box `d ∼ D₂'` take `D = 2D₂'`, which changes only the constant), `M K ≤ X`:
`(D₁ M)(D₁ K) Σ_{g₀ ≤ D} (D/g₀)² (M g₀/(D₁ D²) + 1) ≤ X M D₁ (1 + log D) + 2 X (D₁ D)²`.
With `M = X / K` the first term is the paper's `X² D₁' log X / K`. Covered: the counting and the
sum. Not covered: the final exponent bookkeeping `≤ X^{2-61.99δ} log X + X^{2-72δ}`, which uses the
parameter choices `D₁' ≤ K X^{-61.99δ}`, `(D₁' D₂')² ≤ X^{1-72δ}`. -/
theorem diag_g0_diagonal (D : ℕ) (hD : 1 ≤ D) (D₁ M K X : ℝ) (hD₁ : 0 < D₁) (hM : 0 < M)
    (hK : 0 < K) (hMK : M * K ≤ X) :
    (D₁ * M) * (D₁ * K) * ∑ g ∈ Finset.Icc 1 D, ((D : ℝ) / g) ^ 2 * (M * g / (D₁ * (D : ℝ) ^ 2) + 1)
      ≤ X * M * D₁ * (1 + Real.log D) + 2 * X * (D₁ * D) ^ 2 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs := diag_sum_g0 D hD (M / D₁) (by positivity)
  have hcongr : ∑ g ∈ Finset.Icc 1 D, ((D : ℝ) / g) ^ 2 * (M * g / (D₁ * (D : ℝ) ^ 2) + 1) =
      ∑ g ∈ Finset.Icc 1 D, ((D : ℝ) / g) ^ 2 * (M / D₁ * g / (D : ℝ) ^ 2 + 1) := by
    apply Finset.sum_congr rfl; intro g _; congr 2; field_simp
  rw [hcongr]
  have hpre : 0 ≤ (D₁ * M) * (D₁ * K) := by positivity
  have hlog : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast hD)
  calc (D₁ * M) * (D₁ * K) * ∑ g ∈ Finset.Icc 1 D, ((D : ℝ) / g) ^ 2 * (M / D₁ * g / (D : ℝ) ^ 2 + 1)
      ≤ (D₁ * M) * (D₁ * K) * (M / D₁ * (1 + Real.log D) + 2 * (D : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs hpre
    _ = (M * K) * M * D₁ * (1 + Real.log D) + 2 * (M * K) * (D₁ * D) ^ 2 := by
        field_simp
    _ ≤ X * M * D₁ * (1 + Real.log D) + 2 * X * (D₁ * D) ^ 2 := by
        have h1 : 0 ≤ M * D₁ * (1 + Real.log D) := by positivity
        have h2 : 0 ≤ (D₁ * D) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hMK h1, mul_le_mul_of_nonneg_right hMK h2]

open scoped Classical in
/-- **Lemma `lem:diag_g0` (2), the pair count.** The number of ordered pairs `(k₁, k₂) ∈ [1, K]²`
with `k₁ ≠ k₂` and `k₁ ≡ k₂ (mod m)` is at most `K (K - 1) / m` (the paper uses `2 K² / (d₁ g₀)`
with `m = d₁ g₀`; ours is sharper). -/
theorem offdiag_congruent_pairs (K : ℕ) (m : ℤ) (hm : 0 < m) :
    ((((Finset.Icc (1 : ℤ) K) ×ˢ (Finset.Icc (1 : ℤ) K)).filter
        (fun x : ℤ × ℤ => x.1 ≠ x.2 ∧ x.1 ≡ x.2 [ZMOD m])).card : ℝ) ≤ K * ((K - 1) / m) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h := card_pairs_le (Finset.Icc (1 : ℤ) K)
    (((Finset.Icc (1 : ℤ) K) ×ˢ (Finset.Icc (1 : ℤ) K)).filter
        (fun x : ℤ × ℤ => x.1 ≠ x.2 ∧ x.1 ≡ x.2 [ZMOD m]))
    (fun i => {i}) (fun i _ => (Finset.Icc (1 : ℤ) K).filter (fun y => y ≠ i ∧ i ≡ y [ZMOD m]))
    (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      refine ⟨x.1, hx.1.1, Finset.mem_singleton_self _, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨hx.1.2, fun h => hx.2.1 h.symm, hx.2.2⟩)
    (fun _ => 1) (fun _ => ((K : ℝ) - 1) / m) (fun _ _ => by
      apply div_nonneg _ hmr.le; linarith)
    (fun _ _ => by simp)
    (by
      intro i hi x hx
      rw [Finset.mem_singleton] at hx; subst hx
      set F := (Finset.Icc (1 : ℤ) K).filter (fun y => y ≠ x ∧ x ≡ y [ZMOD m])
      have hxF : x ∉ F := by simp [F]
      have hins := card_le_of_diam (insert x F) m hm ((K : ℝ) - 1) (by linarith)
        (by
          intro a ha b hb
          rw [Finset.mem_insert] at ha hb
          have key : ∀ c ∈ insert x F, x ≡ c [ZMOD m] := by
            intro c hc; rw [Finset.mem_insert] at hc
            rcases hc with rfl | hc
            · rfl
            · exact (Finset.mem_filter.mp hc).2.2
          exact (key a (Finset.mem_insert.mpr ha)).symm.trans (key b (Finset.mem_insert.mpr hb)))
        (by
          intro a ha b hb
          have hIcc : ∀ c ∈ insert x F, 1 ≤ c ∧ c ≤ (K : ℤ) := by
            intro c hc; rw [Finset.mem_insert] at hc
            rcases hc with rfl | hc
            · exact Finset.mem_Icc.mp hi
            · exact Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1
          have := hIcc a ha; have := hIcc b hb
          have : a - b ≤ (K : ℤ) - 1 := by omega
          exact_mod_cast this)
      rw [Finset.card_insert_of_notMem hxF] at hins
      push_cast at hins; linarith)
  refine le_trans h ?_
  simp

/-- **Lemma `lem:diag_g0` (2), the tail sum over `g₀ > G₀`.** For `A, B ≥ 0`:
`Σ_{G₀ < g₀ ≤ D} (2A/g₀² + 2B/g₀³) ≤ 2 (A + B) / G₀`; with `B ≤ A` (the paper's `A = X²`,
`B = X^{2-10δ}`) this is the paper's `≤ 4 X² / G₀`. -/
theorem offdiag_tail_sum (G D : ℕ) (hG : 1 ≤ G) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ g ∈ Finset.Icc (G + 1) D, (2 * A / (g : ℝ) ^ 2 + 2 * B / (g : ℝ) ^ 3) ≤ 2 * (A + B) / G := by
  have hterm : ∀ g ∈ Finset.Icc (G + 1) D,
      2 * A / (g : ℝ) ^ 2 + 2 * B / (g : ℝ) ^ 3 ≤ (2 * (A + B)) * (1 / (g : ℝ) ^ 2) := by
    intro g hg
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (le_trans (by omega) (Finset.mem_Icc.mp hg).1)
    have : 2 * B / (g : ℝ) ^ 3 ≤ 2 * B / (g : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have e : (2 * (A + B)) * (1 / (g : ℝ) ^ 2) = 2 * A / (g : ℝ) ^ 2 + 2 * B / (g : ℝ) ^ 2 := by
      ring
    linarith
  have htail := sum_inv_sq_tail G D hG
  have hmax : (0 : ℝ) ≤ 1 / ((max D G : ℕ) : ℝ) := by positivity
  calc _ ≤ ∑ g ∈ Finset.Icc (G + 1) D, (2 * (A + B)) * (1 / (g : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = (2 * (A + B)) * ∑ g ∈ Finset.Icc (G + 1) D, (1 / (g : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ (2 * (A + B)) * (1 / G) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        push_cast at htail hmax; linarith
    _ = 2 * (A + B) / G := by ring

/-- **Lemma `lem:diag_g0` (2), the term for one `g₀`.** Paper: `(D₁'M) D₁' (D₂'/g₀)² ·
(2K²/(D₁' g₀)) (M g₀/(D₁' D₂'²) + 1) ≤ 2X²/g₀² + 2X^{2-10δ}/g₀³`. With `M K ≤ X` and
`K D₁ D² ≤ Y` (the paper's `Y = X^{1-10δ}`), the term is at most `2 X²/g₀² + 2 X Y/g₀³`. -/
theorem offdiag_term (D₁ M K D X Y g : ℝ) (hD₁ : 0 < D₁) (hM : 0 < M) (hK : 0 < K) (hD : 0 < D)
    (hg : 0 < g) (hMK : M * K ≤ X) (hY : K * D₁ * D ^ 2 ≤ Y) :
    (D₁ * M) * D₁ * (D / g) ^ 2 * (2 * K ^ 2 / (D₁ * g)) * (M * g / (D₁ * D ^ 2) + 1) ≤
      2 * X ^ 2 / g ^ 2 + 2 * X * Y / g ^ 3 := by
  have e : (D₁ * M) * D₁ * (D / g) ^ 2 * (2 * K ^ 2 / (D₁ * g)) * (M * g / (D₁ * D ^ 2) + 1) =
      2 * (M * K) ^ 2 / g ^ 2 + 2 * (M * K) * (K * D₁ * D ^ 2) / g ^ 3 := by
    field_simp
  rw [e]
  have hMK0 : 0 ≤ M * K := by positivity
  have h1 : (M * K) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hMK0 hMK 2
  have h2 : (M * K) * (K * D₁ * D ^ 2) ≤ X * Y :=
    mul_le_mul hMK hY (by positivity) (le_trans hMK0 hMK)
  have h1' : 2 * (M * K) ^ 2 / g ^ 2 ≤ 2 * X ^ 2 / g ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2' : 2 * (M * K) * (K * D₁ * D ^ 2) / g ^ 3 ≤ 2 * X * Y / g ^ 3 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-! ## §4, the sum over `m'` in Proposition `prop:coupled_j2` -/

/-- `Σ_{m=1}^{M} (α + β/m) ≤ M α + β (1 + log M)` for `β ≥ 0`, `M ≥ 1`. -/
theorem sum_alpha_beta_le (M : ℕ) (hM : 1 ≤ M) (α β : ℝ) (hβ : 0 ≤ β) :
    ∑ m ∈ Finset.Icc 1 M, (α + β / m) ≤ M * α + β * (1 + Real.log M) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h := sum_inv_le_one_add_log M hM
  have : ∑ m ∈ Finset.Icc 1 M, β / (m : ℝ) = β * ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h hβ
  simp only [Nat.add_sub_cancel]; linarith

/-- **Proposition `prop:coupled_j2`, the sum over `m'`** (the display ending
`≪ 2^{-t}/S + g^{-2W+0.5ρ} log X`). Write `A = g^W`, `Z = g^{0.25ρ}`, `τ = 2^{-t}`. For
`1 ≤ M ≤ A²/S` (the `m' ≤ g^{2W}/S`) and `1 ≤ M₀ ≤ Z` (the `m' < g^{0.25ρ}`):
`Σ_{m' ≤ M} A^{-1}(τ/A + Z/(A S m')) + Σ_{m' ≤ M₀} (Z/A)(τ/A + Z/(A S m'))
 ≤ τ/S + Z² τ/A² + (Z/A²)(1 + log M)/S + (Z²/A²)(1 + log M₀)/S`.
Since `log M ≤ 2W log g ≪ log X`, this is the paper's bound. -/
theorem coupled_j2_mprime_sum (M M₀ : ℕ) (hM : 1 ≤ M) (hM₀ : 1 ≤ M₀) (A Z τ S : ℝ) (hA : 0 < A)
    (hZ : 0 < Z) (hτ : 0 ≤ τ) (hS : 0 < S) (hMA : (M : ℝ) ≤ A ^ 2 / S) (hM₀Z : (M₀ : ℝ) ≤ Z) :
    ∑ m ∈ Finset.Icc 1 M, A⁻¹ * (τ / A + Z / (A * S * m)) +
        ∑ m ∈ Finset.Icc 1 M₀, (Z / A) * (τ / A + Z / (A * S * m)) ≤
      τ / S + Z ^ 2 * τ / A ^ 2 + (Z / A ^ 2) * (1 + Real.log M) / S +
        (Z ^ 2 / A ^ 2) * (1 + Real.log M₀) / S := by
  have e1 : ∀ m ∈ Finset.Icc 1 M, A⁻¹ * (τ / A + Z / (A * S * m)) =
      τ / A ^ 2 + (Z / (A ^ 2 * S)) / m := by
    intro m hm
    have : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    field_simp
  have e2 : ∀ m ∈ Finset.Icc 1 M₀, (Z / A) * (τ / A + Z / (A * S * m)) =
      Z * τ / A ^ 2 + (Z ^ 2 / (A ^ 2 * S)) / m := by
    intro m hm
    have : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    field_simp
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  have s1 := sum_alpha_beta_le M hM (τ / A ^ 2) (Z / (A ^ 2 * S)) (by positivity)
  have s2 := sum_alpha_beta_le M₀ hM₀ (Z * τ / A ^ 2) (Z ^ 2 / (A ^ 2 * S)) (by positivity)
  have t1 : (M : ℝ) * (τ / A ^ 2) ≤ τ / S := by
    have := mul_le_mul_of_nonneg_right hMA (by positivity : (0:ℝ) ≤ τ / A ^ 2)
    calc (M : ℝ) * (τ / A ^ 2) ≤ A ^ 2 / S * (τ / A ^ 2) := this
      _ = τ / S := by field_simp
  have t2 : (M₀ : ℝ) * (Z * τ / A ^ 2) ≤ Z ^ 2 * τ / A ^ 2 := by
    have := mul_le_mul_of_nonneg_right hM₀Z (by positivity : (0:ℝ) ≤ Z * τ / A ^ 2)
    calc (M₀ : ℝ) * (Z * τ / A ^ 2) ≤ Z * (Z * τ / A ^ 2) := this
      _ = Z ^ 2 * τ / A ^ 2 := by ring
  have t3 : Z / (A ^ 2 * S) * (1 + Real.log M) = (Z / A ^ 2) * (1 + Real.log M) / S := by
    field_simp
  have t4 : Z ^ 2 / (A ^ 2 * S) * (1 + Real.log M₀) = (Z ^ 2 / A ^ 2) * (1 + Real.log M₀) / S := by
    field_simp
  linarith

/-! ## §5.1, eq. `eq:carry_total` -/

/-- **Eq. \eqref{eq:carry_total}, the union bound.** Paper: "Summing over all `2^{s+1}` vertices
`I`, `i ∈ {1, 2}`, and `j` gives total carry-overflow density `O(2^{s+1} g^{-ρ₁} + s 2^{s+1}
X^{-0.10δ})`". If each top-boundary set (one per vertex `I ⊆ {0, …, s}` and `i`) has at most
`a` elements and each cutout-window set (one per `I`, `i` and `j ∈ [0, s)`) has at most `b`, the
union has at most `2^{s+2} a + s 2^{s+2} b` elements. With `a = 6 T g^{-ρ₁}`
(`top_boundary_count`) and `b = 5 T X^{-0.10δ}` this is `eq:carry_total` times `T`. -/
theorem carry_total {γ : Type*} [DecidableEq γ] (s : ℕ) (Top : Finset ℕ → Fin 2 → Finset γ)
    (Cut : Finset ℕ → Fin 2 → ℕ → Finset γ) (a b : ℝ)
    (ha : ∀ I i, ((Top I i).card : ℝ) ≤ a) (hb : ∀ I i j, ((Cut I i j).card : ℝ) ≤ b) :
    ((((Finset.range (s + 1)).powerset ×ˢ (Finset.univ : Finset (Fin 2))).biUnion
        (fun x => Top x.1 x.2) ∪
      (((Finset.range (s + 1)).powerset ×ˢ (Finset.univ : Finset (Fin 2))) ×ˢ Finset.range s).biUnion
        (fun x => Cut x.1.1 x.1.2 x.2)).card : ℝ) ≤
      2 ^ (s + 2) * a + s * 2 ^ (s + 2) * b := by
  set J := (Finset.range (s + 1)).powerset ×ˢ (Finset.univ : Finset (Fin 2))
  have hJ : (J.card : ℝ) = 2 ^ (s + 2) := by
    simp [J, Finset.card_product, Finset.card_powerset, pow_succ]
  have h1 : ((J.biUnion (fun x => Top x.1 x.2)).card : ℝ) ≤ J.card * a := by
    calc ((J.biUnion (fun x => Top x.1 x.2)).card : ℝ) ≤ ∑ x ∈ J, ((Top x.1 x.2).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ J, a := Finset.sum_le_sum (fun x _ => ha _ _)
      _ = J.card * a := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : (((J ×ˢ Finset.range s).biUnion (fun x => Cut x.1.1 x.1.2 x.2)).card : ℝ) ≤
      (J ×ˢ Finset.range s).card * b := by
    calc (((J ×ˢ Finset.range s).biUnion (fun x => Cut x.1.1 x.1.2 x.2)).card : ℝ)
        ≤ ∑ x ∈ J ×ˢ Finset.range s, ((Cut x.1.1 x.1.2 x.2).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ J ×ˢ Finset.range s, b := Finset.sum_le_sum (fun x _ => hb _ _ _)
      _ = (J ×ˢ Finset.range s).card * b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h3 : ((J ×ˢ Finset.range s).card : ℝ) = s * 2 ^ (s + 2) := by
    rw [Finset.card_product, Finset.card_range]; push_cast; rw [hJ]; ring
  calc _ ≤ ((J.biUnion (fun x => Top x.1 x.2)).card : ℝ) +
        (((J ×ˢ Finset.range s).biUnion (fun x => Cut x.1.1 x.1.2 x.2)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ J.card * a + (J ×ˢ Finset.range s).card * b := add_le_add h1 h2
    _ = 2 ^ (s + 2) * a + s * 2 ^ (s + 2) * b := by rw [hJ, h3]

/-! ## §2, the `g`-smooth truncation -/

/-- **The discarded `k ∉ 𝒦`** (§2, "Pre-Cauchy–Schwarz Dyadic Split, `g`-Smooth Truncation"):
the `k ≤ K` divisible by `p^{e(p)}` for some `p` in a finite set `P` number at most
`Σ_{p ∈ P} ⌊K / p^{e(p)}⌋`. In the paper `P` is the set of primes dividing `g` and
`p^{e(p)} > X^{0.005δ/ω(g)}`, giving `O_g(K X^{-0.005δ/ω(g)})`. Since the 29 Nov revision, `𝒦` also requires
`v_p(k) ≤ e_p ⌊0.50δL⌋` (so `S(k) ∣ g^{⌊0.50δL⌋}`); a discarded `k` is then divisible by `p^{e(p)}` with `e(p)` the
smaller of the two thresholds, so this lemma (stated for an arbitrary exponent function `e`) covers both conditions. -/
theorem smooth_truncation_count (K : ℕ) (P : Finset ℕ) (e : ℕ → ℕ) :
    ((Finset.Icc 1 K).filter (fun k => ∃ p ∈ P, p ^ e p ∣ k)).card ≤
      ∑ p ∈ P, K / p ^ e p := by
  classical
  have hsub : (Finset.Icc 1 K).filter (fun k => ∃ p ∈ P, p ^ e p ∣ k) ⊆
      P.biUnion (fun p => (Finset.Ioc 0 K).filter (fun k => p ^ e p ∣ k)) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨h1, h2⟩, p, hp, hd⟩ := hk
    rw [Finset.mem_biUnion]
    exact ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hd⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ P, ((Finset.Ioc 0 K).filter (fun k => p ^ e p ∣ k)).card := Finset.card_biUnion_le
    _ = ∑ p ∈ P, K / p ^ e p := by
        apply Finset.sum_congr rfl; intro p _; exact Nat.Ioc_filter_dvd_card_eq_div K (p ^ e p)

end D11
end DigitSums

#print axioms DigitSums.D11.card_le_of_diam
#print axioms DigitSums.D11.card_nearInt_le
#print axioms DigitSums.D11.nearInt_div_iff
#print axioms DigitSums.D11.card_divisible_near_le
#print axioms DigitSums.D11.coupled_j2_k1_count
#print axioms DigitSums.D11.coupled_j2_interval_length
#print axioms DigitSums.D11.card_residues_nearInt_le
#print axioms DigitSums.D11.carry_bad_count
#print axioms DigitSums.D11.carry_bad_count_lower
#print axioms DigitSums.D11.carry_bad_count_exceeds
#print axioms DigitSums.D11.card_filter_comp_le
#print axioms DigitSums.D11.card_pairs_le
#print axioms DigitSums.D11.k2_monotone_count
#print axioms DigitSums.D11.top_boundary_count
#print axioms DigitSums.D11.coupled_j3_C1C3_count
#print axioms DigitSums.D11.coupled_j3_window_separated
#print axioms DigitSums.D11.coupled_j3_gcd_bookkeeping
#print axioms DigitSums.D11.sum_inv_le_one_add_log
#print axioms DigitSums.D11.sum_inv_sq_le_two
#print axioms DigitSums.D11.sum_inv_sq_tail
#print axioms DigitSums.D11.diag_gcd_pairs_card
#print axioms DigitSums.D11.diag_sum_g0
#print axioms DigitSums.D11.diag_g0_diagonal
#print axioms DigitSums.D11.offdiag_congruent_pairs
#print axioms DigitSums.D11.offdiag_tail_sum
#print axioms DigitSums.D11.offdiag_term
#print axioms DigitSums.D11.sum_alpha_beta_le
#print axioms DigitSums.D11.coupled_j2_mprime_sum
#print axioms DigitSums.D11.carry_total
#print axioms DigitSums.D11.smooth_truncation_count
