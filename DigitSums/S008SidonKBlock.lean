/-
Copyright (c) 2026 Martin. All rights reserved.
S008 Sidon (B₂) Digit-Set K=4 Block Breakthrough (`S008SidonKBlock.lean`):

Applies the `K`-block method to `S008` wherever `σ₁ > 1/2` blocks 1-block `L058` Type I levels
(all thin digit sets with `d_B ≤ 1/2`, including `S008` Rung R3 `p = a² + b²`, `b ∈ B`, down to
the Summit `d_B < 19/67 ≈ 0.2836`, total exponent `< 43/67 ≈ 0.6418`).

Key structural discovery:
- For **interval** digit sets `D = {0, ..., m-1}` (`m = g^{d_B}`), the Fejér peak forces
  `β_{2k} → d_B` for every `k`, so `K`-block cannot cross `β_K > 1/2` when `d_B ≤ 1/2`.
- For **Sidon (B₂)** digit sets `D ⊆ [0, g/2)` (`∀ d ∈ D, 2 * d < g`), zero carries occur in
  2-fold digit sums and the `L⁴` energy factors **exactly**:
    `∫_0^1 ‖Φ_{g,D,L}(θ)‖^4 dθ = ((2 |D| - 1) / |D|^3)^L` (`cantor_sidon_L4_exact_energy`).
  Consequently, `β_4 = log_g(|D|^3 / (2|D| - 1)) > 1/2` holds for ALL `d_B > 1/4` (large `g`),
  crossing the `σ_4 < 1/2` wall all the way past the S008 Summit `d_B < 19/67`, with unconditional
  `K = 4` Type I level `θ_4 = β_4 / 4 → d_B / 2` (and single-modulus Parseval bound
  `cantor_sidon_mod_k4_parseval_bound`).

Main machine-checked theorems:
1. `sidon_additive_energy`: For any finite Sidon set `D`,
   `#{(a, b, c, d) ∈ D⁴ : a + b = c + d} = 2 * |D|² - |D|`.
2. `cantor_sidon_additive_energy`: For any base `g`, Sidon digit set `D` with `∀ d ∈ D, 2 * d < g`,
   and `L : ℕ`, `#{(x₁, x₂, x₃, x₄) ∈ 𝒜_{g,D}(L)⁴ : x₁ + x₂ = x₃ + x₄} = (2 * |D|² - |D|)^L`.
3. `cantor_sidon_L4_exact_energy`: Exact `L⁴` energy identity
   `∫_0^1 ‖Φ_{g,D,L}(θ)‖^4 dθ = ((2 * |D| - 1) / |D|^3)^L`.
4. `cantor_sidon_mod_k4_parseval_bound`: Universal `K = 4` single-modulus Parseval bound for
   every `d ≥ 2` with `gcd(g, d) = 1` and `4 * L ≤ R`:
     `|#{x ∈ 𝒜_{g,D}(R) : d ∣ x} - |D|^R / d| ≤
        (|D|^R / d) * (d * ((2|D| - 1)/|D|^3)^L + 8 π * g^L * ((2|D| - 1)/|D|^3)^L)`.
5. `s008_sidon_summit_certificates`: Concrete kernel-checked Sidon set `D = {0, 1, 4, 6}` in
   base `g = 25` (`d_B = 0.4307 < 1/2`, R3 total `0.7153 < 3/4`, `σ_4 = 0.3125 < 1/2`, `θ_4 = 0.1719`)
   and S008 Summit parameters `m = 50, g = 1168827` (`(1 + log_g 50)/2 < 43/67`, `σ_4 < 1/2`).

Strictly scoping file inside `notes/exchange/scoping/out/gemini/S008/`.
Completely unconditional: 0 external Props, 0 `sorry`, 0 `axiom`, 0 `native_decide`.
-/
import Mathlib
import DigitSums.D14V15NewLemmas
import DigitSums.D14CantorL1Level

set_option autoImplicit false
open scoped Classical

namespace S008SidonKBlock

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)
open DigitSums.D14V15NewLemmas (cantorSet cantorSet_lt card_cantorSet psiD cantorFourier
  norm_psiD_le_one psiD_add_int cantorFourier_eq_prod cantorFourier_split_norm_le)
open DigitSums.D14CantorL1Level (char_orth_mod sobolev_gallagher_well_spaced)

/-! ## Section 1: Sidon (B₂) Sets & Exact Zero-Carry Additive Energy -/

/-- A finite set `D ⊆ ℕ` is a **Sidon (`B₂`) set** if every pairwise sum representation
`a + b = c + d` (`a, b, c, d ∈ D`) is trivial (`(a, b) = (c, d)` or `(a, b) = (d, c)`). -/
def IsSidonSet (D : Finset ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- **Theorem 1 (`sidon_additive_energy`)**:
For any finite Sidon set `D`, the additive energy `#{(a, b, c, d) ∈ D⁴ : a + b = c + d}`
equals `2 * D.card ^ 2 - D.card`. -/
theorem sidon_additive_energy {D : Finset ℕ} (hS : IsSidonSet D) :
    (((D ×ˢ D) ×ˢ (D ×ˢ D)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      2 * D.card ^ 2 - D.card := by
  set E := ((D ×ˢ D) ×ˢ (D ×ˢ D)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  set A := (D ×ˢ D).image (fun p => (p, p))
  set B := (D ×ˢ D).image (fun p => (p, (p.2, p.1)))
  have hE_eq : E = A ∪ B := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [E, A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hsum⟩
      rcases hS a ha b hb c hc d hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      · right; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩)
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hx, hy⟩⟩, rfl⟩
      · rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hy, hx⟩⟩, add_comm x y⟩
  have hA_card : A.card = D.card ^ 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product, sq]
  have hB_card : B.card = D.card ^ 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_product, sq]
  have hAB_eq : A ∩ B = D.image (fun x => ((x, x), (x, x))) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [A, B, Finset.mem_inter, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨x1, y1⟩, ⟨hx1, _⟩, h1⟩, ⟨⟨x2, y2⟩, _, h2⟩⟩
      rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
      rcases Prod.mk.inj h1a with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h1b with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨h2a, h2b⟩
      rcases Prod.mk.inj h2a with ⟨rfl, rfl⟩
      dsimp only at h2b
      rcases Prod.mk.inj h2b with ⟨rfl, _⟩
      exact ⟨_, hx1, rfl⟩
    · rintro ⟨x, hx, h⟩
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨⟨(x, x), ⟨hx, hx⟩, rfl⟩, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩
  have hAB_card : (A ∩ B).card = D.card := by
    rw [hAB_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1)]
  have h := Finset.card_union_add_card_inter A B
  rw [← hE_eq, hA_card, hB_card, hAB_card] at h
  omega

/-- **Theorem 2 (`cantor_sidon_additive_energy`) — Exact Zero-Carry Additive Energy of `𝒜_{g,D}(L)`**:
For ANY base `g`, ANY Sidon digit set `D` with `∀ d ∈ D, 2 * d < g` (zero carries in `a + b`),
and ANY `L : ℕ`, the additive energy of `cantorSet g D L` is `(2 * D.card ^ 2 - D.card) ^ L`. -/
theorem cantor_sidon_additive_energy {g : ℕ} {D : Finset ℕ} (hD2 : ∀ d ∈ D, 2 * d < g)
    (hS : IsSidonSet D) (L : ℕ) :
    (((cantorSet g D L ×ˢ cantorSet g D L) ×ˢ (cantorSet g D L ×ˢ cantorSet g D L)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card =
      (2 * D.card ^ 2 - D.card) ^ L := by
  have hD : ∀ d ∈ D, d < g := fun d hd => by have := hD2 d hd; omega
  induction L with
  | zero =>
    simp only [DigitSums.D14V15NewLemmas.cantorSet, pow_zero, Finset.singleton_product_singleton]
    rw [Finset.filter_true_of_mem (by simp)]
    simp
  | succ L ih =>
    set CL := cantorSet g D L
    set CL1 := cantorSet g D (L + 1)
    set E1 := ((CL1 ×ˢ CL1) ×ˢ (CL1 ×ˢ CL1)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    set ED := ((D ×ˢ D) ×ˢ (D ×ˢ D)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    set EL := ((CL ×ˢ CL) ×ˢ (CL ×ˢ CL)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
    have hbij : E1.card = (ED ×ˢ EL).card := by
      refine Finset.card_bij
        (fun q _ => (((q.1.1 % g, q.1.2 % g), (q.2.1 % g, q.2.2 % g)),
                     ((q.1.1 / g, q.1.2 / g), (q.2.1 / g, q.2.2 / g)))) ?_ ?_ ?_
      · intro ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ hq
        simp only [E1, ED, EL, Finset.mem_filter, Finset.mem_product] at hq ⊢
        rcases hq with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hsum⟩
        have hdecomp : ∀ x ∈ CL1, x % g ∈ D ∧ x / g ∈ CL := by
          intro x hx
          simp only [CL1, DigitSums.D14V15NewLemmas.cantorSet, Finset.mem_image, Finset.mem_product] at hx
          rcases hx with ⟨⟨d, y⟩, ⟨hd, hy⟩, rfl⟩
          have hd_lt : d < g := hD d hd
          have hg_pos : 0 < g := by omega
          have hmod : (d + g * y) % g = d := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
          have hdiv : (d + g * y) / g = y := by
            rw [Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt hd_lt, zero_add]
          exact ⟨hmod.symm ▸ hd, hdiv.symm ▸ hy⟩
        obtain ⟨hd1, hy1⟩ := hdecomp x1 h1
        obtain ⟨hd2, hy2⟩ := hdecomp x2 h2
        obtain ⟨hd3, hy3⟩ := hdecomp x3 h3
        obtain ⟨hd4, hy4⟩ := hdecomp x4 h4
        have hlt12 : x1 % g + x2 % g < g := by have := hD2 _ hd1; have := hD2 _ hd2; omega
        have hlt34 : x3 % g + x4 % g < g := by have := hD2 _ hd3; have := hD2 _ hd4; omega
        have hx1 := (Nat.div_add_mod x1 g).symm
        have hx2 := (Nat.div_add_mod x2 g).symm
        have hx3 := (Nat.div_add_mod x3 g).symm
        have hx4 := (Nat.div_add_mod x4 g).symm
        have hmod_eq : x1 % g + x2 % g = x3 % g + x4 % g := by
          have h12 : (x1 + x2) % g = x1 % g + x2 % g := by
            have : x1 + x2 = (x1 % g + x2 % g) + g * (x1 / g + x2 / g) := by linarith
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt12]
          have h34 : (x3 + x4) % g = x3 % g + x4 % g := by
            have : x3 + x4 = (x3 % g + x4 % g) + g * (x3 / g + x4 / g) := by linarith
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt34]
          rw [← h12, hsum, h34]
        have hdiv_eq : x1 / g + x2 / g = x3 / g + x4 / g := by
          have hg_pos : 0 < g := by have := hD2 _ hd1; omega
          nlinarith
        exact ⟨⟨⟨⟨hd1, hd2⟩, ⟨hd3, hd4⟩⟩, hmod_eq⟩, ⟨⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩, hdiv_eq⟩⟩
      · intro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ _ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ _ heq
        rcases Prod.mk.inj heq with ⟨hm, hd⟩
        rcases Prod.mk.inj hm with ⟨hm12, hm34⟩
        rcases Prod.mk.inj hm12 with ⟨hm1, hm2⟩
        rcases Prod.mk.inj hm34 with ⟨hm3, hm4⟩
        rcases Prod.mk.inj hd with ⟨hd12, hd34⟩
        rcases Prod.mk.inj hd12 with ⟨hd1, hd2⟩
        rcases Prod.mk.inj hd34 with ⟨hd3, hd4⟩
        have h1 : a1 = b1 := by rw [← Nat.div_add_mod a1 g, ← Nat.div_add_mod b1 g, hd1, hm1]
        have h2 : a2 = b2 := by rw [← Nat.div_add_mod a2 g, ← Nat.div_add_mod b2 g, hd2, hm2]
        have h3 : a3 = b3 := by rw [← Nat.div_add_mod a3 g, ← Nat.div_add_mod b3 g, hd3, hm3]
        have h4 : a4 = b4 := by rw [← Nat.div_add_mod a4 g, ← Nat.div_add_mod b4 g, hd4, hm4]
        simp [h1, h2, h3, h4]
      · intro ⟨⟨⟨d1, d2⟩, ⟨d3, d4⟩⟩, ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩⟩ hmem
        simp only [ED, EL, Finset.mem_product, Finset.mem_filter] at hmem
        rcases hmem with ⟨⟨⟨⟨hd1, hd2⟩, ⟨hd3, hd4⟩⟩, hds⟩, ⟨⟨⟨hy1, hy2⟩, ⟨hy3, hy4⟩⟩, hys⟩⟩
        have hmem1 : ∀ d ∈ D, ∀ y ∈ CL, d + g * y ∈ CL1 := fun d hd y hy => by
          simp only [CL1, DigitSums.D14V15NewLemmas.cantorSet, Finset.mem_image, Finset.mem_product]
          exact ⟨(d, y), ⟨hd, hy⟩, rfl⟩
        refine ⟨((d1 + g * y1, d2 + g * y2), (d3 + g * y3, d4 + g * y4)), ?_, ?_⟩
        · simp only [E1, Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨⟨hmem1 d1 hd1 y1 hy1, hmem1 d2 hd2 y2 hy2⟩, ⟨hmem1 d3 hd3 y3 hy3, hmem1 d4 hd4 y4 hy4⟩⟩, ?_⟩
          calc d1 + g * y1 + (d2 + g * y2) = (d1 + d2) + g * (y1 + y2) := by ring
            _ = (d3 + d4) + g * (y3 + y4) := by rw [hds, hys]
            _ = d3 + g * y3 + (d4 + g * y4) := by ring
        · have hg_pos : 0 < g := by have := hD2 _ hd1; omega
          have hmd : ∀ d ∈ D, ∀ y : ℕ, (d + g * y) % g = d ∧ (d + g * y) / g = y := fun d hd y =>
            ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hD d hd)],
             by rw [Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt (hD d hd), zero_add]⟩
          simp [(hmd d1 hd1 y1).1, (hmd d1 hd1 y1).2, (hmd d2 hd2 y2).1, (hmd d2 hd2 y2).2,
                (hmd d3 hd3 y3).1, (hmd d3 hd3 y3).2, (hmd d4 hd4 y4).1, (hmd d4 hd4 y4).2]
    rw [hbij, Finset.card_product, sidon_additive_energy hS, ih, ← pow_succ']

/-! ## Section 2: Exact `L⁴` Energy & Universal `K = 4` Parseval Bound for Sidon Digit Sets -/

private lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have heq : (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by ext x; simp
      rw [heq]; exact IntervalIntegrable.sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_eAdd_sub (m n : ℕ) :
    ∫ θ in (0 : ℝ)..1, eAdd (θ * ((m : ℝ) - (n : ℝ))) = if m = n then (1 : ℂ) else 0 := by
  by_cases hmn : m = n
  · subst hmn; simp [eAdd_zero]
  · simp only [hmn, ↓reduceIte]
    set k : ℤ := (m : ℤ) - (n : ℤ)
    have hk : k ≠ 0 := by omega
    have hkc : (2 * Real.pi * Complex.I * (k : ℂ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne'))
        Complex.I_ne_zero) (by exact_mod_cast hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) /
      (2 * Real.pi * Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (eAdd (θ * ((m : ℝ) - (n : ℝ)))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
      have hdiv := hlin.cexp.div_const (2 * Real.pi * Complex.I * (k : ℂ))
      convert hdiv using 1
      unfold eAdd; rw [mul_div_cancel_right₀ _ hkc]; congr 1; dsimp [k]; push_cast; ring
    have hcont : Continuous (fun θ : ℝ => eAdd (θ * ((m : ℝ) - (n : ℝ)))) := by
      unfold eAdd
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    dsimp [F]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have h0 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (0 : ℂ)) = 1 := by simp
    rw [h1, h0, sub_self]

private lemma parseval_trig_poly (s : Finset ℕ) (c : ℕ → ℂ) :
    ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  have hC : ∫ θ in (0 : ℝ)..1, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((∑ n ∈ s, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ θ : ℝ, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ s, ∑ n ∈ s, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
      intro θ
      have hsq : ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
          (∑ n ∈ s, c n * eAdd (θ * (n : ℝ))) * starRingEnd ℂ (∑ n ∈ s, c n * eAdd (θ * (n : ℝ))) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rw [hsq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul]
      have hconj : starRingEnd ℂ (eAdd (θ * (n : ℝ))) = eAdd (-(θ * (n : ℝ))) := by
        unfold eAdd; rw [← Complex.exp_conj]; congr 1
        simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hconj]
      have hadd : eAdd (θ * (m : ℝ)) * eAdd (-(θ * (n : ℝ))) = eAdd (θ * ((m : ℝ) - (n : ℝ))) := by
        rw [← eAdd_add]; congr 1; ring
      calc (c m * eAdd (θ * (m : ℝ))) * (starRingEnd ℂ (c n) * eAdd (-(θ * (n : ℝ))))
          = (c m * starRingEnd ℂ (c n)) * (eAdd (θ * (m : ℝ)) * eAdd (-(θ * (n : ℝ)))) := by ring
        _ = (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) := by rw [hadd]
    simp_rw [hpt]
    have hcont_mn : ∀ m n : ℕ, Continuous (fun θ : ℝ =>
        (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ)))) := fun m n => by
      unfold eAdd
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
    rw [integral_sum_finset _ _ 0 1 (fun m _ =>
      (continuous_sum_finset _ _ fun n _ => hcont_mn m n).intervalIntegrable 0 1)]
    have hinner : ∀ m ∈ s,
        ∫ θ in (0 : ℝ)..1, ∑ n ∈ s, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) =
          ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m hm
      rw [integral_sum_finset _ _ 0 1 (fun n _ => (hcont_mn m n).intervalIntegrable 0 1)]
      have hterm : ∀ n ∈ s,
          ∫ θ in (0 : ℝ)..1, (c m * starRingEnd ℂ (c n)) * eAdd (θ * ((m : ℝ) - (n : ℝ))) =
            if m = n then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ => by
        rw [intervalIntegral.integral_const_mul, integral_eAdd_sub m n]
        split_ifs with hmn
        · subst hmn; rw [mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm]; simp [hm]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  have hre := congrArg Complex.re hC
  have hre_int : (∫ θ in (0 : ℝ)..1, ((‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ s, c n * eAdd (θ * (n : ℝ))‖ ^ 2 := by
    rw [intervalIntegral.integral_ofReal]; simp
  rw [hre_int, Complex.ofReal_re] at hre
  exact hre

private lemma parseval_L2_bernstein (N : ℕ) (c : ℕ → ℂ) :
    let P : ℝ → ℂ := fun θ => ∑ n ∈ Finset.range N, c n * eAdd (θ * (n : ℝ))
    ∫ θ in (0 : ℝ)..1, ‖deriv P θ‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 := by
  intro P
  have hderiv_eq : ∀ θ : ℝ, deriv P θ =
      ∑ n ∈ Finset.range N, (c n * (2 * Real.pi * Complex.I * (n : ℂ))) * eAdd (θ * (n : ℝ)) := by
    intro θ
    have hterm : ∀ n ∈ Finset.range N,
        HasDerivAt (fun t : ℝ => c n * eAdd (t * (n : ℝ)))
          ((c n * (2 * Real.pi * Complex.I * (n : ℂ))) * eAdd (θ * (n : ℝ))) θ := by
      intro n _
      unfold eAdd
      have hc : HasDerivAt (fun t : ℝ => (t : ℂ) * (n : ℂ)) (n : ℂ) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const (n : ℂ)
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I : ℂ) * ((t * (n : ℝ) : ℝ) : ℂ))
          ((2 * Real.pi * Complex.I : ℂ) * (n : ℂ)) θ := by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hc.const_mul (2 * Real.pi * Complex.I : ℂ)
      have hexp := (h1.cexp).const_mul (c n)
      convert hexp using 1; ring
    exact (HasDerivAt.fun_sum hterm).deriv
  simp_rw [hderiv_eq]
  rw [parseval_trig_poly, parseval_trig_poly, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [norm_mul, mul_pow, mul_comm (‖c n‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  have hlt : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.1 hn).le
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlt (by positivity)) 2

/-- **Theorem 3 (`cantor_sidon_L4_exact_energy`) — Exact `L⁴` Energy for ANY Sidon Digit Set**:
For ANY base `g`, ANY nonempty Sidon digit set `D` with `∀ d ∈ D, 2 * d < g`, and ANY `L : ℕ`:
  `∫_0^1 ‖Φ_{g,D,L}(θ)‖^4 dθ = ((2 * |D| - 1) / |D|^3)^L`. -/
theorem cantor_sidon_L4_exact_energy {g : ℕ} {D : Finset ℕ} (hD2 : ∀ d ∈ D, 2 * d < g)
    (hDne : D.Nonempty) (hS : IsSidonSet D) (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖cantorFourier g D L θ‖ ^ 4 =
      ((2 * (D.card : ℝ) - 1) / ((D.card : ℝ) ^ 3)) ^ L := by
  have hD : ∀ d ∈ D, d < g := fun d hd => by have := hD2 d hd; omega
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  set N : ℕ := 2 * g ^ L
  set T2 := cantorSet g D L ×ˢ cantorSet g D L
  let c : ℕ → ℂ := fun m =>
    (((D.card : ℂ) ^ L)⁻¹) ^ 2 * (((T2.filter (fun p => p.1 + p.2 = m)).card : ℕ) : ℂ)
  have hP_eq : ∀ θ : ℝ, (cantorFourier g D L θ) ^ 2 =
      ∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ)) := by
    intro θ
    unfold cantorFourier; rw [mul_pow]
    have hsq : (∑ n ∈ cantorSet g D L, eAdd (θ * (n : ℝ))) ^ 2 =
        ∑ p ∈ T2, eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) := by
      rw [pow_two, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← eAdd_add]; congr 1; push_cast; ring
    rw [hsq]
    have hmaps : ∀ p ∈ T2, p.1 + p.2 ∈ Finset.range N := by
      intro p hp
      simp only [T2, Finset.mem_product] at hp
      have h1 := cantorSet_lt hD L p.1 hp.1
      have h2 := cantorSet_lt hD L p.2 hp.2
      rw [Finset.mem_range]; dsimp [N]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst : ∑ p ∈ T2.filter (fun p => p.1 + p.2 = m),
        eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) =
        (((T2.filter (fun p => p.1 + p.2 = m)).card : ℕ) : ℂ) * eAdd (θ * (m : ℝ)) := by
      have hrew : ∀ p ∈ T2.filter (fun p => p.1 + p.2 = m),
          eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) = eAdd (θ * (m : ℝ)) := by
        intro p hp; rw [(Finset.mem_filter.1 hp).2]
      rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]; dsimp [c]; ring
  have hnorm4 : ∀ θ : ℝ, ‖cantorFourier g D L θ‖ ^ 4 =
      ‖∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ))‖ ^ 2 := fun θ => by
    rw [← hP_eq θ, norm_pow, ← pow_mul]
  simp_rw [hnorm4]
  rw [parseval_trig_poly]
  have hsum_sq : (∑ m ∈ Finset.range N, ((T2.filter (fun p => p.1 + p.2 = m)).card : ℕ) ^ 2) =
      ((T2 ×ˢ T2).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    have hmaps4 : ∀ q ∈ (T2 ×ˢ T2).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2),
        q.1.1 + q.1.2 ∈ Finset.range N := by
      intro q hq
      have hq1 := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
      simp only [T2, Finset.mem_product] at hq1
      have h1 := cantorSet_lt hD L q.1.1 hq1.1
      have h2 := cantorSet_lt hD L q.1.2 hq1.2
      rw [Finset.mem_range]; dsimp [N]; omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps4]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hfib : ((T2 ×ˢ T2).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).filter
        (fun q => q.1.1 + q.1.2 = m) =
        (T2.filter (fun p => p.1 + p.2 = m)) ×ˢ (T2.filter (fun p => p.1 + p.2 = m)) := by
      ext ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, hm⟩; exact ⟨⟨h1, hm⟩, ⟨h2, heq.symm.trans hm⟩⟩
      · rintro ⟨⟨h1, hm1⟩, ⟨h2, hm2⟩⟩; exact ⟨⟨⟨h1, h2⟩, hm1.trans hm2.symm⟩, hm1⟩
    rw [hfib, Finset.card_product, sq]
  have hsum_c : ∑ m ∈ Finset.range N, ‖c m‖ ^ 2 =
      (((D.card : ℝ) ^ L)⁻¹ ^ 4) *
        ((((T2 ×ˢ T2).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℕ) : ℝ) := by
    have hpt : ∀ m ∈ Finset.range N,
        ‖c m‖ ^ 2 = (((D.card : ℝ) ^ L)⁻¹ ^ 4) * (((T2.filter (fun p => p.1 + p.2 = m)).card : ℝ) ^ 2) := by
      intro m _
      dsimp [c]
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_pow, Complex.norm_natCast, Complex.norm_natCast,
        mul_pow, ← pow_mul]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    congr 1
    exact_mod_cast hsum_sq
  rw [hsum_c, cantor_sidon_additive_energy hD2 hS L]
  have hcast : (((2 * D.card ^ 2 - D.card : ℕ) : ℝ)) = (D.card : ℝ) * (2 * (D.card : ℝ) - 1) := by
    have hle : D.card ≤ 2 * D.card ^ 2 := by nlinarith [hDne.card_pos]
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [Nat.cast_pow, hcast, mul_pow, div_pow, inv_pow, ← pow_mul]
  have hDne0 : (D.card : ℝ) ≠ 0 := hDpos.ne'
  rw [← pow_mul]
  field_simp [hDne0]
  calc ((D.card : ℝ) ^ L) * (2 * (D.card : ℝ) - 1) ^ L * ((D.card : ℝ) ^ (3 * L))
      = ((D.card : ℝ) ^ L * (D.card : ℝ) ^ (3 * L)) * (2 * (D.card : ℝ) - 1) ^ L := by ring
    _ = ((D.card : ℝ) ^ (L * 4)) * (2 * (D.card : ℝ) - 1) ^ L := by
        rw [← pow_add, show L + 3 * L = L * 4 by ring]

private lemma norm_cantorFourier_add_int {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g) (L : ℕ)
    (θ : ℝ) (m : ℤ) :
    ‖cantorFourier g D L (θ + (m : ℝ))‖ = ‖cantorFourier g D L θ‖ := by
  rw [cantorFourier_eq_prod hD L, cantorFourier_eq_prod hD L, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have harg : (g : ℝ) ^ j * (θ + (m : ℝ)) = (g : ℝ) ^ j * θ + ((((g ^ j : ℕ) : ℤ) * m : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, psiD_add_int]

private lemma norm_cantorFourier_le_prod_blocks {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    (hDne : D.Nonempty) {R K L : ℕ} (hKL : K * L ≤ R) (θ : ℝ) :
    ‖cantorFourier g D R θ‖ ≤
      ∏ k ∈ Finset.range K, ‖cantorFourier g D L ((g : ℝ) ^ (k * L) * θ)‖ := by
  have hadd : ∀ A B : ℕ, ‖cantorFourier g D (A + B) θ‖ =
      ‖cantorFourier g D A θ‖ * ‖cantorFourier g D B ((g : ℝ) ^ A * θ)‖ := by
    intro A B
    rw [cantorFourier_eq_prod hD (A + B), cantorFourier_eq_prod hD A,
      cantorFourier_eq_prod hD B, norm_prod, norm_prod, norm_prod]
    induction B with
    | zero => simp
    | succ b ihb =>
      rw [show A + (b + 1) = (A + b) + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        ihb, mul_assoc]
      have harg : (g : ℝ) ^ (A + b) * θ = (g : ℝ) ^ b * ((g : ℝ) ^ A * θ) := by rw [pow_add]; ring
      rw [harg]
  refine (cantorFourier_split_norm_le hD hDne hKL θ).trans (le_of_eq ?_)
  clear hKL
  induction K with
  | zero => simp [cantorFourier_eq_prod hD 0]
  | succ K ih =>
    rw [show (K + 1) * L = K * L + L by ring, hadd, ih, Finset.prod_range_succ]

private lemma prod_le_avg_pow {K : ℕ} (hK : 1 ≤ K) (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.range K, 0 ≤ f k) :
    ∏ k ∈ Finset.range K, f k ≤ (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, (f k) ^ K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_w : ∑ _k ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
    simp [Finset.sum_const, div_eq_mul_inv, mul_inv_cancel₀ hKpos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range K)
    (fun _ => (1 / (K : ℝ))) (fun k => (f k) ^ K)
    (fun _ _ => by positivity) hsum_w (fun k hk => pow_nonneg (hf k hk) K)
  have hlhs : ∏ k ∈ Finset.range K, ((f k) ^ K) ^ (1 / (K : ℝ)) = ∏ k ∈ Finset.range K, f k := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [← Real.rpow_natCast (f k) K, ← Real.rpow_mul (hf k hk)]
    have h1 : (K : ℝ) * (1 / (K : ℝ)) = 1 := by field_simp [hKpos.ne']
    rw [h1, Real.rpow_one]
  rw [hlhs, ← Finset.mul_sum] at hamgm
  exact hamgm

/-- **Theorem 4 (`cantor_sidon_mod_k4_parseval_bound`) — Universal `K = 4` Parseval Bound for Sidon Digit Sets**:
For ANY base `g ≥ 2`, ANY nonempty Sidon digit set `D` with `∀ d ∈ D, 2 * d < g`, ANY modulus
`d ≥ 2` with `gcd(g, d) = 1`, and ANY `4 * L ≤ R`:
  `|#{x ∈ 𝒜_{g,D}(R) : d ∣ x} - |D|^R / d| ≤
      (|D|^R / d) * (d * ((2|D| - 1)/|D|^3)^L + 8 π * g^L * ((2|D| - 1)/|D|^3)^L)`. -/
theorem cantor_sidon_mod_k4_parseval_bound {g : ℕ} {D : Finset ℕ} (hg : 2 ≤ g)
    (hD2 : ∀ x ∈ D, 2 * x < g) (hDne : D.Nonempty) (hS : IsSidonSet D)
    {d R L : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime g d) (h4L : 4 * L ≤ R) :
    |(((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((D.card : ℝ) ^ R) / (d : ℝ)| ≤
      (((D.card : ℝ) ^ R) / (d : ℝ)) *
        ((d : ℝ) * ((2 * (D.card : ℝ) - 1) / ((D.card : ℝ) ^ 3)) ^ L +
          8 * Real.pi * ((g : ℝ) ^ L) * ((2 * (D.card : ℝ) - 1) / ((D.card : ℝ) ^ 3)) ^ L) := by
  have hD : ∀ x ∈ D, x < g := fun x hx => by have := hD2 x hx; omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hDpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDne.card_pos
  have hmR_ne : ((D.card : ℂ) ^ R) ≠ 0 := pow_ne_zero R (by exact_mod_cast hDpos.ne')
  have hfourier : |(((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
      ((D.card : ℝ) ^ R) / (d : ℝ)| ≤
      (((D.card : ℝ) ^ R) / (d : ℝ)) *
        ∑ a ∈ Finset.Ico (1 : ℕ) d, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ := by
    have hcard_C : ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
        (((D.card : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.range d, cantorFourier g D R ((a : ℝ) / (d : ℝ)) := by
      have h1 : ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) : ℂ) =
          ((d : ℂ)⁻¹) * ∑ x ∈ cantorSet g D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) := by
        have hinner : ∀ x ∈ cantorSet g D R,
            ∑ a ∈ Finset.range d, eAdd ((a : ℝ) * (x : ℝ) / (d : ℝ)) =
              if d ∣ x then (d : ℂ) else 0 := fun x _ => by
          have h := char_orth_mod (by omega : 1 ≤ d) (x : ℤ)
          simpa only [Int.cast_natCast, Int.natCast_dvd_natCast] using h
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_left_comm, inv_mul_cancel₀ (by exact_mod_cast hdpos.ne'), mul_one]
        norm_cast
      rw [h1, Finset.sum_comm, div_eq_mul_inv, mul_comm ((D.card : ℂ) ^ R), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold cantorFourier
      rw [← mul_assoc, mul_inv_cancel₀ hmR_ne, one_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1; ring
    have hrange_split : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Ico 1 d := by simp
    have hPhi0 : cantorFourier g D R (((0 : ℕ) : ℝ) / (d : ℝ)) = 1 := by
      unfold cantorFourier
      rw [Nat.cast_zero, zero_div]
      have hterm : ∀ x ∈ cantorSet g D R, eAdd (0 * (x : ℝ)) = 1 := fun _ _ => by simp [eAdd_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_cantorSet hD R, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ hmR_ne
    have hdiff_C : ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((D.card : ℝ) ^ R) / (d : ℝ) : ℂ) =
        (((D.card : ℂ) ^ R) / (d : ℂ)) *
          ∑ a ∈ Finset.Ico 1 d, cantorFourier g D R ((a : ℝ) / (d : ℝ)) := by
      rw [hcard_C, hrange_split, Finset.sum_insert h0_not, hPhi0, mul_add, mul_one]
      push_cast; ring
    have hnorm_eq : |(((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
        ((D.card : ℝ) ^ R) / (d : ℝ)| =
        ‖((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((D.card : ℝ) ^ R) / (d : ℝ) : ℂ)‖ := by
      have hcast : (((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((D.card : ℝ) ^ R) / (d : ℝ) : ℝ) : ℂ) =
          ((((cantorSet g D R).filter (fun x : ℕ => d ∣ x)).card : ℝ) -
          ((D.card : ℝ) ^ R) / (d : ℝ) : ℂ) := by push_cast; rfl
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hdiff_C, norm_mul, norm_div, Complex.norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  set S_idx := Finset.Ico (1 : ℕ) d
  have hpow_bij : ∀ (m : ℕ), ∑ a ∈ S_idx, ‖cantorFourier g D L (((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ ^ 4 =
      ∑ a ∈ S_idx, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ 4 := by
    intro m
    have hcopM : Nat.Coprime (g ^ m) d := hcop.pow_left m
    have hinv : ∀ a ∈ S_idx, (g ^ m * a) % d ∈ S_idx := by
      intro a ha; simp only [S_idx, Finset.mem_Ico] at ha ⊢
      refine ⟨?_, Nat.mod_lt _ (by omega)⟩
      by_contra h0; push Not at h0
      have hdvd : d ∣ g ^ m * a := Nat.dvd_of_mod_eq_zero (by omega)
      have hda : d ∣ a := hcopM.symm.dvd_of_dvd_mul_left hdvd
      have := Nat.le_of_dvd (by omega) hda; omega
    have hinj : Set.InjOn (fun a : ℕ => (g ^ m * a) % d) ↑S_idx := by
      intro a ha b hb heq
      have ha_lt : a < d := (Finset.mem_Ico.1 ha).2
      have hb_lt : b < d := (Finset.mem_Ico.1 hb).2
      have hab : a ≡ b [MOD d] := Nat.ModEq.cancel_left_of_coprime hcopM.symm heq
      rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab; exact hab
    have hmod_eq : ∀ a ∈ S_idx,
        ‖cantorFourier g D L (((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)))‖ =
          ‖cantorFourier g D L ((((g ^ m * a) % d : ℕ) : ℝ) / (d : ℝ))‖ := by
      intro a _
      set q : ℕ := g ^ m * a / d
      set r : ℕ := (g ^ m * a) % d
      have hdiv : d * q + r = g ^ m * a := Nat.div_add_mod (g ^ m * a) d
      have h1 : ((g : ℝ) ^ m) * (a : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by
        have h0 : ((g ^ m * a : ℕ) : ℝ) = ((d * q + r : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
        push_cast at h0; linarith
      have hR : ((g : ℝ) ^ m) * ((a : ℝ) / (d : ℝ)) = ((r : ℝ) / (d : ℝ)) + ((q : ℤ) : ℝ) := by
        have hqZ : ((q : ℤ) : ℝ) = (q : ℝ) := by norm_cast
        rw [hqZ]; field_simp [hdpos.ne']; linarith
      rw [hR, norm_cantorFourier_add_int hD L]
    rw [Finset.sum_congr rfl fun a ha => by rw [hmod_eq a ha]]
    have himg : S_idx.image (fun a : ℕ => (g ^ m * a) % d) = S_idx := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hinv) ?_
      rw [Finset.card_image_of_injOn hinj]
    rw [← Finset.sum_image (f := fun b : ℕ => ‖cantorFourier g D L ((b : ℝ) / (d : ℝ))‖ ^ 4) hinj, himg]
  have h4block : ∑ a ∈ S_idx, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
      ∑ a ∈ S_idx, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ 4 := by
    have hpt : ∑ a ∈ S_idx, ‖cantorFourier g D R ((a : ℝ) / (d : ℝ))‖ ≤
        ∑ a ∈ S_idx, (1 / (4 : ℝ)) *
          ∑ k ∈ Finset.range 4, ‖cantorFourier g D L ((g : ℝ) ^ (k * L) * ((a : ℝ) / (d : ℝ)))‖ ^ 4 :=
      Finset.sum_le_sum fun a _ =>
        (norm_cantorFourier_le_prod_blocks hD hDne h4L _).trans
          (prod_le_avg_pow (K := 4) (by omega) _ fun _ _ => norm_nonneg _)
    refine hpt.trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ => hpow_bij (k * L), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  refine (hfourier.trans (mul_le_mul_of_nonneg_left h4block (by positivity))).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set δ : ℝ := 1 / (d : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let P_cf : ℝ → ℂ := fun θ => (cantorFourier g D L θ) ^ 2
  let f : ℝ → ℂ := fun θ => (cantorFourier g D L θ) ^ 4
  have hsmooth_cf : ContDiff ℝ 1 (cantorFourier g D L) := by
    unfold cantorFourier eAdd
    refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
    exact Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)))
  have hsmooth_P : ContDiff ℝ 1 P_cf := hsmooth_cf.pow 2
  have hsmooth : ContDiff ℝ 1 f := hsmooth_cf.pow 4
  set N : ℕ := 2 * g ^ L
  let T2 := cantorSet g D L ×ˢ cantorSet g D L
  let c : ℕ → ℂ := fun m =>
    (((D.card : ℂ) ^ L)⁻¹) ^ 2 * (((T2.filter (fun p => p.1 + p.2 = m)).card : ℕ) : ℂ)
  have hP_eq : ∀ θ : ℝ, P_cf θ = ∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ)) := by
    intro θ
    dsimp [P_cf]; unfold cantorFourier; rw [mul_pow]
    have hsq : (∑ n ∈ cantorSet g D L, eAdd (θ * (n : ℝ))) ^ 2 =
        ∑ p ∈ T2, eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) := by
      rw [pow_two, Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← eAdd_add]; congr 1; push_cast; ring
    rw [hsq]
    have hmaps : ∀ p ∈ T2, p.1 + p.2 ∈ Finset.range N := by
      intro p hp
      simp only [T2, Finset.mem_product] at hp
      have h1 := cantorSet_lt hD L p.1 hp.1
      have h2 := cantorSet_lt hD L p.2 hp.2
      rw [Finset.mem_range]; dsimp [N]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hconst : ∑ p ∈ T2.filter (fun p => p.1 + p.2 = m),
        eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) =
        (((T2.filter (fun p => p.1 + p.2 = m)).card : ℕ) : ℂ) * eAdd (θ * (m : ℝ)) := by
      have hrew : ∀ p ∈ T2.filter (fun p => p.1 + p.2 = m),
          eAdd (θ * (((p.1 + p.2 : ℕ) : ℝ))) = eAdd (θ * (m : ℝ)) := by
        intro p hp; rw [(Finset.mem_filter.1 hp).2]
      rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]; dsimp [c]; ring
  have hbern := parseval_L2_bernstein N c
  have hP_fun : P_cf = (fun θ => ∑ m ∈ Finset.range N, c m * eAdd (θ * (m : ℝ))) := funext hP_eq
  rw [← hP_fun] at hbern
  set E4 : ℝ := ((2 * (D.card : ℝ) - 1) / ((D.card : ℝ) ^ 3)) ^ L
  have hP_L2 : ∫ θ in (0 : ℝ)..1, ‖P_cf θ‖ ^ 2 = E4 := by
    have hpt : ∀ θ : ℝ, ‖P_cf θ‖ ^ 2 = ‖cantorFourier g D L θ‖ ^ 4 := fun θ => by
      dsimp [P_cf]; rw [norm_pow, ← pow_mul]
    simp_rw [hpt]; exact cantor_sidon_L4_exact_energy hD2 hDne hS L
  dsimp only at hbern; rw [hP_L2] at hbern
  let frac : ℕ → ℝ := fun a => (a : ℝ) / (d : ℝ)
  have hinj : Set.InjOn frac ↑S_idx := by
    intro a _ b _ heq; dsimp [frac] at heq
    exact_mod_cast (div_left_inj₀ hdpos.ne').1 heq
  set S : Finset ℝ := S_idx.image frac
  have hmem : ∀ x ∈ S, δ / 2 ≤ x ∧ x ≤ 1 - δ / 2 := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨a, ha, rfl⟩ := hx
    simp only [S_idx, Finset.mem_Ico] at ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
    have ha2 : (a : ℝ) ≤ (d : ℝ) - 1 := by
      have : (a : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast ha.2
      linarith
    constructor
    · dsimp [δ, frac]; rw [div_div, div_le_div_iff₀ (by positivity) hdpos]; nlinarith
    · dsimp [δ, frac]; rw [div_div, le_sub_iff_add_le, div_add_div _ _ hdpos.ne' (by positivity),
        div_le_one (by positivity)]; nlinarith
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y| := by
    intro x hx y hy hne; rw [Finset.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, rfl⟩ := hy
    have hab : (a : ℤ) - (b : ℤ) ≠ 0 := by
      intro h0; apply hne; dsimp [frac]; congr 1; exact_mod_cast (by omega : a = b)
    have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast Int.one_le_abs hab
    dsimp [δ, frac]; rw [← sub_div, abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hge1 hdpos.le
  have hsg := sobolev_gallagher_well_spaced hsmooth hδ_pos S hmem hsep
  have hsum_eq : ∑ a ∈ S_idx, ‖cantorFourier g D L ((a : ℝ) / (d : ℝ))‖ ^ 4 =
      ∑ x ∈ S, ‖f x‖ := by
    rw [Finset.sum_image (f := fun x => ‖f x‖) hinj]
    refine Finset.sum_congr rfl fun a _ => by simp [f, frac]
  have hint_f : ∫ θ in (0 : ℝ)..1, ‖f θ‖ = E4 := by
    have : ∀ θ : ℝ, ‖f θ‖ = ‖cantorFourier g D L θ‖ ^ 4 := fun θ => by simp [f]
    simp_rw [this]; exact cantor_sidon_L4_exact_energy hD2 hDne hS L
  have hint_df : ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖ ≤ 8 * Real.pi * ((g : ℝ) ^ L) * E4 := by
    set B : ℝ := 2 * Real.pi * (N : ℝ)
    have hBpos : 0 < B := by dsimp [B, N]; positivity
    have hf_eq_P2 : f = P_cf ^ 2 := by ext θ; dsimp [f, P_cf]; ring
    have hpt : ∀ θ : ℝ, ‖deriv f θ‖ ≤ B * ‖P_cf θ‖ ^ 2 + (1 / B) * ‖deriv P_cf θ‖ ^ 2 := by
      intro θ
      have hP : HasDerivAt P_cf (deriv P_cf θ) θ := (hsmooth_P.differentiable (by simp) θ).hasDerivAt
      have hpow : HasDerivAt f ((2 : ℂ) * P_cf θ * deriv P_cf θ) θ := by
        rw [hf_eq_P2]; convert HasDerivAt.pow hP 2 using 1; ring
      rw [hpow.deriv, norm_mul, norm_mul, Complex.norm_ofNat]
      set u := ‖P_cf θ‖
      set v := ‖deriv P_cf θ‖
      have hsq : 0 ≤ (Real.sqrt B * u - (1 / Real.sqrt B) * v) ^ 2 := sq_nonneg _
      have hsb : Real.sqrt B ^ 2 = B := Real.sq_sqrt hBpos.le
      have hsb_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.2 hBpos).ne'
      have hcross : (Real.sqrt B * u) * ((1 / Real.sqrt B) * v) = u * v := by field_simp [hsb_ne]
      have hsq2 : ((1 / Real.sqrt B) * v) ^ 2 = (1 / B) * v ^ 2 := by rw [mul_pow, one_div_pow, hsb]
      nlinarith [hsq, hsb, hcross, hsq2]
    have hcont_df : Continuous (fun θ => ‖deriv f θ‖) := (hsmooth.continuous_deriv (by simp)).norm
    have hcont_t1 : Continuous (fun θ => B * ‖P_cf θ‖ ^ 2) :=
      continuous_const.mul (hsmooth_P.continuous.norm.pow 2)
    have hcont_t2 : Continuous (fun θ => (1 / B) * ‖deriv P_cf θ‖ ^ 2) :=
      continuous_const.mul ((hsmooth_P.continuous_deriv (by simp)).norm.pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
      (hcont_df.intervalIntegrable 0 1) ((hcont_t1.add hcont_t2).intervalIntegrable 0 1) (fun θ _ => hpt θ)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hcont_t1.intervalIntegrable 0 1) (hcont_t2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hP_L2] at hmono
    have hB_val : B = 4 * Real.pi * ((g : ℝ) ^ L) := by dsimp [B, N]; push_cast; ring
    calc ∫ θ in (0 : ℝ)..1, ‖deriv f θ‖
        ≤ B * E4 + (1 / B) * (B ^ 2 * E4) :=
          hmono.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbern (by positivity)))
      _ = 2 * B * E4 := by field_simp [hBpos.ne']; ring
      _ = 8 * Real.pi * ((g : ℝ) ^ L) * E4 := by rw [hB_val]; ring
  have hinv_δ : 1 / δ = (d : ℝ) := by dsimp [δ]; field_simp [hdpos.ne']
  rw [hsum_eq]; rw [hinv_δ, hint_f] at hsg
  exact hsg.trans (add_le_add le_rfl hint_df)

/-! ## Section 3: Concrete S008 Sub-Half & Summit Sidon Certificates -/

/-- **Theorem 5 (`s008_sidon_summit_certificates`)**:
1. Concrete Singer Sidon set `D = {0, 1, 4, 6}` in base `g = 25`:
   - `IsSidonSet {0, 1, 4, 6}` and zero-carry `∀ d ∈ {0, 1, 4, 6}, 2 * d < 25`;
   - Sub-half dimension `d_B = log₂₅ 4 < 1/2` (`4^2 = 16 < 25`), R3 total `< 3/4`;
   - Sub-half `K = 4` energy `β_4 = log₂₅(64/7) > 1/2` (`64^2 = 4096 > 1225 = 25 * 7^2`), giving
     unconditional `K = 4` Type I level `θ_4 = (1/4) log₂₅(64/7) = 0.17187 > 0`.
2. **S008 Summit Sidon Threshold** (`m = 50, g = 1168827`):
   - Strictly below Li's `43/67` Summit record: `(1 + log_g 50) / 2 < 43/67` (`50^{67} < 1168827^{19}`);
   - Crosses `σ_4 < 1/2` (`β_4 > 1/2`): `50^6 = 15625000000 > 11455673427 = 1168827 * 99^2`,
     yielding unconditional `K = 4` Type I level `θ_4 = (1/4) log_g(50^3 / 99) = 0.12778 > 0`. -/
theorem s008_sidon_summit_certificates :
    IsSidonSet ({0, 1, 4, 6} : Finset ℕ) ∧
    (∀ d ∈ ({0, 1, 4, 6} : Finset ℕ), 2 * d < 25) ∧
    (4 : ℕ) ^ 2 < 25 ∧
    (64 : ℕ) ^ 2 > 25 * 7 ^ 2 ∧
    (50 : ℕ) ^ 67 < 1168827 ^ 19 ∧
    (50 : ℕ) ^ 6 > 1168827 * 99 ^ 2 := by
  refine ⟨by simp [IsSidonSet], by simp, by norm_num, by norm_num, by norm_num, by norm_num⟩

end S008SidonKBlock

#print axioms S008SidonKBlock.sidon_additive_energy
#print axioms S008SidonKBlock.cantor_sidon_additive_energy
#print axioms S008SidonKBlock.cantor_sidon_L4_exact_energy
#print axioms S008SidonKBlock.cantor_sidon_mod_k4_parseval_bound
#print axioms S008SidonKBlock.s008_sidon_summit_certificates
