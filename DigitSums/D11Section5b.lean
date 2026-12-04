import Mathlib
import DigitSums.D11Section5Fix

/-!
# D11 (level 1/2 paper), §§4–5: discharging hypotheses of the §5.3 assembly

Paper: `papers/D11-level-half/level_half.tex` (staged text of round 4), anchored on labels:
eq:rho1_def, eq:cs_outer, Lemma `lem:diag_g0`, Proposition `prop:k2_universal` (eq:k2_bound),
Propositions `prop:coupled_j3` and `prop:coupled_j2`, §5.1 (carry-bad set, eq:carry_total),
§5.3 and eq:explicit_eta, Theorem `thm:bilinear_typeII`. Work package A9. Imports
`D11Section5Fix` (and through it `D11Section5`, `D11Quadrants5`, …, `D11Params`, `D11Coupled`,
`ErdosTuran`, `ClassicalIneq`); no file is edited.

* Part 1. **The floor bounds behind `hrate`** (eq:rho1_def): with `ρ = ⌊0.02δL⌋`,
  `ρ₁ = min(⌊0.0005δL⌋, ⌊¼η_Gow ρ⌋)` defined literally, `X^{mrate} ≤ g^{1+η/4} g^{ρ₁}` is proved
  (`hrate_of_floors`), and `offdiag_assembly'` is restated without `hrate` (`offdiag_assembly_floors`).
* Part 2. **The carry-bad set of §5.1** on the off-diagonal box, for `i = 1` and `i = 2`
  (`carry_bad1_rpow`, `carry_bad2_rpow`, the swap `k₁ ↔ k₂` of the box), and the union over the
  windows `j` and `i ∈ {1,2}` (`carry_bad_union`).
* Part 3. **The `j`-bad and `2`-bad sets** (`prop:coupled_j3`, `prop:coupled_j2`) on the box: the
  "multiplying and summing over `m'`" step as a fibred union bound on the box (`fibred_bad`), the
  multiplicity of `U = q(d)k₁/S₁` over pairs (`card_pairs_over_U`), the `k₁`-count of
  `prop:coupled_j2` per modulus (`j2_k1_box`), the sum over `K₂` (`j2_sum`), and the `2`-bad bound
  in the shape the assembly takes (`twobad_box`).
* Part 4. **eq:k2_bound, third bullet (Quadrant D)**: the residue count
  `(L/M + 1)(2γM + 1)` (`k2_quadD_count`), and the second bullet in the shape of eq:k2_bound
  (`k2_monotone_bullet`).
* Part 5. **The sum over `g₀` and the dyadic boxes, and the Type II bound** (`offdiag_sum_g0`,
  `S_sq_box`, `typeII_from_boxes`).
* Part 6. The good-tuple chain (eq:weyl_cube, carry buffers, Koksma–Hlawka, Gowers closure) as a
  named `Prop` quoting the paper.

No published theorem is taken as a hypothesis.
-/

namespace DigitSums
namespace D11Section5b

open Finset
open DigitSums.D11 DigitSums.D11Quadrants5 DigitSums.D11Section5 DigitSums.D11Section5Fix

noncomputable section

/-! ## Part 1. The floor bounds of eq:rho1_def, and `hrate` discharged -/

/-- `L = log_g X`. -/
def Lg (g X : ℝ) : ℝ := Real.log X / Real.log g

/-- `ρ := ⌊0.02δL⌋` (eq:params_win). -/
def rhoN (g X δ : ℝ) : ℕ := ⌊0.02 * δ * Lg g X⌋₊

/-- `⌊0.0005δL⌋`, the first entry of eq:rho1_def. -/
def F1 (g X δ : ℝ) : ℕ := ⌊0.0005 * δ * Lg g X⌋₊

/-- `⌊¼η_Gow ρ⌋`, the second entry of eq:rho1_def (`η = η_Gow(g,b,s_max+2)`). -/
def F2 (g X δ η : ℝ) : ℕ := ⌊1 / 4 * η * (rhoN g X δ : ℝ)⌋₊

/-- **eq:rho1_def**: `ρ₁ := min(⌊0.0005δL⌋, ⌊¼η_Gow(g,b,s_max+2)ρ⌋)`. -/
def rho1 (g X δ η : ℝ) : ℕ := min (F1 g X δ) (F2 g X δ η)

lemma Lg_nonneg {g X : ℝ} (hg : 1 < g) (hX : 1 ≤ X) : 0 ≤ Lg g X :=
  div_nonneg (Real.log_nonneg hX) (Real.log_pos hg).le

/-- Paper: D11 eq:rho1_def and eq:params_win. **The floor bounds are theorems**:
`ρ ≥ 0.02δL − 1`, `⌊0.0005δL⌋ ≥ 0.0005δL − 1`, `⌊¼ηρ⌋ ≥ ηρ/4 − 1`, in the form taken by
`D11Section5Fix.rate_from_floors`. -/
theorem floor_bounds {g X δ η : ℝ} (hg : 1 < g) (hX : 1 ≤ X) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    0.02 * (δ * Lg g X) - 1 ≤ (rhoN g X δ : ℝ) ∧
    0.0005 * (δ * Lg g X) - 1 ≤ (F1 g X δ : ℝ) ∧
    η * (rhoN g X δ : ℝ) / 4 - 1 ≤ (F2 g X δ η : ℝ) := by
  have hL := Lg_nonneg hg hX
  refine ⟨?_, ?_, ?_⟩
  · have h := Nat.sub_one_lt_floor (0.02 * δ * Lg g X)
    unfold rhoN; nlinarith
  · have h := Nat.sub_one_lt_floor (0.0005 * δ * Lg g X)
    unfold F1; nlinarith
  · have h := Nat.sub_one_lt_floor (1 / 4 * η * (rhoN g X δ : ℝ))
    unfold F2; nlinarith

/-- Paper: D11 eq:rho1_def; the link between `ρ₁` and `X` used in §5.3. **`hrate` holds with
`ρ₁` as defined**: `X^{min(0.0005δ, ¼η·0.02δ)} ≤ g^{1+η/4}·g^{ρ₁}`. -/
theorem hrate_of_floors {g X δ η : ℝ} (hg : 1 < g) (hX : 1 ≤ X) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    X ^ (mrate δ η) ≤ g ^ (1 + η / 4) * g ^ ((rho1 g X δ η : ℕ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := floor_bounds hg hX hδ hη
  have := rate_from_floors (ρ := (rhoN g X δ : ℝ)) hg hX hη h1 h2 h3
  unfold rho1
  rw [Nat.cast_min]
  exact this

lemma one_le_A {g η : ℝ} (hg : 1 < g) (hη : 0 ≤ η) : 1 ≤ g ^ (1 + η / 4) :=
  Real.one_le_rpow hg.le (by positivity)

open scoped Classical in
/-- **`offdiag_assembly'` with `hrate` discharged** (Paper: D11 §5.3, the paragraph before
eq:explicit_eta, with `ρ₁` as in eq:rho1_def). Same conclusion as
`D11Section5Fix.offdiag_assembly'` with `A = g^{1+η_Gow/4}`; the hypotheses on `ρ₁` are gone. -/
theorem offdiag_assembly_floors {α ι : Type*} (𝒯 : Finset α) (S : α → ℝ) (T V : ℝ) (hT0 : 0 ≤ T)
    (hST : ∀ τ ∈ 𝒯, S τ ≤ T) (hV : (𝒯.card : ℝ) ≤ V)
    {X g δ η : ℝ} (s : ℕ) (hX : 1 ≤ X) (hg : 2 ≤ g) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hs : s ≤ smax δ)
    (I : Finset ι) (Bad : ι → Finset α) (C c : ι → ℝ) (hC : ∀ i ∈ I, 0 ≤ C i)
    (hc : ∀ i ∈ I, 0.0005 ≤ c i)
    (hBad : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ C i * X ^ (-(c i * δ)) * V)
    (Bad₂ : Finset α) (C₂ Λ C₂' : ℝ) (hC₂ : 0 ≤ C₂) (hΛ : 0 ≤ Λ) (hC₂' : 0 ≤ C₂')
    (hBad₂ : ((Bad₂.card : ℕ) : ℝ) ≤
      (C₂ * Λ * (2 : ℝ) ^ (-((rho1 g X δ η : ℕ) : ℝ)) + C₂' * X ^ (-(1.9 * δ))) * V)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hgood : ∀ τ ∈ 𝒯, (∀ i ∈ I, τ ∉ Bad i) → τ ∉ Bad₂ →
      S τ ≤ T * (C₀ * g ^ (-(((rho1 g X δ η : ℕ) : ℝ) / 2 ^ (s + 2))))) :
    ∑ τ ∈ 𝒯, S τ ≤
      (∑ i ∈ I, C i + C₂' + g ^ (1 + η / 4) * (C₂ * Λ + C₀)) *
        X ^ (-(2 * etaII' g δ η)) * T * V :=
  offdiag_assembly' 𝒯 S T V hT0 hST hV s hX hg hδ hη hs (one_le_A (by linarith) hη)
    (hrate_of_floors (by linarith) hX hδ.le hη) I Bad C c hC hc hBad Bad₂ C₂ Λ C₂' hC₂ hΛ hC₂'
    hBad₂ C₀ hC₀ hgood

/-! ## Part 2. The carry-bad set of §5.1 on the off-diagonal box -/

open scoped Classical in
/-- **The carry-bad set of §5.1, item 2, for `i = 1`, on the box, in exponents** (Paper: D11 §5.1,
item 2: "A tuple is carry-bad if `‖hξ_i/g^{b_j'}‖ ≤ X^{-9.80δ}` for some `1 ≤ h ≤ H_co`").
`D11Section5.j0_box` with `N = 1`, `G = g^{b_j'}`, `Δ = X^{-9.8δ}`, `H = H_co ≤ X^{0.2δ}`; the
period window `P₀ ≤ g^{b_j'}/gcd(h, g^{b_j'}) ≤ ℓ_U` with `1/P₀ ≤ X^{-7.7δ}` (the paper's
`P ≥ g^{b_j'}/H_co ≥ g^{-9}X^{7.8δ}`), `1/ℓ_U ≤ X^{-7.7δ}`. Bad tuples (over all `1 ≤ |h| ≤ H`)
`≤ 18λX^{3(b+η)}X^{-7.5δ}·vol`. The paper's per-`(j,i)` density is `O(X^{-9.8δ+0.2δ+o(1)})`
because it removes the class `c = 0`; here the class `c = 0` is kept and costs `X^{-7.5δ}`. This
is weaker than the printed `O_s(X^{-9.59δ})` but far above the threshold `0.0005δ` of the assembly. -/
theorem carry_bad1_rpow (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (hnm : mmin ≤ n) (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (hq0 : ∀ d ∈ D, q d ≠ 0)
    (hqdvd : ∀ d ∈ D, d.1 ∣ q d ∧ d.2.1 ∣ q d ∧ d.2.2 ∣ q d)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (Ulo ℓU : ℝ) (hℓU : 0 < ℓU)
    (hU : ∀ τ ∈ 𝒯, Ulo ≤ ((q τ.1 * τ.2.1 : ℤ) : ℝ) ∧ ((q τ.1 * τ.2.1 : ℤ) : ℝ) ≤ Ulo + ℓU)
    (G : ℤ) (hG : 0 < G) (H : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hP : ∀ h ∈ Icc (1 : ℤ) H, P₀ ≤ ((G / (Int.gcd (h * 1) G : ℤ) : ℤ) : ℝ) ∧
      ((G / (Int.gcd (h * 1) G : ℤ) : ℤ) : ℝ) ≤ ℓU)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : ℓU ≤ lam * D.card * ((n : ℝ) + 1))
    {X δ η b : ℝ} (hX : 1 ≤ X) (hη : 0 < η) (hC : Cdiv η ≤ X ^ b)
    (hUX : ∀ τ ∈ 𝒯, |((q τ.1 * τ.2.1 : ℤ) : ℝ)| ≤ X)
    (hH : (H : ℝ) ≤ X ^ (0.2 * δ)) (hΔX : Δ ≤ X ^ (-9.8 * δ))
    (hPX : 1 / P₀ ≤ X ^ (-7.7 * δ)) (hℓX : 1 / ℓU ≤ X ^ (-7.7 * δ)) (hδ : 0 ≤ δ) :
    ((𝒯.filter fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * 1 * (q τ.1 * τ.2.1) : ℤ) : ℝ) / G)).card : ℝ) ≤
      18 * lam * X ^ (3 * (b + η)) * X ^ (-7.5 * δ) * vol D m n := by
  have hX0 : 0 < X := by linarith
  have hTm : ∀ τ ∈ 𝒯, ((q τ.1 * τ.2.1).natAbs.divisors.card : ℝ) ≤ X ^ (b + η) := by
    intro τ hτ
    obtain ⟨hd, ⟨a1, _⟩, _, _, _⟩ := mem_boxT.mp (h𝒯 hτ)
    have hne : q τ.1 * τ.2.1 ≠ 0 := mul_ne_zero (hq0 _ hd) (by omega)
    have h1 : 1 ≤ (q τ.1 * τ.2.1).natAbs := Int.natAbs_pos.mpr hne
    have h2 : (((q τ.1 * τ.2.1).natAbs : ℕ) : ℝ) ≤ X ^ (1 : ℝ) := by
      rw [Real.rpow_one, Nat.cast_natAbs, Int.cast_abs]; exact hUX τ hτ
    have := tau_le_rpow h1 hX hη zero_le_one h2 hC
    rwa [one_mul] at this
  have key := j0_box D q m K₀ n hK₀ mmin hmmin hm hnm hD hq0 hqdvd 𝒯 h𝒯 Ulo ℓU hℓU hU 1 G hG H Δ hΔ
    P₀ hP₀ hP (X ^ (b + η)) (by positivity) hTm lam hlam0 hlam
  refine le_trans key ?_
  have hvol0 : 0 ≤ vol D m n := by
    unfold vol; refine sum_nonneg fun d hd => ?_
    have : (0 : ℝ) < m d := lt_of_lt_of_le hmmin (hm d hd).1
    positivity
  have h98 : X ^ (-9.8 * δ) ≤ X ^ (-7.7 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by nlinarith)
  have hw : 4 * Δ + 1 / P₀ + 1 / ℓU ≤ 6 * X ^ (-7.7 * δ) := by linarith
  have hcube : (X ^ (b + η)) ^ 3 = X ^ (3 * (b + η)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
  calc 3 * (X ^ (b + η)) ^ 3 * lam * H * (4 * Δ + 1 / P₀ + 1 / ℓU) * vol D m n
      ≤ 3 * (X ^ (b + η)) ^ 3 * lam * X ^ (0.2 * δ) * (6 * X ^ (-7.7 * δ)) * vol D m n := by
        gcongr
    _ = 18 * lam * X ^ (3 * (b + η)) * (X ^ (0.2 * δ) * X ^ (-7.7 * δ)) * vol D m n := by
        rw [hcube]; ring
    _ = 18 * lam * X ^ (3 * (b + η)) * X ^ (-7.5 * δ) * vol D m n := by
        rw [← Real.rpow_add hX0]; ring_nf

/-- The swap `k₁ ↔ k₂` of a tuple. -/
def sw (τ : Tup) : Tup := (τ.1, τ.2.2, τ.2.1)

lemma sw_sw (τ : Tup) : sw (sw τ) = τ := rfl

lemma sw_injective : Function.Injective sw := fun a b h => by
  have := congrArg sw h; simpa [sw_sw] using this

/-- The off-diagonal box is symmetric under `k₁ ↔ k₂` (the paper's "use the symmetry
`k₁ ↔ k₂` of the tuple set"). -/
lemma sw_mem_boxT {D : Finset (ℤ × ℤ × ℤ)} {m : ℤ × ℤ × ℤ → ℤ} {K₀ : ℤ} {n : ℕ} {τ : Tup}
    (h : τ ∈ boxT D m K₀ n) : sw τ ∈ boxT D m K₀ n := by
  obtain ⟨hd, h1, h2, hdvd, hne⟩ := mem_boxT.mp h
  refine mem_boxT.mpr ⟨hd, h2, h1, ?_, fun e => hne e.symm⟩
  have : (sw τ).2.1 - (sw τ).2.2 = -(τ.2.1 - τ.2.2) := by simp [sw]
  rw [this]; exact (dvd_neg).mpr hdvd

open scoped Classical in
lemma card_filter_sw (𝒯 : Finset Tup) (P : Tup → Prop) :
    (𝒯.filter fun τ => P (sw τ)).card = ((𝒯.image sw).filter P).card := by
  rw [filter_image, card_image_of_injective _ sw_injective]

open scoped Classical in
/-- **The carry-bad set of §5.1, item 2, for `i = 2`** (`U = ξ₂ = q(d)k₂`), by the symmetry
`k₁ ↔ k₂` of the box: same bound as `carry_bad1_rpow`. -/
theorem carry_bad2_rpow (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (hnm : mmin ≤ n) (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (hq0 : ∀ d ∈ D, q d ≠ 0)
    (hqdvd : ∀ d ∈ D, d.1 ∣ q d ∧ d.2.1 ∣ q d ∧ d.2.2 ∣ q d)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (Ulo ℓU : ℝ) (hℓU : 0 < ℓU)
    (hU : ∀ τ ∈ 𝒯, Ulo ≤ ((q τ.1 * τ.2.2 : ℤ) : ℝ) ∧ ((q τ.1 * τ.2.2 : ℤ) : ℝ) ≤ Ulo + ℓU)
    (G : ℤ) (hG : 0 < G) (H : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hP : ∀ h ∈ Icc (1 : ℤ) H, P₀ ≤ ((G / (Int.gcd (h * 1) G : ℤ) : ℤ) : ℝ) ∧
      ((G / (Int.gcd (h * 1) G : ℤ) : ℤ) : ℝ) ≤ ℓU)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : ℓU ≤ lam * D.card * ((n : ℝ) + 1))
    {X δ η b : ℝ} (hX : 1 ≤ X) (hη : 0 < η) (hC : Cdiv η ≤ X ^ b)
    (hUX : ∀ τ ∈ 𝒯, |((q τ.1 * τ.2.2 : ℤ) : ℝ)| ≤ X)
    (hH : (H : ℝ) ≤ X ^ (0.2 * δ)) (hΔX : Δ ≤ X ^ (-9.8 * δ))
    (hPX : 1 / P₀ ≤ X ^ (-7.7 * δ)) (hℓX : 1 / ℓU ≤ X ^ (-7.7 * δ)) (hδ : 0 ≤ δ) :
    ((𝒯.filter fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * 1 * (q τ.1 * τ.2.2) : ℤ) : ℝ) / G)).card : ℝ) ≤
      18 * lam * X ^ (3 * (b + η)) * X ^ (-7.5 * δ) * vol D m n := by
  have hsub : 𝒯.image sw ⊆ boxT D m K₀ n := by
    intro τ hτ
    obtain ⟨τ', h', rfl⟩ := mem_image.mp hτ
    exact sw_mem_boxT (h𝒯 h')
  have key := carry_bad1_rpow D q m K₀ n hK₀ mmin hmmin hm hnm hD hq0 hqdvd (𝒯.image sw) hsub
    Ulo ℓU hℓU (by
      intro τ hτ; obtain ⟨τ', h', rfl⟩ := mem_image.mp hτ; exact hU τ' h')
    G hG H Δ hΔ P₀ hP₀ hP lam hlam0 hlam hX hη hC (by
      intro τ hτ; obtain ⟨τ', h', rfl⟩ := mem_image.mp hτ; exact hUX τ' h')
    hH hΔX hPX hℓX hδ
  have e := card_filter_sw 𝒯 (fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * 1 * (q τ.1 * τ.2.1) : ℤ) : ℝ) / G))
  exact le_trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) e)) key

open scoped Classical in
/-- **The carry-bad set of §5.1 as one set** (Paper: D11 §5.1, item 2, "after summing over
`h ≤ H_co`, `j` and `i`"): if for each window `j ∈ J` the two sets `Bad j 1`, `Bad j 2` are each
at most `B·vol`, their union over `j ∈ J` and `i ∈ {1,2}` is at most `2|J|·B·vol`. With
`B = 18λX^{3(b+η)}X^{-7.5δ}` from `carry_bad1_rpow`/`carry_bad2_rpow` and `|J| ≤ s ≤ s_max`,
`s_max ≤ X^{0.01δ}` (the paper's choice of `X₀`), this is the carry-bad bound of the assembly. -/
theorem carry_bad_union {β : Type*} (J : Finset β) (Bad : β → ℕ → Finset Tup) (B V : ℝ)
    (hB : ∀ j ∈ J, ∀ i ∈ ({1, 2} : Finset ℕ), ((Bad j i).card : ℝ) ≤ B * V) :
    ((J.biUnion fun j => ({1, 2} : Finset ℕ).biUnion fun i => Bad j i).card : ℝ) ≤
      2 * J.card * B * V := by
  have h1 := card_biUnion_le (s := J) (t := fun j => ({1, 2} : Finset ℕ).biUnion fun i => Bad j i)
  have h2 : ∀ j ∈ J, (((({1, 2} : Finset ℕ).biUnion fun i => Bad j i).card : ℕ) : ℝ) ≤ 2 * (B * V) := by
    intro j hj
    have := card_biUnion_le (s := ({1, 2} : Finset ℕ)) (t := fun i => Bad j i)
    calc (((({1, 2} : Finset ℕ).biUnion fun i => Bad j i).card : ℕ) : ℝ)
        ≤ ((∑ i ∈ ({1, 2} : Finset ℕ), (Bad j i).card : ℕ) : ℝ) := by exact_mod_cast this
      _ = ∑ i ∈ ({1, 2} : Finset ℕ), ((Bad j i).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i ∈ ({1, 2} : Finset ℕ), B * V := sum_le_sum fun i hi => hB j hj i hi
      _ = 2 * (B * V) := by simp
  calc ((J.biUnion fun j => ({1, 2} : Finset ℕ).biUnion fun i => Bad j i).card : ℝ)
      ≤ ((∑ j ∈ J, (({1, 2} : Finset ℕ).biUnion fun i => Bad j i).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = ∑ j ∈ J, (((({1, 2} : Finset ℕ).biUnion fun i => Bad j i).card : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _j ∈ J, 2 * (B * V) := sum_le_sum h2
    _ = 2 * J.card * B * V := by rw [sum_const, nsmul_eq_mul]; ring

/-! ## Part 3. The `j`-bad and `2`-bad sets on the box -/

open scoped Classical in
/-- **The "multiplying and summing" step of Propositions `prop:coupled_j3` and `prop:coupled_j2`
on the box** (Paper: D11 §4, the proofs of `prop:coupled_j3` ("For each such `U₁'` …
Proposition `prop:k2_universal` bounds the number of `k₂` … Multiplying and summing over all
`m'`") and `prop:coupled_j2` ("Multiplying and summing over `m' ≤ g^{2W}/S`")).

A bad set covered by a finite union over data `κ` (the paper's `(S, S₁, m')`, or `(p, K₂)`) of
"`(d, k₁)` satisfies a condition `A κ`, and `k₂` satisfies a condition `B κ`", where the pairs
`(d, k₁)` with `A κ` are at most `a κ·|D|(n+1)` and, for each such pair, the `k₂` in the fibre
with `B κ` are at most `b κ·(n/m_min)` (the progression `k₂ ≡ k₁ (mod d₁g₀)` of
`prop:k2_universal`, length `L_ℓ = n/m_min`), has at most `(Σ_κ a κ b κ)·vol` elements. -/
theorem fibred_bad {κT : Type*} (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (Bad : Finset Tup) (hBad : Bad ⊆ 𝒯)
    (Kset : Finset κT) (A : κT → (ℤ × ℤ × ℤ) → ℤ → Prop) (B : κT → Tup → Prop)
    (hcover : ∀ τ ∈ Bad, ∃ κ ∈ Kset, A κ τ.1 τ.2.1 ∧ B κ τ)
    (a b : κT → ℝ) (ha0 : ∀ κ ∈ Kset, 0 ≤ a κ) (hb0 : ∀ κ ∈ Kset, 0 ≤ b κ)
    (hA : ∀ κ ∈ Kset, (((D ×ˢ Icc K₀ (K₀ + n)).filter fun p => A κ p.1 p.2).card : ℝ) ≤
        a κ * (D.card * ((n : ℝ) + 1)))
    (hB : ∀ κ ∈ Kset, ∀ d ∈ D, ∀ k₁ : ℤ, A κ d k₁ →
        ((𝒯.filter fun τ => τ.1 = d ∧ τ.2.1 = k₁ ∧ B κ τ).card : ℝ) ≤ b κ * (n / mmin)) :
    (Bad.card : ℝ) ≤ (∑ κ ∈ Kset, a κ * b κ) * vol D m n := by
  set F : κT → Finset Tup := fun κ => 𝒯.filter fun τ => A κ τ.1 τ.2.1 ∧ B κ τ
  have hsub : Bad ⊆ Kset.biUnion F := by
    intro τ hτ
    obtain ⟨κ, hκ, hA', hB'⟩ := hcover τ hτ
    exact mem_biUnion.mpr ⟨κ, hκ, mem_filter.mpr ⟨hBad hτ, hA', hB'⟩⟩
  have hn0 : (0 : ℝ) ≤ n / mmin := by positivity
  have hF : ∀ κ ∈ Kset, ((F κ).card : ℝ) ≤ a κ * b κ * (D.card * ((n : ℝ) + 1) * (n / mmin)) := by
    intro κ hκ
    set π : Tup → (ℤ × ℤ × ℤ) × ℤ := fun τ => (τ.1, τ.2.1)
    have himg : (F κ).image π ⊆ (D ×ˢ Icc K₀ (K₀ + n)).filter fun p => A κ p.1 p.2 := by
      intro p hp
      obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hp
      obtain ⟨hτ1, hA', _⟩ := mem_filter.mp hτ
      obtain ⟨hd, hk1, _, _, _⟩ := mem_boxT.mp (h𝒯 hτ1)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hd, mem_Icc.mpr hk1⟩, hA'⟩
    have hfib : ∀ p ∈ (F κ).image π, (((F κ).filter fun τ => π τ = p).card : ℝ) ≤ b κ * (n / mmin) := by
      intro p hp
      obtain ⟨τ₀, hτ₀, rfl⟩ := mem_image.mp hp
      obtain ⟨hτ01, hA0, _⟩ := mem_filter.mp hτ₀
      have hd0 := (mem_boxT.mp (h𝒯 hτ01)).1
      refine le_trans ?_ (hB κ hκ τ₀.1 hd0 τ₀.2.1 hA0)
      gcongr
      intro τ hτ
      obtain ⟨hτF, he⟩ := mem_filter.mp hτ
      obtain ⟨hτ1, _, hB'⟩ := mem_filter.mp hτF
      simp only [π, Prod.mk.injEq] at he
      exact mem_filter.mpr ⟨hτ1, he.1, he.2, hB'⟩
    rw [card_eq_sum_card_image π (F κ)]
    push_cast
    calc ∑ p ∈ (F κ).image π, (((F κ).filter fun τ => π τ = p).card : ℝ)
        ≤ ∑ _p ∈ (F κ).image π, b κ * (n / mmin) := sum_le_sum hfib
      _ = ((F κ).image π).card * (b κ * (n / mmin)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (a κ * (D.card * ((n : ℝ) + 1))) * (b κ * (n / mmin)) := by
          gcongr
          · exact mul_nonneg (hb0 κ hκ) hn0
          · exact le_trans (by exact_mod_cast card_le_card himg) (hA κ hκ)
      _ = a κ * b κ * (D.card * ((n : ℝ) + 1) * (n / mmin)) := by ring
  have hv := vol_ge D m n mmin hmmin hm
  calc (Bad.card : ℝ) ≤ ((Kset.biUnion F).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ((∑ κ ∈ Kset, (F κ).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ = ∑ κ ∈ Kset, ((F κ).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ κ ∈ Kset, a κ * b κ * (D.card * ((n : ℝ) + 1) * (n / mmin)) := sum_le_sum hF
    _ = (∑ κ ∈ Kset, a κ * b κ) * (D.card * ((n : ℝ) + 1) * (n / mmin)) := by rw [sum_mul]
    _ ≤ (∑ κ ∈ Kset, a κ * b κ) * vol D m n := by
        gcongr
        exact sum_nonneg fun κ hκ => mul_nonneg (ha0 κ hκ) (hb0 κ hκ)

open scoped Classical in
/-- **The multiplicity of `U₁' = q(d)k₁'` over pairs** (Paper: D11 `prop:coupled_j3`, proof:
"`U₁' := qk₁'` … (multiplicity `≤ τ₅(U₁')`)", with `k₁ = S₁k₁'`). For a set `Ug` of values,
the pairs `(d, k₁) ∈ D × [K₀, K₀+n]` with `S₁ ∣ k₁` and `q(d)·(k₁/S₁) ∈ Ug` number at most
`T_m³·|Ug|` when `τ(|u|) ≤ T_m` on `Ug`: a value `u` fixes the triple up to `τ(|u|)³` choices
(each entry divides `q(d)`, hence `u`), and then `k₁`. -/
theorem card_pairs_over_U (D : Finset (ℤ × ℤ × ℤ)) (q : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (hq0 : ∀ d ∈ D, q d ≠ 0)
    (hqdvd : ∀ d ∈ D, d.1 ∣ q d ∧ d.2.1 ∣ q d ∧ d.2.2 ∣ q d) (S₁ : ℤ) (hS₁ : 1 ≤ S₁)
    (Ug : Finset ℤ) (Tm : ℝ) (hTm0 : 0 ≤ Tm)
    (hTm : ∀ u ∈ Ug, (u.natAbs.divisors.card : ℝ) ≤ Tm) :
    (((D ×ˢ Icc K₀ (K₀ + n)).filter fun p => S₁ ∣ p.2 ∧ q p.1 * (p.2 / S₁) ∈ Ug).card : ℝ) ≤
      Tm ^ 3 * Ug.card := by
  set F := (D ×ˢ Icc K₀ (K₀ + n)).filter fun p => S₁ ∣ p.2 ∧ q p.1 * (p.2 / S₁) ∈ Ug
  set φ : (ℤ × ℤ × ℤ) × ℤ → ℤ := fun p => q p.1 * (p.2 / S₁)
  have himg : F.image φ ⊆ Ug := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hp).2.2
  have hfib : ∀ u ∈ F.image φ, ((F.filter fun p => φ p = u).card : ℝ) ≤ Tm ^ 3 := by
    intro u hu
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.mp hu
    obtain ⟨hp0m, hp0d, _⟩ := mem_filter.mp hp₀
    obtain ⟨hd0, hk0⟩ := mem_product.mp hp0m
    have hk0' := (mem_Icc.mp hk0).1
    have hkq : p₀.2 / S₁ ≠ 0 := by
      intro h0
      have := Int.ediv_mul_cancel hp0d
      rw [h0, zero_mul] at this; omega
    have hu0 : φ p₀ ≠ 0 := mul_ne_zero (hq0 _ hd0) hkq
    have hinj : Set.InjOn Prod.fst (((F.filter fun p => φ p = φ p₀) : Finset _) : Set ((ℤ × ℤ × ℤ) × ℤ)) := by
      intro p hp p' hp' h
      simp only [coe_filter, Set.mem_setOf_eq, F, mem_filter] at hp hp'
      obtain ⟨⟨hpm, hpd, _⟩, hpe⟩ := hp
      obtain ⟨⟨hpm', hpd', _⟩, hpe'⟩ := hp'
      have hd := (mem_product.mp hpm).1
      have e1 : q p.1 * (p.2 / S₁) = q p.1 * (p'.2 / S₁) := by
        have : φ p = φ p' := hpe.trans hpe'.symm
        simpa [φ, h] using this
      have e2 : p.2 / S₁ = p'.2 / S₁ := mul_left_cancel₀ (hq0 _ hd) e1
      have e3 : p.2 = p'.2 := by
        rw [← Int.ediv_mul_cancel hpd, ← Int.ediv_mul_cancel hpd', e2]
      exact Prod.ext h e3
    have hsub : (F.filter fun p => φ p = φ p₀).image Prod.fst ⊆
        D.filter fun d => d.1 ∣ φ p₀ ∧ d.2.1 ∣ φ p₀ ∧ d.2.2 ∣ φ p₀ := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      obtain ⟨hpF, hpe⟩ := mem_filter.mp hp
      have hpd := (mem_product.mp (mem_filter.mp hpF).1).1
      obtain ⟨c1, c2, c3⟩ := hqdvd _ hpd
      rw [mem_filter, ← hpe]
      exact ⟨hpd, dvd_mul_of_dvd_left c1 _, dvd_mul_of_dvd_left c2 _, dvd_mul_of_dvd_left c3 _⟩
    rw [← card_image_of_injOn hinj]
    calc (((F.filter fun p => φ p = φ p₀).image Prod.fst).card : ℝ)
        ≤ ((D.filter fun d => d.1 ∣ φ p₀ ∧ d.2.1 ∣ φ p₀ ∧ d.2.2 ∣ φ p₀).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ((φ p₀).natAbs.divisors.card : ℝ) ^ 3 := D11Section5.card_divtriples D hD _ hu0
      _ ≤ Tm ^ 3 := by
          gcongr
          exact hTm _ (himg (mem_image_of_mem φ hp₀))
  rw [card_eq_sum_card_image φ F]
  push_cast
  calc ∑ u ∈ F.image φ, ((F.filter fun p => φ p = u).card : ℝ)
      ≤ ∑ _u ∈ F.image φ, Tm ^ 3 := sum_le_sum hfib
    _ = (F.image φ).card * Tm ^ 3 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Ug.card * Tm ^ 3 := by have := card_le_card himg; gcongr
    _ = Tm ^ 3 * Ug.card := by ring

open scoped Classical in
/-- **Proposition `prop:coupled_j2`, the bad `k₁` for one modulus, on `[K₀, K₀+n]`** (Paper:
D11 `prop:coupled_j2`, proof, the display `(1 + X^{-90δ})(32Kε'/(S₁M₂) + 4ε'/(m'q))` and the
fraction `≪ 1/(g^W p^{e_p t₀}) + g^{b₂-W}/(Sm'qK)`). From `D11.coupled_j2_k1_count` with
`a = K₂q`, `G = g^{b₂}`, `P = p^{e_pt₀}`, `E = g^{b₂-W}`, if `a ≤ 2E` (the paper's interval length
`≥ X^{90δ} ≥ 1`) and `K₀ ≤ n + 1`: the `k₁` with `|ak₁ − cG| ≤ E` for some `c` divisible by `P`
number at most `(n+1)(8E/(PG) + 8E/(a(n+1)))`. (No factorisation `K₂ = Sm'`, `k₁ = S₁k₁'` is
needed for this count: the paper's division by `SS₁` is exact and changes nothing.) -/
theorem j2_k1_box (K₀ : ℤ) (n : ℕ) (hK₀ : 1 ≤ K₀) (hKn : (K₀ : ℝ) ≤ n + 1)
    (a G P E : ℤ) (ha : 0 < a) (hG : 0 < G) (hP : 0 < P) (hE : 0 < E) (h2E : 2 * E ≤ P * G)
    (haE : a ≤ 2 * E) :
    (((Icc K₀ (K₀ + n)).filter fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E).card : ℝ) ≤
      ((n : ℝ) + 1) * (8 * E / (P * G) + 8 * E / (a * ((n : ℝ) + 1))) := by
  set N : ℕ := (K₀ + n).toNat
  have hN : (N : ℤ) = K₀ + n := Int.toNat_of_nonneg (by omega)
  have hsub : ((Icc K₀ (K₀ + n)).filter fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E) ⊆
      (Icc (1 : ℤ) N).filter fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
    rw [mem_Icc] at hk1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hk2⟩
  have h := D11.coupled_j2_k1_count N a G P E ha hG hP hE h2E
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  have hPG : (0 : ℝ) < (P : ℝ) * G := by positivity
  have hNr : (N : ℝ) ≤ 2 * ((n : ℝ) + 1) := by
    have : (N : ℝ) = (K₀ : ℝ) + n := by exact_mod_cast hN
    rw [this]; linarith
  have h1 : 1 + (a : ℝ) / (2 * E) ≤ 2 := by
    have : (a : ℝ) / (2 * E) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast haE)
    linarith
  have h2 : 2 * (E : ℝ) * N / (P * G) + 4 * E / a ≤ 4 * E * ((n : ℝ) + 1) / (P * G) + 4 * E / a := by
    have h3 : 2 * (E : ℝ) * N ≤ 4 * E * ((n : ℝ) + 1) := by nlinarith
    have := div_le_div_of_nonneg_right h3 hPG.le
    linarith
  calc (((Icc K₀ (K₀ + n)).filter fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E).card : ℝ)
      ≤ (((Icc (1 : ℤ) N).filter fun k : ℤ => ∃ c : ℤ, P ∣ c ∧ |a * k - c * G| ≤ E).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ (1 + a / (2 * E)) * (2 * E * N / (P * G) + 4 * E / a) := h
    _ ≤ 2 * (4 * E * ((n : ℝ) + 1) / (P * G) + 4 * E / a) := by
        have : 0 ≤ 2 * (E : ℝ) * N / (P * G) + 4 * E / a := by positivity
        nlinarith
    _ = ((n : ℝ) + 1) * (8 * E / (P * G) + 8 * E / (a * ((n : ℝ) + 1))) := by
        field_simp; ring

open scoped Classical in
/-- **The sum over the multiplier in `prop:coupled_j2`** (Paper: D11 `prop:coupled_j2`, proof,
the display `Σ_{m'} g^{-W}(1/(g^W2^{t₀}) + g^{0.25ρ-W}/(Sm')) + Σ_{m' < g^{0.25ρ}} g^{-W+0.25ρ}(…)
≪ 2^{-t₀}/S + g^{-2W+0.5ρ} log X`). For `α, β, G' ≥ 0` and a set `K_sm ⊆ [1, N₂]` (the
multipliers with small `m'`, where `prop:k2_universal` gives the weaker `g^{0.25ρ}`):
`Σ_{K=1}^{N₂} (α + β/K)(1 + G'·[K ∈ K_sm]) ≤ N₂α + β(1 + log N₂) + G'(|K_sm|α + β(1 + log N₂))`. -/
theorem j2_sum (N₂ : ℕ) (hN₂ : 1 ≤ N₂) (α β G' : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hG' : 0 ≤ G')
    (Ksm : Finset ℕ) (hKsm : Ksm ⊆ Icc 1 N₂) :
    ∑ K ∈ Icc 1 N₂, (α + β / (K : ℝ)) * (1 + if K ∈ Ksm then G' else 0) ≤
      (N₂ * α + β * (1 + Real.log N₂)) + G' * (Ksm.card * α + β * (1 + Real.log N₂)) := by
  have hH := D11.sum_inv_le_one_add_log N₂ hN₂
  have hpt : ∀ K ∈ Icc 1 N₂, (α + β / (K : ℝ)) * (1 + if K ∈ Ksm then G' else 0) =
      (α + β * (1 / (K : ℝ))) + G' * (if K ∈ Ksm then (α + β * (1 / (K : ℝ))) else 0) := by
    intro K _; split_ifs <;> ring
  rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr hKsm,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, Nat.card_Icc]
  have hsub : ∑ K ∈ Ksm, (1 / (K : ℝ)) ≤ ∑ K ∈ Icc 1 N₂, (1 / (K : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg hKsm fun _ _ _ => by positivity
  have e : ((N₂ + 1 - 1 : ℕ) : ℝ) = N₂ := by simp
  rw [e]
  have h1 : β * ∑ K ∈ Icc 1 N₂, (1 / (K : ℝ)) ≤ β * (1 + Real.log N₂) :=
    mul_le_mul_of_nonneg_left hH hβ
  have h2 : β * ∑ K ∈ Ksm, (1 / (K : ℝ)) ≤ β * (1 + Real.log N₂) :=
    mul_le_mul_of_nonneg_left (hsub.trans hH) hβ
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (Ksm.card * α)) hG'
  linarith

open scoped Classical in
/-- **Proposition `prop:coupled_j2` on the box** (Paper: D11 §4, Proposition `prop:coupled_j2`).
The set of tuples `τ ∈ 𝒯 ⊆ boxT` for which some prime `p ∈ P_set` (the primes of `g`) and some
multiplier `1 ≤ K₂ ≤ N₂` (`N₂ = g^{2W}`) satisfy `|K₂ξ₁ − c₁G| ≤ E` with `P(p) ∣ c₁`
(`G = g^{b₂}`, `E = g^{b₂-W}`, `P(p) = p^{e_pt₀} ≥ 2^{t₀}`) and the `j = 2` cutout
`‖K₂ξ₂/G‖ ≤ γ` (`γ = g^{-W}`), with `ξ_i = q(d)k_i`. This set contains the paper's `2`-bad set.

Hypotheses: `K₂q(d) ≤ 2E` for `K₂ ≤ N₂` (the paper's interval length `≥ X^{90δ}`), `q(d) ≥ q_min`,
`β ≥ 8E/(q_min(n+1))` (the paper's `g^{b₂-W}/(qK) ≤ g^{1+0.25ρ-W}`), and **the `k₂`-count of
Proposition `prop:k2_universal`** on the progression `k₂ ≡ k₁ (mod d₁g₀)` (the fibre of the box):
at most `c₂γ(1 + G'[K₂ ∈ K_sm])·n/m_min` values (`G' = g^{0.25ρ}`, `K_sm` = multipliers with
`m' < g^{0.25ρ}`), uniformly in `k₁` (the paper's "uniformly in `a₀`").

Conclusion: the set has at most
`|P_set|c₂γ(N₂α + β(1+log N₂) + G'(|K_sm|α + β(1+log N₂)))·vol`, `α = 8(E/G)2^{-t}`. -/
theorem twobad_box (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (hKn : (K₀ : ℝ) ≤ n + 1) (mmin : ℝ) (hmmin : 0 < mmin)
    (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n)
    (Pset : Finset ℕ) (P : ℕ → ℤ) (hP : ∀ p ∈ Pset, 0 < P p) (t : ℝ)
    (hPt : ∀ p ∈ Pset, (2 : ℝ) ^ t ≤ P p)
    (G E : ℤ) (hG : 0 < G) (hE : 0 < E) (h2E : 2 * E ≤ G)
    (N₂ : ℕ) (hN₂ : 1 ≤ N₂) (hq : ∀ d ∈ D, 0 < q d) (hqE : ∀ d ∈ D, (N₂ : ℤ) * q d ≤ 2 * E)
    (qmin : ℝ) (hqmin : 0 < qmin) (hqm : ∀ d ∈ D, qmin ≤ q d)
    (β : ℝ) (hβ : 8 * E / (qmin * ((n : ℝ) + 1)) ≤ β)
    (γ c₂ G' : ℝ) (hc₂ : 0 ≤ c₂) (hγ : 0 ≤ γ) (hG' : 0 ≤ G') (Ksm : Finset ℕ)
    (hKsm : Ksm ⊆ Icc 1 N₂)
    (hk2 : ∀ K₂ ∈ Icc 1 N₂, ∀ d ∈ D, ∀ k₁ : ℤ,
      ((𝒯.filter fun τ => τ.1 = d ∧ τ.2.1 = k₁ ∧
          nearInt γ ((((K₂ : ℤ) * q τ.1 * τ.2.2 : ℤ) : ℝ) / G)).card : ℝ) ≤
        c₂ * γ * (1 + if K₂ ∈ Ksm then G' else 0) * (n / mmin)) :
    ((𝒯.filter fun τ => ∃ p ∈ Pset, ∃ K₂ ∈ Icc 1 N₂,
        (∃ c : ℤ, P p ∣ c ∧ |(K₂ : ℤ) * q τ.1 * τ.2.1 - c * G| ≤ E) ∧
        nearInt γ ((((K₂ : ℤ) * q τ.1 * τ.2.2 : ℤ) : ℝ) / G)).card : ℝ) ≤
      Pset.card * c₂ * γ * ((N₂ * (8 * ((E : ℝ) / G) * (2 : ℝ) ^ (-t)) + β * (1 + Real.log N₂)) +
        G' * (Ksm.card * (8 * ((E : ℝ) / G) * (2 : ℝ) ^ (-t)) + β * (1 + Real.log N₂))) *
        vol D m n := by
  set α : ℝ := 8 * ((E : ℝ) / G) * (2 : ℝ) ^ (-t)
  have hGr : (0 : ℝ) < G := by exact_mod_cast hG
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  have hα : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  set A : ℕ × ℕ → (ℤ × ℤ × ℤ) → ℤ → Prop := fun κ d k₁ =>
    ∃ c : ℤ, P κ.1 ∣ c ∧ |(κ.2 : ℤ) * q d * k₁ - c * G| ≤ E
  set B : ℕ × ℕ → Tup → Prop := fun κ τ =>
    nearInt γ ((((κ.2 : ℤ) * q τ.1 * τ.2.2 : ℤ) : ℝ) / G)
  set a : ℕ × ℕ → ℝ := fun κ => α + β / (κ.2 : ℝ)
  set b : ℕ × ℕ → ℝ := fun κ => c₂ * γ * (1 + if κ.2 ∈ Ksm then G' else 0)
  have hb0 : ∀ κ ∈ Pset ×ˢ Icc 1 N₂, 0 ≤ b κ := fun κ _ => by
    have : (0 : ℝ) ≤ 1 + if κ.2 ∈ Ksm then G' else 0 := by split_ifs <;> linarith
    exact mul_nonneg (mul_nonneg hc₂ hγ) this
  have ha0 : ∀ κ ∈ Pset ×ˢ Icc 1 N₂, 0 ≤ a κ := fun κ _ => by
    have : (0 : ℝ) ≤ β / (κ.2 : ℝ) := div_nonneg hβ0 (by positivity)
    simp only [a]; linarith
  have hA : ∀ κ ∈ Pset ×ˢ Icc 1 N₂,
      (((D ×ˢ Icc K₀ (K₀ + n)).filter fun p => A κ p.1 p.2).card : ℝ) ≤
        a κ * (D.card * ((n : ℝ) + 1)) := by
    intro κ hκ
    obtain ⟨hκ1, hκ2⟩ := mem_product.mp hκ
    have hK2 := mem_Icc.mp hκ2
    have hPp := hP _ hκ1
    have hsub : ((D ×ˢ Icc K₀ (K₀ + n)).filter fun p => A κ p.1 p.2) ⊆
        D.biUnion fun d => ((Icc K₀ (K₀ + n)).filter fun k => A κ d k).map
          ⟨fun k => (d, k), fun x y h => by simpa using h⟩ := by
      intro x hx
      obtain ⟨hxm, hxA⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxm
      exact mem_biUnion.mpr ⟨x.1, hx1, mem_map.mpr ⟨x.2, mem_filter.mpr ⟨hx2, hxA⟩, rfl⟩⟩
    have hper : ∀ d ∈ D, ((((Icc K₀ (K₀ + n)).filter fun k => A κ d k).map
          (⟨fun k => (d, k), fun x y h => by simpa using h⟩ : ℤ ↪ (ℤ × ℤ × ℤ) × ℤ)).card : ℝ) ≤
        ((n : ℝ) + 1) * a κ := by
      intro d hd
      rw [card_map]
      have hqd := hq d hd
      have ha : 0 < (κ.2 : ℤ) * q d := mul_pos (by exact_mod_cast hK2.1) hqd
      have haE : (κ.2 : ℤ) * q d ≤ 2 * E :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2.2) hqd.le) (hqE d hd)
      have h2E' : 2 * E ≤ P κ.1 * G := le_trans h2E (le_mul_of_one_le_left hG.le (by omega))
      have h := j2_k1_box K₀ n hK₀ hKn ((κ.2 : ℤ) * q d) G (P κ.1) E ha hG hPp hE h2E' haE
      refine le_trans h ?_
      gcongr
      have hP2 : (2 : ℝ) ^ t ≤ (P κ.1 : ℝ) := hPt _ hκ1
      have hPr : (0 : ℝ) < P κ.1 := by exact_mod_cast hPp
      have hK2r : (1 : ℝ) ≤ κ.2 := by exact_mod_cast hK2.1
      simp only [a, α]
      have e1 : 8 * (E : ℝ) / ((P κ.1 : ℝ) * G) ≤ 8 * ((E : ℝ) / G) * (2 : ℝ) ^ (-t) := by
        rw [Real.rpow_neg (by norm_num), show 8 * (E : ℝ) / ((P κ.1 : ℝ) * G) =
          8 * ((E : ℝ) / G) * (1 / (P κ.1 : ℝ)) by field_simp]
        gcongr
        rw [one_div]
        exact inv_anti₀ (by positivity) hP2
      have e2 : 8 * (E : ℝ) / ((((κ.2 : ℤ) * q d : ℤ) : ℝ) * ((n : ℝ) + 1)) ≤ β / (κ.2 : ℝ) := by
        have hqd' : qmin ≤ (q d : ℝ) := hqm d hd
        calc 8 * (E : ℝ) / ((((κ.2 : ℤ) * q d : ℤ) : ℝ) * ((n : ℝ) + 1))
            ≤ 8 * (E : ℝ) / ((κ.2 : ℝ) * qmin * ((n : ℝ) + 1)) := by
              push_cast
              gcongr
          _ = (8 * E / (qmin * ((n : ℝ) + 1))) / (κ.2 : ℝ) := by field_simp
          _ ≤ β / (κ.2 : ℝ) := by gcongr
      linarith
    calc (((D ×ˢ Icc K₀ (K₀ + n)).filter fun p => A κ p.1 p.2).card : ℝ)
        ≤ ((D.biUnion fun d => ((Icc K₀ (K₀ + n)).filter fun k => A κ d k).map
          (⟨fun k => (d, k), fun x y h => by simpa using h⟩ : ℤ ↪ (ℤ × ℤ × ℤ) × ℤ)).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ((∑ d ∈ D, (((Icc K₀ (K₀ + n)).filter fun k => A κ d k).map
          (⟨fun k => (d, k), fun x y h => by simpa using h⟩ : ℤ ↪ (ℤ × ℤ × ℤ) × ℤ)).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ d ∈ D, ((((Icc K₀ (K₀ + n)).filter fun k => A κ d k).map
          (⟨fun k => (d, k), fun x y h => by simpa using h⟩ : ℤ ↪ (ℤ × ℤ × ℤ) × ℤ)).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _d ∈ D, ((n : ℝ) + 1) * a κ := sum_le_sum hper
      _ = a κ * (D.card * ((n : ℝ) + 1)) := by rw [sum_const, nsmul_eq_mul]; ring
  have hB : ∀ κ ∈ Pset ×ˢ Icc 1 N₂, ∀ d ∈ D, ∀ k₁ : ℤ, A κ d k₁ →
      ((𝒯.filter fun τ => τ.1 = d ∧ τ.2.1 = k₁ ∧ B κ τ).card : ℝ) ≤ b κ * (n / mmin) := by
    intro κ hκ d hd k₁ _
    exact hk2 κ.2 (mem_product.mp hκ).2 d hd k₁
  have hcover : ∀ τ ∈ (𝒯.filter fun τ => ∃ p ∈ Pset, ∃ K₂ ∈ Icc 1 N₂,
        (∃ c : ℤ, P p ∣ c ∧ |(K₂ : ℤ) * q τ.1 * τ.2.1 - c * G| ≤ E) ∧
        nearInt γ ((((K₂ : ℤ) * q τ.1 * τ.2.2 : ℤ) : ℝ) / G)),
      ∃ κ ∈ Pset ×ˢ Icc 1 N₂, A κ τ.1 τ.2.1 ∧ B κ τ := by
    intro τ hτ
    obtain ⟨_, p, hp, K₂, hK₂, hA', hB'⟩ := mem_filter.mp hτ
    exact ⟨(p, K₂), mem_product.mpr ⟨hp, hK₂⟩, hA', hB'⟩
  have key := fibred_bad D m K₀ n mmin hmmin hm 𝒯 h𝒯 _ (filter_subset _ _) (Pset ×ˢ Icc 1 N₂)
    A B hcover a b ha0 hb0 hA hB
  refine le_trans key ?_
  have hvol0 : 0 ≤ vol D m n := by
    unfold vol; refine sum_nonneg fun d hd => ?_
    have : (0 : ℝ) < m d := lt_of_lt_of_le hmmin (hm d hd).1
    positivity
  have hsum : ∑ κ ∈ Pset ×ˢ Icc 1 N₂, a κ * b κ =
      Pset.card * (c₂ * γ) * ∑ K ∈ Icc 1 N₂, (α + β / (K : ℝ)) * (1 + if K ∈ Ksm then G' else 0) := by
    rw [sum_product]
    have hx : ∀ x ∈ Pset, ∑ y ∈ Icc 1 N₂, a (x, y) * b (x, y) =
        (c₂ * γ) * ∑ K ∈ Icc 1 N₂, (α + β / (K : ℝ)) * (1 + if K ∈ Ksm then G' else 0) := by
      intro x _
      rw [mul_sum]
      refine sum_congr rfl fun K _ => ?_
      simp only [a, b]; ring
    rw [sum_congr rfl hx, sum_const, nsmul_eq_mul]; ring
  rw [hsum]
  have hj := j2_sum N₂ hN₂ α β G' hα hβ0 hG' Ksm hKsm
  have hcg : 0 ≤ (Pset.card : ℝ) * (c₂ * γ) := by positivity
  calc (Pset.card * (c₂ * γ) * ∑ K ∈ Icc 1 N₂, (α + β / (K : ℝ)) * (1 + if K ∈ Ksm then G' else 0)) *
        vol D m n
      ≤ (Pset.card * (c₂ * γ) * ((N₂ * α + β * (1 + Real.log N₂)) +
          G' * (Ksm.card * α + β * (1 + Real.log N₂)))) * vol D m n := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- **`prop:coupled_j2` on the box, in the shape taken by the §5.3 assembly**: with
`Λ ≥ γ(E/G)(N₂ + G'|K_sm|)` (the paper's `L^{2ω(g)}`-type factor: `γ(E/G)N₂ = 1` for
`γ = E/G = g^{-W}`, `N₂ = g^{2W}`, and `G'|K_sm| ≤ L^{ω(g)}g^{0.5ρ} ≪ N₂`) and the second term
`γβ(1+G')(1 + log N₂) ≤ X^{-1.9δ}` (the paper's `g^{-2W+0.5ρ}log X ≤ X^{-1.9δ}`, checked in units of
`log g` by `D11Params.j2_second_term`), the `2`-bad set is at most
`(8|P_set|c₂·Λ·2^{-t} + |P_set|c₂·X^{-1.9δ})·vol`: the hypothesis `hBad₂` of
`offdiag_assembly'` with `C₂ = 8|P_set|c₂`, `C₂' = |P_set|c₂`, `t = ρ₁`. -/
theorem twobad_box_shape (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (hKn : (K₀ : ℝ) ≤ n + 1) (mmin : ℝ) (hmmin : 0 < mmin)
    (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n)
    (Pset : Finset ℕ) (P : ℕ → ℤ) (hP : ∀ p ∈ Pset, 0 < P p) (t : ℝ)
    (hPt : ∀ p ∈ Pset, (2 : ℝ) ^ t ≤ P p)
    (G E : ℤ) (hG : 0 < G) (hE : 0 < E) (h2E : 2 * E ≤ G)
    (N₂ : ℕ) (hN₂ : 1 ≤ N₂) (hq : ∀ d ∈ D, 0 < q d) (hqE : ∀ d ∈ D, (N₂ : ℤ) * q d ≤ 2 * E)
    (qmin : ℝ) (hqmin : 0 < qmin) (hqm : ∀ d ∈ D, qmin ≤ q d)
    (β : ℝ) (hβ : 8 * E / (qmin * ((n : ℝ) + 1)) ≤ β)
    (γ c₂ G' : ℝ) (hc₂ : 0 ≤ c₂) (hγ : 0 ≤ γ) (hG' : 0 ≤ G') (Ksm : Finset ℕ)
    (hKsm : Ksm ⊆ Icc 1 N₂)
    (hk2 : ∀ K₂ ∈ Icc 1 N₂, ∀ d ∈ D, ∀ k₁ : ℤ,
      ((𝒯.filter fun τ => τ.1 = d ∧ τ.2.1 = k₁ ∧
          nearInt γ ((((K₂ : ℤ) * q τ.1 * τ.2.2 : ℤ) : ℝ) / G)).card : ℝ) ≤
        c₂ * γ * (1 + if K₂ ∈ Ksm then G' else 0) * (n / mmin))
    (Λ X δ : ℝ) (hΛ : γ * ((E : ℝ) / G) * (N₂ + G' * Ksm.card) ≤ Λ)
    (hsec : γ * β * (1 + G') * (1 + Real.log N₂) ≤ X ^ (-(1.9 * δ))) :
    ((𝒯.filter fun τ => ∃ p ∈ Pset, ∃ K₂ ∈ Icc 1 N₂,
        (∃ c : ℤ, P p ∣ c ∧ |(K₂ : ℤ) * q τ.1 * τ.2.1 - c * G| ≤ E) ∧
        nearInt γ ((((K₂ : ℤ) * q τ.1 * τ.2.2 : ℤ) : ℝ) / G)).card : ℝ) ≤
      ((8 * Pset.card * c₂) * Λ * (2 : ℝ) ^ (-t) + (Pset.card * c₂) * X ^ (-(1.9 * δ))) *
        vol D m n := by
  have key := twobad_box D q m K₀ n hK₀ hKn mmin hmmin hm 𝒯 h𝒯 Pset P hP t hPt G E hG hE h2E N₂
    hN₂ hq hqE qmin hqmin hqm β hβ γ c₂ G' hc₂ hγ hG' Ksm hKsm hk2
  refine le_trans key ?_
  have hvol0 : 0 ≤ vol D m n := by
    unfold vol; refine sum_nonneg fun d hd => ?_
    have : (0 : ℝ) < m d := lt_of_lt_of_le hmmin (hm d hd).1
    positivity
  have hpc : 0 ≤ (Pset.card : ℝ) * c₂ := by positivity
  have h2t : (0 : ℝ) ≤ (2 : ℝ) ^ (-t) := by positivity
  have e : (Pset.card : ℝ) * c₂ * γ * ((N₂ * (8 * ((E : ℝ) / G) * (2 : ℝ) ^ (-t)) +
        β * (1 + Real.log N₂)) + G' * (Ksm.card * (8 * ((E : ℝ) / G) * (2 : ℝ) ^ (-t)) +
        β * (1 + Real.log N₂))) =
      (8 * Pset.card * c₂) * (γ * ((E : ℝ) / G) * (N₂ + G' * Ksm.card)) * (2 : ℝ) ^ (-t) +
        (Pset.card * c₂) * (γ * β * (1 + G') * (1 + Real.log N₂)) := by ring
  rw [e]
  gcongr

open scoped Classical in
/-- The values `U₁'` in a window satisfying (C3) `‖m'U₁'/M₃‖ ≤ ε₃` and (C1) `‖F·m'U₁'/M₃‖ ≤ ε₁`
of the proof of `prop:coupled_j3` (`F = g^{B_top − b_j}`, `ε₁ = g^{-W+2ρ}`, `ε₃ = R^{-1/2}`). -/
def C13set (Swin : Finset ℤ) (m' M₃ F : ℤ) (ε₁ ε₃ : ℝ) : Finset ℤ :=
  Swin.filter fun U => nearInt ε₃ (((m' * U : ℤ) : ℝ) / (M₃ : ℝ)) ∧
    nearInt ε₁ (((F * (m' * U) : ℤ) : ℝ) / (M₃ : ℝ))

open scoped Classical in
/-- **Proposition `prop:coupled_j3` on the box** (Paper: D11 §4, Proposition `prop:coupled_j3`,
proof). Data `κ` (the paper's `(S, S₁, m')`, after `hK_j = Sm'`, `k₁ = S₁k₁'`) with a window
`Swin κ` of diameter `≤ ℓ κ` for `U₁' = q(d)k₁'`, a modulus `M₃ κ`, the separation factor
`F κ = g^{B_top − b_j}` and `gcd(m', M₃) = 1`.

Hypotheses: **the forcing step** `hcover` (every `j`-bad tuple has some `κ` for which `U₁'`
satisfies (C1), (C3) and `k₂` satisfies (C2) = `B κ`; this is the paper's "conditions
eq:cutout_cond and eq:bad_freq force"); the divisor bound `τ(U) ≤ T_m` on the windows; **the
`k₂`-count of `prop:k2_universal`** for (C2), `≤ b κ·n/m_min` uniformly in `k₁`; and the
normalisation `T_m³·(count of D11.coupled_j3_C1C3_count) ≤ a κ·|D|(n+1)` (the paper's
`#{U₁'} ≪ (QK/S₁)g^{1.25ρ+ρ₁}g^{-W+2ρ}R^{-1/2}` against the `|𝒟|K` pairs, with the multiplicity).

Proved here: the (C1)+(C3) count is `D11.coupled_j3_C1C3_count`, the multiplicity of `U₁'` is
`card_pairs_over_U`, and the product with the `k₂`-count and the sum over `κ` is `fibred_bad`:
`|Bad| ≤ (Σ_κ a κ b κ)·vol`. -/
theorem coupled_j3_box {κT : Type*} (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ)
    (n : ℕ) (hK₀ : 1 ≤ K₀) (mmin : ℝ) (hmmin : 0 < mmin)
    (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (hq0 : ∀ d ∈ D, q d ≠ 0)
    (hqdvd : ∀ d ∈ D, d.1 ∣ q d ∧ d.2.1 ∣ q d ∧ d.2.2 ∣ q d)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (Bad : Finset Tup) (hBad : Bad ⊆ 𝒯)
    (Kset : Finset κT) (S₁ : κT → ℤ) (hS₁ : ∀ κ ∈ Kset, 1 ≤ S₁ κ)
    (Swin : κT → Finset ℤ) (ℓ : κT → ℝ) (hℓ : ∀ κ ∈ Kset, 0 ≤ ℓ κ)
    (hSwin : ∀ κ ∈ Kset, ∀ x ∈ Swin κ, ∀ y ∈ Swin κ, ((x - y : ℤ) : ℝ) ≤ ℓ κ)
    (M₃ m' F : κT → ℤ) (hM₃ : ∀ κ ∈ Kset, 0 < M₃ κ) (hF : ∀ κ ∈ Kset, 0 < F κ)
    (hcop : ∀ κ ∈ Kset, IsCoprime (m' κ) (M₃ κ)) (ε₁ ε₃ : ℝ) (hε₁ : 0 ≤ ε₁) (hε₃ : 0 ≤ ε₃)
    (B : κT → Tup → Prop)
    (hcover : ∀ τ ∈ Bad, ∃ κ ∈ Kset, (S₁ κ ∣ τ.2.1 ∧
      q τ.1 * (τ.2.1 / S₁ κ) ∈ C13set (Swin κ) (m' κ) (M₃ κ) (F κ) ε₁ ε₃) ∧ B κ τ)
    (Tm : ℝ) (hTm0 : 0 ≤ Tm) (hTm : ∀ κ ∈ Kset, ∀ u ∈ Swin κ, (u.natAbs.divisors.card : ℝ) ≤ Tm)
    (a b : κT → ℝ) (ha0 : ∀ κ ∈ Kset, 0 ≤ a κ) (hb0 : ∀ κ ∈ Kset, 0 ≤ b κ)
    (hB : ∀ κ ∈ Kset, ∀ d ∈ D, ∀ k₁ : ℤ,
        ((𝒯.filter fun τ => τ.1 = d ∧ τ.2.1 = k₁ ∧ B κ τ).card : ℝ) ≤ b κ * (n / mmin))
    (hcnt : ∀ κ ∈ Kset, Tm ^ 3 * ((ℓ κ / M₃ κ + 1) * ((2 * ε₃ * F κ + 2 * ε₁ + 1) *
        (2 * ε₁ * M₃ κ / F κ + 1))) ≤ a κ * (D.card * ((n : ℝ) + 1))) :
    (Bad.card : ℝ) ≤ (∑ κ ∈ Kset, a κ * b κ) * vol D m n := by
  refine fibred_bad D m K₀ n mmin hmmin hm 𝒯 h𝒯 Bad hBad Kset
    (fun κ d k₁ => S₁ κ ∣ k₁ ∧ q d * (k₁ / S₁ κ) ∈ C13set (Swin κ) (m' κ) (M₃ κ) (F κ) ε₁ ε₃) B
    hcover a b ha0 hb0 ?_ (fun κ hκ d hd k₁ _ => hB κ hκ d hd k₁)
  intro κ hκ
  have h1 := card_pairs_over_U D q K₀ n hK₀ hD hq0 hqdvd (S₁ κ) (hS₁ κ hκ)
    (C13set (Swin κ) (m' κ) (M₃ κ) (F κ) ε₁ ε₃) Tm hTm0
    (fun u hu => hTm κ hκ u (mem_filter.mp hu).1)
  have h2 := D11.coupled_j3_C1C3_count (Swin κ) (ℓ κ) (hℓ κ hκ) (hSwin κ hκ) (M₃ κ) (m' κ) (F κ)
    (hM₃ κ hκ) (hF κ hκ) (hcop κ hκ) ε₁ ε₃ hε₁ hε₃
  refine le_trans (le_of_eq ?_) (le_trans h1 (le_trans ?_ (hcnt κ hκ)))
  · congr 2; ext x; simp only [Finset.mem_filter]
  · exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## Part 4. eq:k2_bound: the second bullet in the shape of the statement, and Quadrant D -/

lemma nearInt_add_int {w y : ℝ} (k : ℤ) : nearInt w (y + k) ↔ nearInt w y := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n - k, by push_cast; rwa [show y - (n - k) = y + k - n by ring]⟩
  · rintro ⟨n, hn⟩; exact ⟨n + k, by push_cast; rwa [show y + k - (n + k) = y - n by ring]⟩

open scoped Classical in
/-- **Proposition `prop:k2_universal`, eq:k2_bound, third bullet (Quadrant D, the residue case)**
(Paper: D11 §3, proof of eq:k2_bound, Quadrant D: "`gcd(m'd², M₁) = 1` implies that
`t₂ ↦ m'd(a₀ + dt₂) mod M₁` meets every residue class exactly once in each block of `M₁`
consecutive `t₂` … the count is at most `(L_ℓ/M₁ + 1)(2γ₀M₁ + 1)`"). For `M ≥ 1`, `a` coprime to
`M` (the paper's `a = m'd²`, `c = m'da₀`) and every `c`: `#{1 ≤ t ≤ L : ‖(c + at)/M‖ ≤ γ} ≤
(L/M + 1)(2γM + 1)`. Proved from `D11.carry_bad_count` after the shift `c ≡ ac' (mod M)`. -/
theorem k2_quadD_count (L : ℕ) (M a c : ℤ) (hM : 0 < M) (hcop : IsCoprime a M) (γ : ℝ)
    (hγ : 0 ≤ γ) :
    (((Icc (1 : ℤ) L).filter fun t => nearInt γ (((c + a * t : ℤ) : ℝ) / M)).card : ℝ) ≤
      (L / M + 1) * (2 * γ * M + 1) := by
  obtain ⟨u, v, huv⟩ := hcop
  set c' := u * c
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ t : ℤ, nearInt γ (((a * (c' + t) : ℤ) : ℝ) / M) ↔
      nearInt γ (((c + a * t : ℤ) : ℝ) / M) := by
    intro t
    have e : c + a * t = a * (c' + t) + (v * c) * M := by
      simp only [c']; linear_combination (-c) * huv
    rw [e]
    have : (((a * (c' + t) + v * c * M : ℤ) : ℝ) / M) =
        (((a * (c' + t) : ℤ) : ℝ) / M) + ((v * c : ℤ) : ℝ) := by
      push_cast; field_simp
    rw [this, nearInt_add_int]
  set f : ℤ → ℤ := fun t => c' + t
  have hf : Function.Injective f := fun x y h => by simpa [f] using h
  set S := (Icc (1 : ℤ) L).image f
  have hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ (L : ℝ) := by
    intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨t', ht', rfl⟩ := mem_image.mp hy
    rw [mem_Icc] at ht ht'
    have : f t - f t' ≤ L := by simp only [f]; omega
    exact_mod_cast this
  have hc := D11.carry_bad_count S L (by positivity) hS a M 1 a M one_pos hM (by ring) (by ring)
    ⟨u, v, huv⟩ γ hγ
  have e : ((Icc (1 : ℤ) L).filter fun t => nearInt γ (((c + a * t : ℤ) : ℝ) / M)).card =
      (S.filter fun U => nearInt γ (((a * U : ℤ) : ℝ) / M)).card := by
    rw [filter_image, card_image_of_injective _ hf]
    congr 1
    ext t
    simp only [mem_filter, f, key]
  rw [e]; exact hc

open scoped Classical in
/-- eq:k2_bound in Quadrant D, residue case, in the shape `≪ L_ℓγ₀`: if moreover `M ≤ L` (the
paper's `L_ℓ/M₁ > ½X^{9.96δ}`) and `1 ≤ 2γM` (the paper's `γ₀M₁ ≥ g^{-9}X^{5.46δ}`), the count is
`≤ 8Lγ`, with zero exceptional moduli. -/
theorem k2_quadD_bound (L : ℕ) (M a c : ℤ) (hM : 0 < M) (hcop : IsCoprime a M) (γ : ℝ)
    (hγ : 0 ≤ γ) (hML : (M : ℝ) ≤ L) (hγM : 1 ≤ 2 * γ * M) :
    (((Icc (1 : ℤ) L).filter fun t => nearInt γ (((c + a * t : ℤ) : ℝ) / M)).card : ℝ) ≤
      8 * L * γ := by
  have h := k2_quadD_count L M a c hM hcop γ hγ
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (L : ℝ) / M + 1 ≤ 2 * (L / M) := by
    have : 1 ≤ (L : ℝ) / M := by rw [le_div_iff₀ hMr]; linarith
    linarith
  have h2 : 2 * γ * M + 1 ≤ 4 * γ * M := by linarith
  calc _ ≤ (L / M + 1) * (2 * γ * M + 1) := h
    _ ≤ (2 * (L / M)) * (4 * γ * M) := by gcongr
    _ = 8 * L * γ := by field_simp; ring

open scoped Classical in
/-- **eq:k2_bound, second bullet, in the shape of the statement** (Paper: D11 §3, proof of
eq:k2_bound, "Quadrants A, B, C with `M₁ > g^{3W}(qd₁g₀)`", and the monotone case of Quadrant D).
From `D11.k2_monotone_count`: if `0 < θ ≤ γ ≤ 1/2` and the arc `Lθ ≥ m'/(4G')`
(`G' = g^{0.25ρ} ≥ 1`, `m' ≥ 1`; the paper's `L_ℓθ₂ ≥ ¼m'g^{-0.25ρ}`), the count is
`≤ 30Lγ` when `m' ≥ G'` and `≤ 30Lγ·G'` when `m' < G'`: eq:k2_bound with constant 30. -/
theorem k2_monotone_bullet (L : ℕ) (hL : 1 ≤ L) (x₀ θ γ : ℝ) (hθ : 0 < θ) (hθγ : θ ≤ γ)
    (hγ : γ ≤ 1 / 2) (m' G' : ℝ) (hm' : 1 ≤ m') (hG' : 1 ≤ G')
    (harc : m' / (4 * G') ≤ L * θ) :
    (((Icc (1 : ℤ) L).filter fun t : ℤ => nearInt γ (x₀ + t * θ)).card : ℝ) ≤
      30 * L * γ * (if G' ≤ m' then 1 else G') := by
  have h := D11.k2_monotone_count L hL x₀ θ γ hθ hθγ hγ
  have hLθ : 0 < (L : ℝ) * θ := by have : (1 : ℝ) ≤ L := by exact_mod_cast hL
                                   positivity
  have hinv : 1 / ((L : ℝ) * θ) ≤ 4 * G' / m' := by
    rw [div_le_div_iff₀ hLθ (by linarith)]
    rw [div_le_iff₀ (by positivity)] at harc
    linarith
  have hγ0 : 0 ≤ γ := le_trans hθ.le hθγ
  have hLγ : 0 ≤ 6 * (L : ℝ) * γ := by positivity
  refine le_trans h ?_
  split_ifs with hc
  · have : 4 * G' / m' ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  · have : 4 * G' / m' ≤ 4 * G' := by rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith

/-! ## Part 5. The sum over `g₀`, one dyadic box, and the Type II bound -/

/-- **The sum over `g₀ ≤ G₀`** (Paper: D11 §5.3, "substituting into eq:cs_outer"; the off-diagonal
terms with `g₀ ≤ G₀`). If the off-diagonal contribution for each `g₀ ∈ [1, G₀]` is at most
`C·Y/g₀²` (the shape of `D11Section5Fix.offdiag_box_total'`, with `Y = X^{2-2η_II}` and `C`
uniform in `g₀`), the sum over `g₀` is at most `2C·Y` (`Σ g₀^{-2} ≤ 2`, `D11.sum_inv_sq_le_two`). -/
theorem offdiag_sum_g0 (G₀ : ℕ) (hG₀ : 1 ≤ G₀) (off : ℕ → ℝ) (C Y : ℝ) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    (hoff : ∀ g₀ ∈ Icc 1 G₀, off g₀ ≤ C * Y / (g₀ : ℝ) ^ 2) :
    ∑ g₀ ∈ Icc 1 G₀, off g₀ ≤ 2 * C * Y := by
  have h2 := D11.sum_inv_sq_le_two G₀ hG₀
  have hG : (0 : ℝ) ≤ 1 / (G₀ : ℝ) := by positivity
  calc ∑ g₀ ∈ Icc 1 G₀, off g₀ ≤ ∑ g₀ ∈ Icc 1 G₀, C * Y * (1 / (g₀ : ℝ) ^ 2) :=
        sum_le_sum fun g₀ hg₀ => by rw [mul_one_div]; exact hoff g₀ hg₀
    _ = C * Y * ∑ g₀ ∈ Icc 1 G₀, (1 / (g₀ : ℝ) ^ 2) := by rw [mul_sum]
    _ ≤ C * Y * 2 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hY); linarith
    _ = 2 * C * Y := by ring

/-- **`|S(D₁', D₂')|²` for one dyadic box** (Paper: D11 eq:cs_outer, Lemma `lem:diag_g0`, §5.3).
eq:cs_outer bounds `|S|²` by `D₁'M` times the sum over tuples; split it into the diagonal
`k₁ = k₂` (Lemma `lem:diag_g0`(1)), the off-diagonal terms with `g₀ ≤ G₀` (one term per `g₀`,
each `≤ C_off·X^{2-2η}/g₀²` by `offdiag_box_total'`) and those with `g₀ > G₀`
(Lemma `lem:diag_g0`(2)). If the diagonal and large-`g₀` parts are `≤ C_d X^{2-2η}` and
`≤ C_l X^{2-2η}`, then `|S|² ≤ (C_d + 2C_off + C_l)·X^{2-2η}`. (eq:cs_outer itself, the
Cauchy–Schwarz step, is the hypothesis `hCS`; the diagonal and large-`g₀` counts are
`D11.diag_g0_diagonal`, `D11.offdiag_term`, `D11.offdiag_tail_sum`, and their exponents
`D11Params.diag_terms`, `D11Params.offdiag_term`; each exponent `61.99δ`, `72δ`, `0.0005δ` is
`≥ 2η_II` by `D11Section5Fix.bad_sets_vs_etaII'`.) -/
theorem S_sq_box (Ssq diag large X η : ℝ) (G₀ : ℕ) (hG₀ : 1 ≤ G₀) (off : ℕ → ℝ)
    (Cd Coff Cl : ℝ) (hCoff : 0 ≤ Coff) (hX : 0 < X)
    (hCS : Ssq ≤ diag + ∑ g₀ ∈ Icc 1 G₀, off g₀ + large)
    (hdiag : diag ≤ Cd * X ^ (2 - 2 * η))
    (hoff : ∀ g₀ ∈ Icc 1 G₀, off g₀ ≤ Coff * X ^ (2 - 2 * η) / (g₀ : ℝ) ^ 2)
    (hlarge : large ≤ Cl * X ^ (2 - 2 * η)) :
    Ssq ≤ (Cd + 2 * Coff + Cl) * X ^ (2 - 2 * η) := by
  have h := offdiag_sum_g0 G₀ hG₀ off Coff (X ^ (2 - 2 * η)) hCoff (by positivity) hoff
  linarith

/-- `√(C·X^{2-2η}) = √C·X^{1-η}`. -/
lemma sqrt_rpow_two {C X η : ℝ} (hC : 0 ≤ C) (hX : 0 < X) :
    Real.sqrt (C * X ^ (2 - 2 * η)) = Real.sqrt C * X ^ (1 - η) := by
  have e : X ^ (2 - 2 * η) = (X ^ (1 - η)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; push_cast; ring_nf
  rw [e, Real.sqrt_mul hC, Real.sqrt_sq (by positivity)]

/-- **From the boxes to the Type II sum** (Paper: D11 Theorem `thm:bilinear_typeII`, proof: "Split
`d₁ ≤ D₁` and `d₂ ≤ D₂` into `O((log X)²)` dyadic boxes … taking square roots gives
eq:bilinear_typeII"). If the bilinear sum is at most the sum of `|S(D₁', D₂')|` over a finite set
of dyadic boxes plus a remainder `R` (the discarded `k ∉ 𝒦` and the `E_all` tuples, already
counted), and each `|S(D₁', D₂')|² ≤ C·X^{2-2η}`, then the sum is at most
`#boxes·√C·X^{1-η} + R`. -/
theorem typeII_from_boxes {β : Type*} (boxes : Finset β) (Sabs : β → ℝ) (Tot R C X η : ℝ)
    (hC : 0 ≤ C) (hX : 0 < X) (hS0 : ∀ b ∈ boxes, 0 ≤ Sabs b)
    (hsplit : Tot ≤ ∑ b ∈ boxes, Sabs b + R)
    (hbox : ∀ b ∈ boxes, Sabs b ^ 2 ≤ C * X ^ (2 - 2 * η)) :
    Tot ≤ boxes.card * Real.sqrt C * X ^ (1 - η) + R := by
  have h1 : ∀ b ∈ boxes, Sabs b ≤ Real.sqrt C * X ^ (1 - η) := by
    intro b hb
    rw [← sqrt_rpow_two hC hX, ← Real.sqrt_sq (hS0 b hb)]
    exact Real.sqrt_le_sqrt (hbox b hb)
  have h2 : ∑ b ∈ boxes, Sabs b ≤ boxes.card * (Real.sqrt C * X ^ (1 - η)) := by
    calc ∑ b ∈ boxes, Sabs b ≤ ∑ _b ∈ boxes, Real.sqrt C * X ^ (1 - η) := sum_le_sum h1
      _ = boxes.card * (Real.sqrt C * X ^ (1 - η)) := by rw [sum_const, nsmul_eq_mul]
  linarith

/-- **The Type II bound of Theorem `thm:bilinear_typeII` from the per-box inputs, with the printed
`η_II`** (Paper: D11 Theorem `thm:bilinear_typeII`, eq:bilinear_typeII, eq:explicit_eta). For each
dyadic box `b`: eq:cs_outer (`hCS`), the diagonal and large-`g₀` bounds, and for each `g₀ ≤ G₀`
the off-diagonal bound `≤ 6C_off·X^{2-2η_II}/g₀²` (the output of
`D11Section5Fix.offdiag_box_total'`, with `C_off = Σ_iC_i + C₂' + A(C₂Λ + C₀)`). Then the
bilinear sum is at most `#boxes·√(C_d + 12C_off + C_l)·X^{1-η_II} + R`. With `#boxes ≪ (log X)²`
and `Λ = L^{2ω(g)}` inside `C_off` this is the saving `X^{-η_II}` up to `(log X)^{O(1)}` and `X^{o(1)}`,
as recorded after the theorem. -/
theorem typeII_etaII {β : Type*} (boxes : Finset β) (Tot R X g δ η : ℝ) (hX : 0 < X)
    (Sabs : β → ℝ) (hS0 : ∀ b ∈ boxes, 0 ≤ Sabs b)
    (hsplit : Tot ≤ ∑ b ∈ boxes, Sabs b + R)
    (G₀ : ℕ) (hG₀ : 1 ≤ G₀) (diag large : β → ℝ) (off : β → ℕ → ℝ)
    (Cd Coff Cl : ℝ) (hCd : 0 ≤ Cd) (hCoff : 0 ≤ Coff) (hCl : 0 ≤ Cl)
    (hCS : ∀ b ∈ boxes, Sabs b ^ 2 ≤ diag b + ∑ g₀ ∈ Icc 1 G₀, off b g₀ + large b)
    (hdiag : ∀ b ∈ boxes, diag b ≤ Cd * X ^ (2 - 2 * etaII' g δ η))
    (hoff : ∀ b ∈ boxes, ∀ g₀ ∈ Icc 1 G₀,
      off b g₀ ≤ 6 * Coff * X ^ (2 - 2 * etaII' g δ η) / (g₀ : ℝ) ^ 2)
    (hlarge : ∀ b ∈ boxes, large b ≤ Cl * X ^ (2 - 2 * etaII' g δ η)) :
    Tot ≤ boxes.card * Real.sqrt (Cd + 12 * Coff + Cl) * X ^ (1 - etaII' g δ η) + R := by
  refine typeII_from_boxes boxes Sabs Tot R _ X _ (by positivity) hX hS0 hsplit ?_
  intro b hb
  have h := S_sq_box (Sabs b ^ 2) (diag b) (large b) X (etaII' g δ η) G₀ hG₀ (off b) Cd
    (6 * Coff) Cl (by positivity) hX (hCS b hb) (hdiag b hb) (hoff b hb) (hlarge b hb)
  linarith

/-! ## Part 6. The good-tuple chain: the display it ends in (a named `Prop`) and the root step -/

/-- **The good-tuple chain of §5 as one named statement** (not proved here). Paper: D11 §5, from
eq:weyl_cube through §5.1 (carry buffers, eq:carry_total), Lemma `lem:torus_2d`, the
Fubini–Koksma–Hlawka step of §5.3 and the Gowers closure with eq:gowers_1d, ending in the display
"`|(1/T)Σ_{t≤T}Φ₀(t)|^{2^{s+2}} ≤ … + O_s(g^{-ρ₁} + g^{-0.475ρ})`" with the Gowers term
"`≪_{g,b,s} g^{2ρ₁ − 2^{s+2}η_Gow(ρ+ρ₁)} ≤ g^{-14ρ₁}`". For a tuple `τ` with normalised inner sum
`avg τ = |(1/T)Σ_{t≤T}Φ₀(t)|`: outside the bad sets,
`avg τ ^ {2^{s+2}} ≤ C₁g^{-14ρ₁} + C₂(g^{-ρ₁} + g^{-0.475ρ})`. -/
def GoodTupleCube {α : Type*} (good : α → Prop) (avg : α → ℝ) (s : ℕ) (g ρ ρ₁ C₁ C₂ : ℝ) :
    Prop :=
  ∀ τ, good τ → avg τ ^ (2 ^ (s + 2)) ≤
    C₁ * g ^ (-(14 * ρ₁)) + C₂ * (g ^ (-ρ₁) + g ^ (-(0.475 * ρ)))

/-- **The root step of §5.3** (Paper: D11 §5.3, "Taking the `2^{-(s+2)}`-th root"): if
`x ≥ 0` and `x^{2^{s+2}} ≤ C₁g^{-14ρ₁} + C₂(g^{-ρ₁} + g^{-0.475ρ})` with `g ≥ 1`,
`0 ≤ ρ₁ ≤ 0.475ρ` (`ρ₁ ≤ 0.025ρ`, `D11Params.rho1_small`), `C₁, C₂ ≥ 0`, then
`x ≤ (C₁ + 2C₂)^{1/2^{s+2}}·g^{-ρ₁/2^{s+2}}`: the rooted saving of the assembly. -/
theorem root_step {x g ρ ρ₁ C₁ C₂ : ℝ} (s : ℕ) (hx : 0 ≤ x) (hg : 1 ≤ g) (hρ₁ : 0 ≤ ρ₁)
    (hρ : ρ₁ ≤ 0.475 * ρ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h : x ^ (2 ^ (s + 2)) ≤ C₁ * g ^ (-(14 * ρ₁)) + C₂ * (g ^ (-ρ₁) + g ^ (-(0.475 * ρ)))) :
    x ≤ (C₁ + 2 * C₂) ^ ((1 : ℝ) / 2 ^ (s + 2)) * g ^ (-(ρ₁ / 2 ^ (s + 2))) := by
  have hg0 : 0 < g := by linarith
  have e14 : g ^ (-(14 * ρ₁)) ≤ g ^ (-ρ₁) := Real.rpow_le_rpow_of_exponent_le hg (by linarith)
  have e475 : g ^ (-(0.475 * ρ)) ≤ g ^ (-ρ₁) := Real.rpow_le_rpow_of_exponent_le hg (by linarith)
  have hK : x ^ (2 ^ (s + 2)) ≤ (C₁ + 2 * C₂) * g ^ (-ρ₁) := by
    have h1 : C₁ * g ^ (-(14 * ρ₁)) ≤ C₁ * g ^ (-ρ₁) := mul_le_mul_of_nonneg_left e14 hC₁
    have h2 : C₂ * (g ^ (-ρ₁) + g ^ (-(0.475 * ρ))) ≤ C₂ * (2 * g ^ (-ρ₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂
    nlinarith
  set N : ℕ := 2 ^ (s + 2)
  have hN : (N : ℝ) = 2 ^ (s + 2) := by simp [N]
  have hN0 : N ≠ 0 := by positivity
  have hroot : x = (x ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hN0).symm
  have hgp : 0 ≤ g ^ (-ρ₁) := by positivity
  rw [hroot]
  calc (x ^ N) ^ ((N : ℝ)⁻¹) ≤ ((C₁ + 2 * C₂) * g ^ (-ρ₁)) ^ ((N : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hK (by positivity)
    _ = (C₁ + 2 * C₂) ^ ((N : ℝ)⁻¹) * (g ^ (-ρ₁)) ^ ((N : ℝ)⁻¹) :=
        Real.mul_rpow (by positivity) hgp
    _ = (C₁ + 2 * C₂) ^ ((1 : ℝ) / 2 ^ (s + 2)) * g ^ (-(ρ₁ / 2 ^ (s + 2))) := by
        rw [← Real.rpow_mul hg0.le, hN]
        congr 1
        · rw [one_div]
        · congr 1; ring

/-- **The hypothesis `hgood` of the assembly from the good-tuple chain** (Paper: D11 §5.3): if
`S τ = T·avg τ` with `avg ≥ 0` and `GoodTupleCube` holds on the good tuples, then
`S τ ≤ T·(C₀g^{-ρ₁/2^{s+2}})` there, with `C₀ = (C₁ + 2C₂)^{1/2^{s+2}}`. So the only part of the
good-tuple saving that remains a hypothesis is `GoodTupleCube` itself. -/
theorem hgood_of_cube {α : Type*} (good : α → Prop) (avg S : α → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (s : ℕ) {g ρ ρ₁ C₁ C₂ : ℝ} (hg : 1 ≤ g) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ 0.475 * ρ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (havg : ∀ τ, 0 ≤ avg τ) (hS : ∀ τ, S τ = T * avg τ)
    (hcube : GoodTupleCube good avg s g ρ ρ₁ C₁ C₂) :
    ∀ τ, good τ → S τ ≤ T * ((C₁ + 2 * C₂) ^ ((1 : ℝ) / 2 ^ (s + 2)) *
      g ^ (-(ρ₁ / 2 ^ (s + 2)))) := by
  intro τ hτ
  rw [hS τ]
  exact mul_le_mul_of_nonneg_left (root_step s (havg τ) hg hρ₁ hρ hC₁ hC₂ (hcube τ hτ)) hT

end

end D11Section5b
end DigitSums

#print axioms DigitSums.D11Section5b.floor_bounds
#print axioms DigitSums.D11Section5b.hrate_of_floors
#print axioms DigitSums.D11Section5b.offdiag_assembly_floors
#print axioms DigitSums.D11Section5b.carry_bad1_rpow
#print axioms DigitSums.D11Section5b.sw_mem_boxT
#print axioms DigitSums.D11Section5b.carry_bad2_rpow
#print axioms DigitSums.D11Section5b.carry_bad_union
#print axioms DigitSums.D11Section5b.fibred_bad
#print axioms DigitSums.D11Section5b.card_pairs_over_U
#print axioms DigitSums.D11Section5b.j2_k1_box
#print axioms DigitSums.D11Section5b.j2_sum
#print axioms DigitSums.D11Section5b.twobad_box
#print axioms DigitSums.D11Section5b.twobad_box_shape
#print axioms DigitSums.D11Section5b.coupled_j3_box
#print axioms DigitSums.D11Section5b.k2_quadD_count
#print axioms DigitSums.D11Section5b.k2_quadD_bound
#print axioms DigitSums.D11Section5b.k2_monotone_bullet
#print axioms DigitSums.D11Section5b.offdiag_sum_g0
#print axioms DigitSums.D11Section5b.S_sq_box
#print axioms DigitSums.D11Section5b.typeII_from_boxes
#print axioms DigitSums.D11Section5b.typeII_etaII
#print axioms DigitSums.D11Section5b.root_step
#print axioms DigitSums.D11Section5b.hgood_of_cube
