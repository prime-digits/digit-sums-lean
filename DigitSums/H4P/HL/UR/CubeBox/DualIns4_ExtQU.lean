import DigitSums.H4.IntPQUniformBlock
import DigitSums.H4P.HL.UR.CubeBox.DualIns4_BlockExt

/-!
# DualIns4 (N6c, step 1 of Q12889/NEXT-ATTACK): the extended block-deletion inputs `BDeleteExtQU`,
`BUniformExtQU` with the Fejér `σ`-average kept inside the core

The extended cube of `tmeanExt` is the abstract block-deletion instance with `N + r` corner
coordinates: the corner `(ω, ω')` has offset `m_ω + a_ω (ω'·σ)` and the SAME slope `a_ω`
(`spExt`).  `F0_spExt` (PROVED) identifies its digit part with the `r`-cube in `y` of the base digit
part.  The `σ`-average is `extMean` (Fejér weights of total mass `1`, `extMean_mass`);
`extMean_pow_le` is the Jensen step that turns the `σ`-average of norms into the `σ`-average of the
`2^K'`-th powers (the step `tmean_dw_pow_le` does at the real terminal).

`BDeleteExtQU`, `BUniformExtQU` (OPEN, exact signatures): the two inputs of `bCorePQU_of` for the
extended cube, with the Fejér scale `fejerScale Y = ⌊√Y⌋` (`fejer_phase_le` then gives the averaged
identity-line phase `≤ 1/(4 J² Y^{-1/2}) ≈ Y^{-1/2}`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.DualIns4

open H4 H4.Int H4.IntP H4.IntPQ H4.IntPQU
open H4P.SpecHL (conjPow cubeWeight)
open H4P.HL.UR (fejerWeight)

noncomputable section

/-- the Fejér scale used by the extended core: `⌊√Y⌋`. -/
def fejerScale (Y : ℕ) : ℕ := Nat.sqrt Y

theorem fejerScale_bounds (Y : ℕ) (hY : 1 ≤ Y) : 1 ≤ fejerScale Y ∧ fejerScale Y ≤ Y :=
  ⟨Nat.sqrt_pos.mpr hY, Nat.sqrt_le_self Y⟩

/-- the `σ`-average with Fejér weights (`r` directions, scale `J`). -/
def extMean (r J : ℕ) (G : (Fin r → ℤ) → ℝ) : ℝ :=
  ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (σ j)) * G σ

theorem extMean_mass (r J : ℕ) (hJ : 1 ≤ J) : extMean r J (fun _ => 1) = 1 := by
  unfold extMean
  simp only [mul_one]
  rw [← Finset.prod_univ_sum (fun _ : Fin r => Ioo (-(J : ℤ)) J) (fun _ s => fejerWeight J s)]
  exact Finset.prod_eq_one fun j _ => fejerWeight_sum_eq_one J hJ

theorem extMean_mono (r J : ℕ) (G G' : (Fin r → ℤ) → ℝ) (h : ∀ σ, G σ ≤ G' σ) :
    extMean r J G ≤ extMean r J G' :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ)
    (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (σ j))

theorem extMean_add (r J : ℕ) (G G' : (Fin r → ℤ) → ℝ) :
    extMean r J (fun σ => G σ + G' σ) = extMean r J G + extMean r J G' := by
  unfold extMean
  simp only [mul_add, Finset.sum_add_distrib]

theorem extMean_const_add (r J : ℕ) (hJ : 1 ≤ J) (G : (Fin r → ℤ) → ℝ) (c : ℝ) :
    extMean r J (fun σ => G σ + c) = extMean r J G + c := by
  rw [extMean_add]
  have : extMean r J (fun _ => c) = c := by
    have h := extMean_mass r J hJ
    unfold extMean at h ⊢
    simp only [mul_one] at h
    simp only [← Finset.sum_mul, h, one_mul]
  rw [this]

/-- **PROVED (Jensen in `σ`)**: the `n`-th power of the `σ`-average of nonnegative values is at most
the `σ`-average of the `n`-th powers. -/
theorem extMean_pow_le (r J : ℕ) (hJ : 1 ≤ J) (G : (Fin r → ℤ) → ℝ) (hG : ∀ σ, 0 ≤ G σ) (n : ℕ) :
    (extMean r J G) ^ n ≤ extMean r J (fun σ => G σ ^ n) := by
  have hm := extMean_mass r J hJ
  unfold extMean at hm ⊢
  simp only [mul_one] at hm
  exact Real.pow_arith_mean_le_arith_mean_pow
    (Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J))
    (fun σ => ∏ j : Fin r, fejerWeight J (σ j)) G
    (fun σ _ => Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (σ j)) hm
    (fun σ _ => hG σ) n

/-- the abstract affine data of the extended cube: the `r` extra coordinates carry the `y`-shifts
`σ_j`; the corner `(ω, ω')` has offset `m_ω + a_ω (ω'·σ)` and slope `a_ω` (all `(0, ω')` are glued
to `(0, 0)` as far as the slope is concerned). -/
def spExt {N : ℕ} (r : ℕ) (sp : claimPQ_block_deletion_Smp N) (σ : Fin r → ℤ) :
    claimPQ_block_deletion_Smp (N + r) where
  m := fun ω => sp.m (fun i => ω (Fin.castAdd r i)) +
    sp.a (fun i => ω (Fin.castAdd r i)) * ∑ j : Fin r, if ω (Fin.natAdd N j) then σ j else 0
  a := fun ω => sp.a (fun i => ω (Fin.castAdd r i))

/-- the shift `ω'·σ` of the cube vertex. -/
def vshift {r : ℕ} (ω' : Fin r → Bool) (σ : Fin r → ℤ) : ℤ := ∑ j : Fin r, if ω' j then σ j else 0

theorem cpow_append {N r : ℕ} (ω : Fin N → Bool) (ω' : Fin r → Bool) (z : ℂ) :
    H4.cpow (Fin.append ω ω') z = conjPow (cubeWeight ω) (conjPow (cubeWeight ω') z) := by
  have h1 : ∀ {s : ℕ} (f : Fin s → Bool),
      (Finset.univ.filter (fun i => f i = true)).card = ∑ i, if f i = true then 1 else 0 := by
    intro s f; rw [Finset.card_filter]
  have hcard : (Finset.univ.filter (fun i => Fin.append ω ω' i = true)).card
      = cubeWeight ω + cubeWeight ω' := by
    unfold cubeWeight
    rw [h1, h1, h1, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  unfold H4.cpow conjPow
  rw [hcard]
  by_cases h1 : Even (cubeWeight ω) <;> by_cases h2 : Even (cubeWeight ω') <;>
    simp [h1, h2, Nat.even_add]

theorem conjPow_prod {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℂ) :
    conjPow k (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow k (f i) := by
  unfold conjPow
  split_ifs <;> simp [map_prod]

/-- **PROVED**: the digit part of the extended instance is the `r`-cube in `y` of the base digit
part (the Fejér-translate form used in `tmeanExt`). -/
theorem F0_spExt (ct : Ctx) {N r : ℕ} (sp : claimPQ_block_deletion_Smp N) (σ : Fin r → ℤ)
    (γ : ℝ) (y : ℤ) :
    claimPQ_block_deletion_F0 ct (spExt r sp σ) γ y =
      ∏ ω' : Fin r → Bool, conjPow (cubeWeight ω')
        (claimPQ_block_deletion_F0 ct sp γ (y + vshift ω' σ)) := by
  unfold claimPQ_block_deletion_F0
  let e : (Fin N → Bool) × (Fin r → Bool) ≃ (Fin (N + r) → Bool) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun ω => (fun i => ω (Fin.castAdd r i), fun j => ω (Fin.natAdd N j))
      left_inv := fun p => by
        ext <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun ω => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  rw [conjPow_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp only [e, Equiv.coe_fn_mk, cpow_append]
  have hm : claimPQ_block_deletion_m ct (spExt r sp σ) (Fin.append ω ω')
      + claimPQ_block_deletion_a ct (spExt r sp σ) (Fin.append ω ω') * y
      = claimPQ_block_deletion_m ct sp ω
        + claimPQ_block_deletion_a ct sp ω * (y + vshift ω' σ) := by
    simp only [claimPQ_block_deletion_m, claimPQ_block_deletion_a, spExt, vshift,
      Fin.append_left, Fin.append_right]
    ring
  rw [hm]
  have hc : H4.cpow ω (Spec.e (γ * ↑(Spec.sb ct.b ((claimPQ_block_deletion_m ct sp ω
      + claimPQ_block_deletion_a ct sp ω * (y + vshift ω' σ)) % ↑ct.Q))))
      = conjPow (cubeWeight ω) (Spec.e (γ * ↑(Spec.sb ct.b ((claimPQ_block_deletion_m ct sp ω
      + claimPQ_block_deletion_a ct sp ω * (y + vshift ω' σ)) % ↑ct.Q)))) := rfl
  rw [hc]
  unfold conjPow
  split_ifs <;> simp

/-- the retained block's `(K + r)`-cube: the `K` block-deletion directions `τ - τ'` followed by the
`r` Fejér `y`-shifts `σ` (the corners `(0, ω')` glued to `(0, 0)`). -/
def gExtCube (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ) {K r : ℕ}
    (h : Fin K → ℤ) (σ : Fin r → ℤ) : ℤ → ℂ :=
  claim_block_deletion_cube (K + r) (Fin.append h σ) (claimPQ_block_deletion_g ct sp γ ℓ)

/-- **OPEN (exact signature)**: `claimPQ_block_deletion_delete` for the extended cube.  The
`σ`-average (Fejér scale `⌊√Y⌋`) of the `y`-mean norm of the extended digit part is at most the
`σ`-average of the retained block's `(K + r)`-cube, up to a power saving.  The tests `T9` are taken
for the BASE data `sp` only (the identity-line clause at the glued corners is not assumed). -/
def BDeleteExtQU (b d : ℕ) (γ : ℝ) (D r : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      extMean r (fejerScale (cts ν K).Y) (fun σ =>
        ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
          (claimPQ_block_deletion_F0 (cts ν K) (spExt r sp σ) γ))‖)
        ≤ extMean r (fejerScale (cts ν K).Y) (fun σ =>
            ‖avg (cts ν K).Y (gExtCube (cts ν K) sp γ ℓ (τ - τ') σ)‖)
          + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **OPEN (exact signature)**: `claimPQ_block_deletion_uniform` for the extended cube: the
retained block's `σ`-averaged `(K + r)`-cube mean is bounded by the block model `Φ` at the
`K + r` directions `(α(τ - τ'), a₀ σ_j / b^B)`. -/
def BUniformExtQU (b d : ℕ) (γ : ℝ) (D r : ℕ) (u : ℝ) : Prop :=
  PRegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    FBQU b d u pr (fun P cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      extMean r (fejerScale (cts ν K).Y) (fun σ =>
        ‖avg (cts ν K).Y (gExtCube (cts ν K) sp γ ℓ (τ - τ') σ)‖)
        ≤ extMean r (fejerScale (cts ν K).Y) (fun σ =>
            ‖claim_block_deletion_Phi b γ ((cts ν K).lexp ℓ) _
              (Fin.append (claimPQ_block_deletion_alpha (cts ν K) sp (τ - τ'))
                (fun j : Fin r => (claimPQ_block_deletion_a (cts ν K) sp (fun _ => false) : ℝ)
                  * (σ j) / (b : ℝ) ^ (IntQ.C2.B (cts ν K))))‖)
          + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- the combined step-1 input of `bCorePQU_of` for the extended cube. -/
def BStep1ExtQU (b d : ℕ) (γ : ℝ) (D r : ℕ) (u : ℝ) : Prop :=
  BDeleteExtQU b d γ D r u ∧ BUniformExtQU b d γ D r u

theorem alpha_append (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) {K r : ℕ}
    (h : Fin K → ℤ) (σ : Fin r → ℤ) :
    claimPQ_block_deletion_alpha ct sp (Fin.append h σ)
      = Fin.append (claimPQ_block_deletion_alpha ct sp h)
          (fun j : Fin r => (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) * (σ j)
            / (ct.b : ℝ) ^ (IntQ.C2.B ct)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [claimPQ_block_deletion_alpha, Fin.append_left, Fin.append_right]

/-- **PROVED (per context, every `σ`)**: `BUniformExtQU` at one context, from the proved
`claimPQ_block_deletion_uniform_ct` applied to the `K + r` directions `(h, σ)`; only the base tests
`T9` of `sp` are used (no identity-line clause at the glued corners). -/
theorem uniformExt_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N)
    (γ ℓ θ : ℝ) (hθ : 0 < θ) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 100)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hlB : ct.lexp ℓ ≤ (IntQ.C2.B ct)) (hBA : (IntQ.C2.B ct) ≤ ct.A)
    (hprevB : IntQ.block_deletion_prev ct ℓ (IntQ.C2.B ct) = (IntQ.C2.B ct) - ct.lexp ℓ)
    (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ)
    (hp : claimPQ_block_deletion_T9 ct ℓ sp) {K : ℕ} (h : Fin K → ℤ) (r : ℕ) (σ : Fin r → ℤ) :
    ‖avg ct.Y (gExtCube ct sp γ ℓ h σ)‖
      ≤ ‖claim_block_deletion_Phi ct.b γ (ct.lexp ℓ) (K + r)
            (Fin.append (claimPQ_block_deletion_alpha ct sp h)
              (fun j : Fin r => (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) * (σ j)
                / (ct.b : ℝ) ^ (IntQ.C2.B ct)))‖
        + 2 ^ (K + r + 1) * 14 * ((ct.b : ℝ) ^ ct.ν) ^ (-(θ / 4)) := by
  have := claimPQ_block_deletion_uniform_ct ct hb sp γ ℓ θ hθ hℓ0 hℓ hLX hYX hlB hBA hprevB hBE hp
    (K + r) (Fin.append h σ)
  rwa [alpha_append] at this

/-- **PROVED**: the `σ`-averaged form (the content of `BUniformExtQU` at one context). -/
theorem uniformExt_ct_mean (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N)
    (γ ℓ θ : ℝ) (hθ : 0 < θ) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 100)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hlB : ct.lexp ℓ ≤ (IntQ.C2.B ct)) (hBA : (IntQ.C2.B ct) ≤ ct.A)
    (hprevB : IntQ.block_deletion_prev ct ℓ (IntQ.C2.B ct) = (IntQ.C2.B ct) - ct.lexp ℓ)
    (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ)
    (hp : claimPQ_block_deletion_T9 ct ℓ sp) {K : ℕ} (h : Fin K → ℤ) (r J : ℕ) (hJ : 1 ≤ J) :
    extMean r J (fun σ => ‖avg ct.Y (gExtCube ct sp γ ℓ h σ)‖)
      ≤ extMean r J (fun σ => ‖claim_block_deletion_Phi ct.b γ (ct.lexp ℓ) (K + r)
            (Fin.append (claimPQ_block_deletion_alpha ct sp h)
              (fun j : Fin r => (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) * (σ j)
                / (ct.b : ℝ) ^ (IntQ.C2.B ct)))‖)
        + 2 ^ (K + r + 1) * 14 * ((ct.b : ℝ) ^ ct.ν) ^ (-(θ / 4)) := by
  rw [← extMean_const_add r J hJ]
  exact extMean_mono r J _ _ fun σ =>
    uniformExt_ct ct hb sp γ ℓ θ hθ hℓ0 hℓ hLX hYX hlB hBA hprevB hBE hp h r σ

/-- **PROVED**: telescoping bound for products of `1`-bounded complex numbers. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hpb : ‖∏ i ∈ s, b i‖ ≤ 1 :=
      (norm_prod _ _).le.trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hb i)
    have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 :=
      (norm_prod _ _).le.trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ha i)
    calc ‖a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i‖
        = ‖(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := by ring_nf
      _ ≤ ‖a j - b j‖ * ‖∏ i ∈ s, a i‖ + ‖b j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by
          have h1 : ‖a j - b j‖ * ‖∏ i ∈ s, a i‖ ≤ ‖a j - b j‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hpa
          have h2 : ‖b j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ :=
            (mul_le_of_le_one_left (norm_nonneg _) (hb j)).trans ih
          linarith

/-- **PROVED**: pointwise perturbation of the `r`-cube in `y`: if `A`, `B` are `1`-bounded and agree
at every `y + ω'·σ` the cubes agree, and in general differ by at most `2 · #{ω' : A ≠ B at
y + ω'·σ}`. -/
theorem rcube_perturb {r : ℕ} (A B : ℤ → ℂ) (hA : ∀ z, ‖A z‖ ≤ 1) (hB : ∀ z, ‖B z‖ ≤ 1)
    (σ : Fin r → ℤ) (y : ℤ) :
    ‖(∏ ω' : Fin r → Bool, conjPow (cubeWeight ω') (A (y + vshift ω' σ)))
        - ∏ ω' : Fin r → Bool, conjPow (cubeWeight ω') (B (y + vshift ω' σ))‖
      ≤ 2 * (((Finset.univ : Finset (Fin r → Bool)).filter
            (fun ω' => A (y + vshift ω' σ) ≠ B (y + vshift ω' σ))).card : ℝ) := by
  have hc : ∀ (k : ℕ) (z : ℂ), ‖conjPow k z‖ = ‖z‖ := by
    intro k z; unfold conjPow; split_ifs <;> simp
  refine (norm_prod_sub_prod_le _ _ _ (fun ω' => by rw [hc]; exact hA _)
    (fun ω' => by rw [hc]; exact hB _)).trans ?_
  have : ∀ ω' : Fin r → Bool, ‖conjPow (cubeWeight ω') (A (y + vshift ω' σ))
      - conjPow (cubeWeight ω') (B (y + vshift ω' σ))‖
      ≤ if A (y + vshift ω' σ) ≠ B (y + vshift ω' σ) then 2 else 0 := by
    intro ω'
    split_ifs with h
    · unfold conjPow; split_ifs
      · exact (norm_sub_le _ _).trans (by linarith [hA (y + vshift ω' σ), hB (y + vshift ω' σ)])
      · rw [← map_sub]; rw [RCLike.norm_conj]
        exact (norm_sub_le _ _).trans (by linarith [hA (y + vshift ω' σ), hB (y + vshift ω' σ)])
    · rw [not_not.mp h]; unfold conjPow; split_ifs <;> simp
  refine (Finset.sum_le_sum fun ω' _ => this ω').trans (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

end

end H4P.HL.UR.DC.DualIns4
