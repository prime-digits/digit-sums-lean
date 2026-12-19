import Mathlib
import DigitSums.H1A.Sampler

/-!
# `SamplerCore`: what `BilinearEquidist` actually says

`D40dSampler.BilinearEquidist` is **not** an intermediate step of the proof of Paper 1
`prop:sampler`: it is the `W = Λ` branch of the conclusion of `prop:sampler` itself, at the
fixed explicit constants `samplerW`, `samplerK`, restricted to `n > M_const`.  This file proves
that precisely and isolates the genuinely open content:

* `samplerLambdaAt W K` / `samplerOneAt W K`: the two branches of `prop_sampler_at W K`;
  `prop_sampler_at_iff`: `prop_sampler_at W K ↔ samplerLambdaAt W K ∧ samplerOneAt W K`.
* `bilinearEquidist_iff_lambdaAt : BilinearEquidist ↔ samplerLambdaAt samplerW samplerK` and
  `bilinearEquidist_iff_prop_sampler_at : BilinearEquidist ↔ prop_sampler_at samplerW samplerK`.
  So `BilinearEquidist` is equivalent to the (explicit-constant) conclusion; it is circular as a
  "reduction" and strictly commits to constants the paper never states.
* `prop_sampler_at_mono`: the conclusion is monotone in `(W, K)` (pointwise larger `W` shrinks
  the hypotheses, larger `K` weakens the bound).
* `BilinearEquidistExists` (paper-faithful replacement: *some* computable `W, K` work for `Λ`),
  `prop_sampler_iff_exists : prop_sampler ↔ BilinearEquidistExists`,
  `bilinearEquidist_imp_exists`, `prop_sampler_of_exists`.
* `norm_E_le_of_decomp`: the label decomposition already forces `‖E m‖ ≤ M` (so `M₀` is redundant).
* `BilinearEquidistCore` (= `BilinearEquidist` restricted to the *nontrivial regime*
  `M_const · n^M_const · (√u + 2^{-n/M_const}) < n`), `bilinearEquidist_iff_core`, and
  `core_regime_large`: in that regime `M_const² < n`.
-/

namespace D40dSamplerCore

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dBox D40dSampler
open scoped BigOperators Classical

noncomputable section

/-- The `W = Λ` branch of `prop_sampler_at W K` (all `n ≥ 1`). -/
def samplerLambdaAt (W K : ℕ → ℕ) : Prop :=
  ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
    let κ : ℝ := 1 / ((mκ : ℝ) + 5)
    let w : ℝ := 1 / ((W (Nat.pair D mκ) : ℝ) + 1)
    let M_const : ℝ := (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
      1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
      (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
      (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
      ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
        0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
        (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
        (∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
        ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
            M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const))

/-- The `W = 1` branch of `prop_sampler_at W K`. -/
def samplerOneAt (W K : ℕ → ℕ) : Prop :=
  ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
    let κ : ℝ := 1 / ((mκ : ℝ) + 5)
    let w : ℝ := 1 / ((W (Nat.pair D mκ) : ℝ) + 1)
    let M_const : ℝ := (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
      1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
      (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
      (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
      ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
        0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
        (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
        (∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
        ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((1 : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
            M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const))

/-- `prop_sampler_at W K` is exactly the conjunction of its two branches. -/
theorem prop_sampler_at_iff (W K : ℕ → ℕ) :
    prop_sampler_at W K ↔ samplerLambdaAt W K ∧ samplerOneAt W K := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
      exact h D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU _ (Or.inl rfl)
    · intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
      exact h D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU _ (Or.inr rfl)
  · rintro ⟨hΛ, h1⟩
    intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
      E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU W_fn hW
    rcases hW with rfl | rfl
    · exact hΛ D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
    · exact h1 D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU

/-- The `W = 1` branch holds unconditionally at `(samplerW, samplerK)` (proved in `Sampler.lean`). -/
theorem samplerOneAt_sampler : samplerOneAt samplerW samplerK :=
  prop_sampler_const_one

lemma samplerK_ge_64 (p : ℕ) : 64 ≤ samplerK p := by
  unfold samplerK; exact le_max_right _ _

/-- `BilinearEquidist` is *literally* the `W = Λ` branch of the conclusion of `prop:sampler`
at the explicit constants (the only difference, `n > M_const`, is absorbed by the trivial bound). -/
theorem bilinearEquidist_iff_lambdaAt :
    BilinearEquidist ↔ samplerLambdaAt samplerW samplerK := by
  constructor
  · intro hbil D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
      E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
    by_cases hn_small : (n : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    · have hM_ge4 : (4 : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1 := by
        have : (64 : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by
          exact_mod_cast samplerK_ge_64 _
        linarith
      exact le_trans
        (sampler_trivial_bound hn E M₀ hM₀ hE_bd ArithmeticFunction.vonMangoldt (Or.inl rfl))
        (small_n_absorption hn hn_small hM_ge4 hM₀ hM hu0)
    · push Not at hn_small
      exact hbil D mκ b₀ S hD n b l lo hi hn_small hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  · intro h D mκ b₀ S hD κ w M_const n b l lo hi hnM hb hl hlw h2l hpart_bd hpart_uniq
      E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
    have hn : 1 ≤ n := by
      have h0 : (0 : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by positivity
      have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by linarith) hnM
      exact_mod_cast this.le
    exact h D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
      E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU

/-- `BilinearEquidist` is equivalent to the full explicit-constant `prop_sampler_at samplerW samplerK`. -/
theorem bilinearEquidist_iff_prop_sampler_at :
    BilinearEquidist ↔ prop_sampler_at samplerW samplerK := by
  rw [prop_sampler_at_iff, bilinearEquidist_iff_lambdaAt]
  exact ⟨fun h => ⟨h, samplerOneAt_sampler⟩, fun h => h.1⟩

/-! ## `M₀` is redundant: the decomposition bounds `E` by `M` -/

lemma norm_sum_coeff_le {ι : Finset ℕ} {coeff f : ℕ → ℂ} {M : ℝ}
    (hmass : ∑ α ∈ ι, ‖coeff α‖ ≤ M) (hf : ∀ α ∈ ι, ‖f α‖ ≤ 1) :
    ‖∑ α ∈ ι, coeff α * f α‖ ≤ M := by
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum fun α hα => ?_) hmass)
  rw [norm_mul]
  calc ‖coeff α‖ * ‖f α‖ ≤ ‖coeff α‖ * 1 := mul_le_mul_of_nonneg_left (hf α hα) (norm_nonneg _)
    _ = ‖coeff α‖ := mul_one _

/-- The label decomposition in the hypotheses of `prop:sampler` already forces `‖E m‖ ≤ M` on
odd `m < 2^n`; the separate bound `M₀` is redundant (one may always take `M₀ = M`). -/
theorem norm_E_le_of_decomp {D S n l b : ℕ} {lo hi : Fin b → ℕ} {κ u M : ℝ} {E : ℕ → ℂ}
    (hE_decomp :
(∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m))) :
    ∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M := by
  intro m hm hodd
  obtain ⟨ι, coeff, distT, numOther, otherT, hmass, hα, hrep⟩ :=
    hE_decomp (label n l m) (Finset.mem_image_of_mem _ hm)
  rw [hrep m hm hodd rfl]
  have e : ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
      ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m =
      ∑ α ∈ ι, coeff α * (evalBlockTable (distT α) m *
        ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m) :=
    sum_congr rfl fun α _ => mul_assoc _ _ _
  rw [e]
  refine norm_sum_coeff_le hmass fun α hαι => ?_
  have hd : ‖evalBlockTable (distT α) m‖ ≤ 1 := (hα α hαι).2.1.2.2 _
  have ho : ‖∏ q : Fin (numOther α), evalBlockTable (otherT α q) m‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun q _ => ((hα α hαι).2.2.2.2.1 q).1.2.2 _)
  rw [norm_mul]
  calc _ ≤ 1 * 1 := mul_le_mul hd ho (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-! ## The nontrivial regime -/

/-- `samplerLambdaAt` restricted to the only regime where it has content:
`M_const · n^M_const · (√u + 2^{-n/M_const}) < n`.  Outside it the trivial bound
`‖·‖ ≤ n·M` (from `norm_E_le_of_decomp`) already gives the claim. -/
def samplerLambdaCoreAt (W K : ℕ → ℕ) : Prop :=
  ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
    let κ : ℝ := 1 / ((mκ : ℝ) + 5)
    let w : ℝ := 1 / ((W (Nat.pair D mκ) : ℝ) + 1)
    let M_const : ℝ := (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
      1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
      (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
      (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
      ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
        0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
        (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
        (∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
        M_const * (n : ℝ) ^ M_const * (Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / M_const)) < (n : ℝ) →
        ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
            M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const))

/-- Core (nontrivial-regime) form of `BilinearEquidist`. -/
def BilinearEquidistCore : Prop := samplerLambdaCoreAt samplerW samplerK

theorem samplerLambdaAt_of_core {W K : ℕ → ℕ} (h : samplerLambdaCoreAt W K) :
    samplerLambdaAt W K := by
  intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  by_cases hreg : (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) + 1 : ℝ) * (n : ℝ) ^
      ((K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1) *
      (Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / ((K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1)))
      < (n : ℝ)
  · exact h D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
      E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp hreg L U hL hLU hU
  · push Not at hreg
    have hEM := norm_E_le_of_decomp hE_decomp
    refine le_trans (sampler_trivial_bound hn E M hM hEM ArithmeticFunction.vonMangoldt
      (Or.inl rfl)) ?_
    set Mc : ℝ := (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    have hMc : 0 ≤ Mc := by positivity
    have h2 : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) / Mc) := by positivity
    have hP : 0 ≤ Mc * (n : ℝ) ^ Mc := by positivity
    have step1 : (n : ℝ) * M ≤ Mc * (n : ℝ) ^ Mc * (Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / Mc)) * M :=
      mul_le_mul_of_nonneg_right hreg hM
    have step2 : Mc * (n : ℝ) ^ Mc * (Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / Mc)) * M ≤
        Mc * (n : ℝ) ^ Mc * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / Mc)) := by
      have : (Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / Mc)) * M ≤
          M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / Mc) := by nlinarith
      calc Mc * (n : ℝ) ^ Mc * (Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / Mc)) * M
          = Mc * (n : ℝ) ^ Mc * ((Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / Mc)) * M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hP
    exact le_trans step1 step2

theorem core_of_samplerLambdaAt {W K : ℕ → ℕ} (h : samplerLambdaAt W K) :
    samplerLambdaCoreAt W K := by
  intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp _ L U hL hLU hU
  exact h D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU

/-- `BilinearEquidist` is equivalent to its restriction to the nontrivial regime. -/
theorem bilinearEquidist_iff_core : BilinearEquidist ↔ BilinearEquidistCore := by
  rw [bilinearEquidist_iff_lambdaAt]
  exact ⟨core_of_samplerLambdaAt, samplerLambdaAt_of_core⟩

/-- In the nontrivial regime `n > M_const²` (for `M_const ≥ 2`). -/
theorem core_regime_large {n : ℕ} {Mc u : ℝ} (hMc : 2 ≤ Mc)
    (hreg : Mc * (n : ℝ) ^ Mc * (Real.sqrt u + (2 : ℝ) ^ (-(n : ℝ) / Mc)) < (n : ℝ)) :
    Mc ^ 2 < (n : ℝ) := by
  by_contra hle
  push Not at hle
  have hMc0 : 0 < Mc := by linarith
  have hsq : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hreg' : Mc * (n : ℝ) ^ Mc * (2 : ℝ) ^ (-(n : ℝ) / Mc) < (n : ℝ) := by
    have h0 : 0 ≤ Mc * (n : ℝ) ^ Mc := by positivity
    nlinarith [mul_nonneg h0 hsq]
  -- 2^{-n/Mc} ≥ 2^{-Mc} since n ≤ Mc²
  have hexp : -Mc ≤ -(n : ℝ) / Mc := by
    rw [le_div_iff₀ hMc0]; nlinarith
  have h2 : (2 : ℝ) ^ (-Mc) ≤ (2 : ℝ) ^ (-(n : ℝ) / Mc) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp at hreg'
      have : (0 : ℝ) ^ Mc = 0 := Real.zero_rpow (by linarith)
      rw [this] at hreg'; simp at hreg'
    · simp only [Nat.cast_one, Real.one_rpow, mul_one] at hreg'
      have hh : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 : ℝ) / Mc) := by
        calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              rw [le_div_iff₀ hMc0]; linarith)
      nlinarith
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    -- n^Mc = n * n^(Mc-1) ≥ n * 2^(Mc-1)
    have hsplit : (n : ℝ) ^ Mc = (n : ℝ) * (n : ℝ) ^ (Mc - 1) := by
      rw [← Real.rpow_one_add' hnpos.le (by linarith)]; congr 1; ring
    have hge : (2 : ℝ) ^ (Mc - 1) ≤ (n : ℝ) ^ (Mc - 1) :=
      Real.rpow_le_rpow (by norm_num) hn2 (by linarith)
    have hprod : (2 : ℝ) ^ (Mc - 1) * (2 : ℝ) ^ (-Mc) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num), show Mc - 1 + -Mc = (-1 : ℝ) by ring]; norm_num
    have hA : (n : ℝ) * Mc / 2 ≤ Mc * (n : ℝ) ^ Mc * (2 : ℝ) ^ (-(n : ℝ) / Mc) := by
      rw [hsplit]
      have hp0 : 0 ≤ (2 : ℝ) ^ (-Mc) := by positivity
      calc (n : ℝ) * Mc / 2 = Mc * (n : ℝ) * ((2 : ℝ) ^ (Mc - 1) * (2 : ℝ) ^ (-Mc)) := by
            rw [hprod]; ring
        _ ≤ Mc * (n : ℝ) * ((n : ℝ) ^ (Mc - 1) * (2 : ℝ) ^ (-(n : ℝ) / Mc)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hge h2 hp0 (by positivity)
        _ = Mc * ((n : ℝ) * (n : ℝ) ^ (Mc - 1)) * (2 : ℝ) ^ (-(n : ℝ) / Mc) := by ring
    nlinarith

/-! ## Monotonicity in the constants -/

/-- The right-hand side of `prop:sampler` is monotone in `M_const` (for `n ≥ 1`). -/
lemma rhs_mono {n : ℕ} (hn : 1 ≤ n) {A B M M₀ u : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀) :
    A * (n : ℝ) ^ A * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / A)) ≤
      B * (n : ℝ) ^ B * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / B)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : -(n : ℝ) / A ≤ -(n : ℝ) / B := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hA hAB
  have h2 : (2 : ℝ) ^ (-(n : ℝ) / A) ≤ (2 : ℝ) ^ (-(n : ℝ) / B) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hpow : (n : ℝ) ^ A ≤ (n : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hn1 hAB
  have hin : M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / A) ≤
      M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / B) := by
    have := mul_le_mul_of_nonneg_left h2 (add_nonneg hM hM₀); linarith
  have hin0 : 0 ≤ M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / A) :=
    add_nonneg (mul_nonneg hM (Real.sqrt_nonneg u))
      (mul_nonneg (add_nonneg hM hM₀) (by positivity))
  refine mul_le_mul (mul_le_mul hAB hpow (by positivity) (by linarith)) hin hin0 ?_
  exact mul_nonneg (by linarith) (by positivity)

/-- The `Λ` branch is monotone: pointwise larger `W` (narrower blocks, stronger hypotheses)
and pointwise larger `K` (weaker bound). -/
theorem samplerLambdaAt_mono {W K W' K' : ℕ → ℕ} (hW : ∀ p, W p ≤ W' p) (hK : ∀ p, K p ≤ K' p)
    (h : samplerLambdaAt W K) : samplerLambdaAt W' K' := by
  intro D mκ b₀ S hD κ w' M' n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  have hww : (1 : ℝ) / ((W' (Nat.pair D mκ) : ℝ) + 1) ≤ 1 / ((W (Nat.pair D mκ) : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (W (Nat.pair D mκ) : ℝ) ≤ (W' (Nat.pair D mκ) : ℝ) := by exact_mod_cast hW _
    linarith
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hwn : (1 : ℝ) / ((W' (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) ≤
      1 / ((W (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) := mul_le_mul_of_nonneg_right hww hnR
  have hlw2 : (l : ℝ) ≤ 1 / ((W (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := by
    have : (l : ℝ) ≤ 1 / ((W' (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := hlw
    linarith
  have hpart2 : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧
      ((hi j - lo j : ℕ) : ℝ) ≤ 1 / ((W (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := by
    intro j
    obtain ⟨h1, h2, h3⟩ := hpart_bd j
    refine ⟨h1, h2, ?_⟩
    have : ((hi j - lo j : ℕ) : ℝ) ≤ 1 / ((W' (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := h3
    linarith
  have hbase := h D mκ b₀ S hD n b l lo hi hn hb hl hlw2 h2l hpart2 hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  refine le_trans hbase ?_
  have hKK : (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1 ≤
      (K' (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1 := by
    have : (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) ≤
        (K' (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by exact_mod_cast hK _
    linarith
  exact rhs_mono hn (by positivity) hKK hM hM₀

/-- The `W = 1` branch is monotone in the same way. -/
theorem samplerOneAt_mono {W K W' K' : ℕ → ℕ} (hW : ∀ p, W p ≤ W' p) (hK : ∀ p, K p ≤ K' p)
    (h : samplerOneAt W K) : samplerOneAt W' K' := by
  intro D mκ b₀ S hD κ w' M' n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  have hww : (1 : ℝ) / ((W' (Nat.pair D mκ) : ℝ) + 1) ≤ 1 / ((W (Nat.pair D mκ) : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (W (Nat.pair D mκ) : ℝ) ≤ (W' (Nat.pair D mκ) : ℝ) := by exact_mod_cast hW _
    linarith
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hwn : (1 : ℝ) / ((W' (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) ≤
      1 / ((W (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) := mul_le_mul_of_nonneg_right hww hnR
  have hlw2 : (l : ℝ) ≤ 1 / ((W (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := by
    have : (l : ℝ) ≤ 1 / ((W' (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := hlw
    linarith
  have hpart2 : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧
      ((hi j - lo j : ℕ) : ℝ) ≤ 1 / ((W (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := by
    intro j
    obtain ⟨h1, h2, h3⟩ := hpart_bd j
    refine ⟨h1, h2, ?_⟩
    have : ((hi j - lo j : ℕ) : ℝ) ≤ 1 / ((W' (Nat.pair D mκ) : ℝ) + 1) * (n : ℝ) + 1 := h3
    linarith
  have hbase := h D mκ b₀ S hD n b l lo hi hn hb hl hlw2 h2l hpart2 hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  refine le_trans hbase ?_
  have hKK : (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1 ≤
      (K' (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1 := by
    have : (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) ≤
        (K' (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by exact_mod_cast hK _
    linarith
  exact rhs_mono hn (by positivity) hKK hM hM₀

/-- `prop_sampler_at` is monotone in `(W, K)`. -/
theorem prop_sampler_at_mono {W K W' K' : ℕ → ℕ} (hW : ∀ p, W p ≤ W' p) (hK : ∀ p, K p ≤ K' p)
    (h : prop_sampler_at W K) : prop_sampler_at W' K' := by
  rw [prop_sampler_at_iff] at h ⊢
  exact ⟨samplerLambdaAt_mono hW hK h.1, samplerOneAt_mono hW hK h.2⟩

/-! ## Paper-faithful replacement: existential constants -/

/-- Paper-faithful form of the open `Λ` half of `prop:sampler`: **some** effective (computable)
width `W` and constant `K` work for `W_fn = Λ`. -/
def BilinearEquidistExists : Prop :=
  ∃ (W K : ℕ → ℕ), Computable W ∧ Computable K ∧ samplerLambdaAt W K

lemma computable_max {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable (fun p => max (f p) (g p)) :=
  (Primrec.nat_max.to_comp : Computable₂ (@max ℕ _)).comp hf hg

/-- The paper-faithful `Λ` statement suffices for `prop:sampler`: take pointwise maxima with
`samplerW`, `samplerK`, at which the `W = 1` branch is proved unconditionally. -/
theorem prop_sampler_of_exists (h : BilinearEquidistExists) : prop_sampler := by
  obtain ⟨W, K, hWc, hKc, hΛ⟩ := h
  refine ⟨fun p => max (samplerW p) (W p), fun p => max (samplerK p) (K p),
    computable_max computable_samplerW hWc, computable_max computable_samplerK hKc, ?_⟩
  rw [prop_sampler_at_iff]
  exact ⟨samplerLambdaAt_mono (fun p => le_max_right _ _) (fun p => le_max_right _ _) hΛ,
    samplerOneAt_mono (fun p => le_max_left _ _) (fun p => le_max_left _ _) samplerOneAt_sampler⟩

/-- Conversely `prop:sampler` gives the existential `Λ` statement, so the open content of
`prop:sampler` is exactly `BilinearEquidistExists`. -/
theorem exists_of_prop_sampler (h : prop_sampler) : BilinearEquidistExists := by
  obtain ⟨W, K, hWc, hKc, hat⟩ := h
  exact ⟨W, K, hWc, hKc, ((prop_sampler_at_iff W K).mp hat).1⟩

theorem prop_sampler_iff_exists : prop_sampler ↔ BilinearEquidistExists :=
  ⟨exists_of_prop_sampler, prop_sampler_of_exists⟩

/-- `BilinearEquidist` (explicit constants) implies the paper-faithful existential form. -/
theorem bilinearEquidist_imp_exists (h : BilinearEquidist) : BilinearEquidistExists :=
  ⟨samplerW, samplerK, computable_samplerW, computable_samplerK,
    bilinearEquidist_iff_lambdaAt.mp h⟩

end

end D40dSamplerCore

#print axioms D40dSamplerCore.bilinearEquidist_iff_lambdaAt
#print axioms D40dSamplerCore.bilinearEquidist_iff_prop_sampler_at
#print axioms D40dSamplerCore.prop_sampler_iff_exists
#print axioms D40dSamplerCore.bilinearEquidist_imp_exists
#print axioms D40dSamplerCore.bilinearEquidist_iff_core
#print axioms D40dSamplerCore.core_regime_large
#print axioms D40dSamplerCore.norm_E_le_of_decomp
