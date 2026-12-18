import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.Mass
import DigitSums.H1A.Restriction
/-!
# Unconditional Proofs of `DigitSums.H1A.InternalSpecs.lem_restriction` and `DigitSums.H1A.InternalSpecs.prop_box` (`D40dBox`)

Proves two frozen `Spec.D40d` specifications unconditionally with zero `sorry`,
zero `admit`, and zero `axiom`:
1. `lem_restriction_proved : DigitSums.H1A.InternalSpecs.lem_restriction`
   (immediate from `D40dRestriction.lem_restriction_of_lem_mass D40cMass.lem_mass_proved`).
2. `prop_box_proved : DigitSums.H1A.InternalSpecs.prop_box`
   (H1 Appendix A, Proposition `prop:box`, lines 954–1019), with an explicit
   primitive-recursive (hence `Computable`) scale function `boxK`.

## Proof architecture for `prop_box`
1. **Effective random restriction (`lem_restriction_effective`)**:
   Specializes `D40dRestriction`'s thinning + tensorized exponential moment + coloring/Möbius
   lemmas to `p = 2^{-E}`, `k = 2 * j * 2^E`, `α = 1 / (2 * b)` (`log 2 ≤ 1`), yielding
   an explicit primitive-recursive denominator `restrDenom j b E`.
2. **Anchoring invariance & `s`-monotonicity of `cartesianBoxNorm`**:
   - Terms missing a block `b₀` cancel pointwise in the alternating cube product since `s b₀ ≥ 1`,
     so `cartesianBoxNorm m s (e(P)) = cartesianBoxNorm m s (e(anchoredPhase m P))`.
   - Incrementing `s b₀` by 1 rewrites `cartesianBoxAvg` as an average of squared norms,
     proving both non-negativity of `cartesianBoxAvg` (when `∃ b, 1 ≤ s b`) and
     `cartesianBoxNorm m s F ≤ cartesianBoxNorm m s' F` for `s ≤ s'`.
3. **Degree lowering of `2 • P` and parity of `Nat.choose (2 ^ g) k`**:
   - `degreeLE j P → degreeLE (j - 1) (fun x => 2 • P x)` for `1 ≤ j`.
   - `0 < k → k < 2 ^ g → 2 ∣ Nat.choose (2 ^ g) k`.
4. **Periodic coloring, cyclic gap, and disjoint packet carry isolation**:
   - With `g = smax`, `H = 2^g`, `h = H + j + 2`, `D = g + h + 2`, `L = 10 * (j + 1) * D`:
     zero the first `2 * L` bits per block, color remaining bits by `(block, pos % L)`,
     pick a maximizing Möbius interaction `Q = P₁[T]` (`|T| ≤ j`), find a cyclic gap `≥ 10 * D`
     in each block `b`, zero `[2L, start_b) ∩ T_b`, and partition `[start_b - D, m_b)` into
     disjoint packets of length `≤ L` with `D`-bit carry guards.
   - Raise box orders to `s' b = H + v_b - 1`. On successful packets, incoming carries
     `≤ H + j - 1 < 2^h` die strictly below bit `spec - g`, no carry leaves any packet,
     and every cube vertex is an affine map `A_ω u + c_ω` of the independent uniform switches `u`.
   - Grouping special steps by `k_b`, intermediate terms have even multiplicity `choose H k_b`
     and vanish modulo `degreeLE (j - 1)`; the surviving alternating sum equals `Q'_R` modulo
     `degreeLE (j - 1)`, so the conditional mean over switches has modulus `≤ exp(-Lcost j Q'_R)`.
   - Applying `lem_restriction_effective` and taking the `2^{-∑ s'}`-th root gives the bound
     with explicit `Computable boxK`.
-/

namespace D40dBox

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cMass D40dRestriction
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Unconditional `lem_restriction` and effective dyadic version -/

theorem lem_restriction_proved : DigitSums.H1A.InternalSpecs.lem_restriction :=
  D40dRestriction.lem_restriction_of_lem_mass D40cMass.lem_mass_proved

/-- Explicit primitive-recursive reciprocal exponent for effective random restriction
at retention probability `p = 2^{-E}`. -/
def restrDenom (j b E : ℕ) : ℕ :=
  2 * b * (2 ^ (2 * j * 2 ^ E) * 2 ^ j)

lemma restrDenom_pos {j b E : ℕ} (hb : 1 ≤ b) : 0 < restrDenom j b E := by
  unfold restrDenom
  have h1 : 0 < 2 * b := by omega
  have h2 : 0 < 2 ^ (2 * j * 2 ^ E) * 2 ^ j := by positivity
  exact Nat.mul_pos h1 h2

/-- Effective random restriction bound with explicit computable constant
`1 / (restrDenom j b E : ℝ)` when all retention probabilities are at least `2^{-E}`. -/
lemma lem_restriction_effective {j b E n r : ℕ} (hj : 2 ≤ j) (hb : 1 ≤ b)
    (unitOf : Fin n → Fin r) (q : Fin r → ℝ)
    (hunit : ∀ u : Fin r, (Finset.univ.filter (fun i : Fin n => unitOf i = u)).card ≤ b)
    (hq : ∀ u : Fin r, (1 : ℝ) / (2 : ℝ) ^ E ≤ q u ∧ q u ≤ 1)
    (P : Phase n) (hP : degreeLE j P) :
    ∑ R : Finset (Fin r),
        prodProb r q R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
      Real.exp (-(Lcost j P / (restrDenom j b E : ℝ))) := by
  set p : ℝ := (1 : ℝ) / (2 : ℝ) ^ E
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  set α : ℝ := 1 / (2 * (b : ℝ))
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one (by positivity)]
    have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hαB : α * ((b : ℝ) * Real.log 2) ≤ 1 / 2 := by
    dsimp only [α]
    have heq : 1 / (2 * (b : ℝ)) * ((b : ℝ) * Real.log 2) = Real.log 2 / 2 := by
      field_simp [ne_of_gt hb_pos]
    rw [heq]; linarith
  let k : ℕ := 2 * j * 2 ^ E
  have hk_ge1 : 1 ≤ k := by
    have h2E : 1 ≤ 2 ^ E := Nat.one_le_pow E 2 (by norm_num)
    have : 1 ≤ 2 * j := by omega
    exact Nat.mul_pos (by omega) h2E
  have hjk_le : (j : ℝ) / (k : ℝ) ≤ p / 2 := by
    dsimp only [k, p]
    have h2E : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hEq : (j : ℝ) * 2 = 1 / (2 : ℝ) ^ E * (2 * (j : ℝ) * (2 : ℝ) ^ E) := by
      field_simp [ne_of_gt h2E]
    linarith
  let K : ℕ := ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j), 2 ^ V.card
  have hK_pos : 1 ≤ K := by
    have h0_mem : (∅ : Finset (Fin k)) ∈
        (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j) := by simp
    calc 1 = 2 ^ (∅ : Finset (Fin k)).card := by simp
      _ ≤ K := Finset.single_le_sum (f := fun V : Finset (Fin k) => 2 ^ V.card)
          (fun _ _ => Nat.zero_le _) h0_mem
  have hK_le : K ≤ 2 ^ k * 2 ^ j := by
    calc K
        ≤ ∑ _V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j), 2 ^ j := by
          apply Finset.sum_le_sum
          intro V hV
          exact Nat.pow_le_pow_right (by norm_num) (Finset.mem_filter.mp hV).2
      _ = ((Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j)).card * 2 ^ j := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Finset.univ : Finset (Finset (Fin k))).card * 2 ^ j := by
          apply Nat.mul_le_mul_right
          exact Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ k * 2 ^ j := by
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hthin :
      ∑ R : Finset (Fin r), prodProb r q R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
      ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) := by
    have hneg := D40dRestriction.prodProb_mono (fun _ => p) q
      (fun _ => le_of_lt hp0) (fun u => (hq u).1) (fun u => (hq u).2)
      (fun R => -Real.exp (-Lcost j (restrictUnits unitOf R P)))
      (fun R u => by
        rw [neg_le_neg_iff]
        apply Real.exp_le_exp.mpr
        rw [neg_le_neg_iff]
        exact D40dRestriction.Lcost_restrictUnits_mono hj D40cMass.lem_mass_proved unitOf
          (Finset.subset_insert u R) hP)
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
    exact hneg
  have halpha :
      ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
      ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-α * Lcost j (restrictUnits unitOf R P)) := by
    refine Finset.sum_le_sum fun R _ => ?_
    have hprod_nn : 0 ≤ prodProb r (fun _ => p) R :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt hp0)
        (Finset.prod_nonneg fun _ _ => by linarith)
    apply mul_le_mul_of_nonneg_left _ hprod_nn
    apply Real.exp_le_exp.mpr
    have hnn := D40dRestriction.Lcost_nonneg hj D40cMass.lem_mass_proved
      (D40dRestriction.degreeLE_restrictUnits unitOf R hP)
    nlinarith
  have htens := D40dRestriction.tensorized_exp_bound (le_of_lt hp0) hp1 (le_of_lt hα_pos) hαB
    (fun R => Lcost j (restrictUnits unitOf R P))
    (fun R u => D40dRestriction.Lcost_restrictUnits_mono hj D40cMass.lem_mass_proved unitOf
      (Finset.subset_insert u R) hP)
    (fun R u => D40dRestriction.Lcost_restrictUnits_insert_le hj D40cMass.lem_mass_proved unitOf
      hunit R u hP)
  have hcol := D40dRestriction.Lcost_le_coloring_expectation hj hk_ge1 D40cMass.lem_mass_proved
    unitOf hjk_le (by linarith) hP
  have hLnn : 0 ≤ Lcost j P := D40dRestriction.Lcost_nonneg hj D40cMass.lem_mass_proved hP
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hden_ge : (2 * (b : ℝ)) * (K : ℝ) ≤ (restrDenom j b E : ℝ) := by
    unfold restrDenom
    push_cast
    have hK_leR : (K : ℝ) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ j := by exact_mod_cast hK_le
    dsimp only [k] at hK_leR
    push_cast at hK_leR
    exact mul_le_mul_of_nonneg_left hK_leR (by positivity)
  have hexp_final :
      Real.exp (-α * ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R *
        Lcost j (restrictUnits unitOf R P)) ≤
      Real.exp (-(Lcost j P / (restrDenom j b E : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hdiv1 : Lcost j P / (K : ℝ) ≤
        ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R * Lcost j (restrictUnits unitOf R P) :=
      (div_le_iff₀ hK_posR).mpr (by linarith)
    have hmul1 : α * (Lcost j P / (K : ℝ)) ≤
        α * ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R *
          Lcost j (restrictUnits unitOf R P) :=
      mul_le_mul_of_nonneg_left hdiv1 (le_of_lt hα_pos)
    have hmul2 : Lcost j P / (restrDenom j b E : ℝ) ≤ α * (Lcost j P / (K : ℝ)) := by
      have heq : α * (Lcost j P / (K : ℝ)) = Lcost j P / ((2 * (b : ℝ)) * (K : ℝ)) := by
        dsimp only [α]; field_simp [ne_of_gt hb_pos, ne_of_gt hK_posR]
      rw [heq]
      exact div_le_div_of_nonneg_left hLnn (by positivity) hden_ge
    linarith
  exact le_trans hthin (le_trans halpha (le_trans htens hexp_final))

/-! ## Section 2: `cartesianBoxAvg`, anchoring invariance, and `s`-monotonicity -/

def cartesianBoxAvg {t : ℕ} (m s : Fin t → ℕ)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) : ℂ :=
  (∑ x : (∀ b : Fin t, ZMod (2 ^ m b)),
    ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)),
      ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
        conjBy
          (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
          (F (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0))) /
  ((2 : ℂ) ^ (∑ b : Fin t, m b * (s b + 1)))

lemma cartesianBoxNorm_eq_avg {t : ℕ} (m s : Fin t → ℕ)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) :
    cartesianBoxNorm m s F =
      (‖cartesianBoxAvg m s F‖) ^ ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s b)) := rfl

lemma conjBy_mul (k : ℕ) (z w : ℂ) :
    conjBy k (z * w) = conjBy k z * conjBy k w := by
  unfold conjBy
  split_ifs <;> simp [map_mul]

lemma conjBy_succ (k : ℕ) (z : ℂ) :
    conjBy (k + 1) z = starRingEnd ℂ (conjBy k z) := by
  unfold conjBy
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

lemma conjBy_norm (k : ℕ) (z : ℂ) : ‖conjBy k z‖ = ‖z‖ := by
  unfold conjBy
  split_ifs <;> simp

lemma conjBy_mul_succ_eq_one (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    conjBy k z * conjBy (k + 1) z = 1 := by
  rw [conjBy_succ, Complex.mul_conj, Complex.normSq_eq_norm_sq, conjBy_norm, hz]
  norm_num

lemma card_cyclic_tuple {t : ℕ} (m : Fin t → ℕ) :
    Fintype.card (∀ b : Fin t, ZMod (2 ^ m b)) = 2 ^ (∑ b : Fin t, m b) := by
  have hpos : ∀ b : Fin t, NeZero (2 ^ m b) := fun b => ⟨by positivity⟩
  simp [Fintype.card_pi, ZMod.card, Finset.prod_pow_eq_pow_sum]

lemma card_cyclic_shifts {t : ℕ} (m s : Fin t → ℕ) :
    Fintype.card (∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)) =
      2 ^ (∑ b : Fin t, m b * s b) := by
  have hpos : ∀ b : Fin t, NeZero (2 ^ m b) := fun b => ⟨by positivity⟩
  simp [Fintype.card_pi, ZMod.card, ← pow_mul, Finset.prod_pow_eq_pow_sum]

lemma cartesianBoxAvg_norm_le_one {t : ℕ} (m s : Fin t → ℕ)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖cartesianBoxAvg m s F‖ ≤ 1 := by
  unfold cartesianBoxAvg
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  have hsum : ‖∑ x : (∀ b : Fin t, ZMod (2 ^ m b)),
      ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)),
        ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
          conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
            (F (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0))‖ ≤
      (2 : ℝ) ^ (∑ b : Fin t, m b * (s b + 1)) := by
    calc _ ≤ ∑ x : (∀ b : Fin t, ZMod (2 ^ m b)),
              ∑ h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)),
                ‖∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
                  conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
                    (F (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0))‖ := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => norm_sum_le _ _)
      _ ≤ ∑ _x : (∀ b : Fin t, ZMod (2 ^ m b)),
            ∑ _h : (∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)), (1 : ℝ) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => ?_
              rw [norm_prod]
              exact Finset.prod_le_one₀ (fun ω _ => norm_nonneg _) (fun ω _ => by rw [conjBy_norm]; exact hF _)
      _ = (Fintype.card (∀ b : Fin t, ZMod (2 ^ m b)) : ℝ) *
            (Fintype.card (∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)) : ℝ) := by
              simp [Finset.sum_const]
      _ = (2 : ℝ) ^ (∑ b : Fin t, m b * (s b + 1)) := by
              rw [card_cyclic_tuple, card_cyclic_shifts]
              push_cast
              rw [← pow_add]
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => by ring
  exact (div_le_one (by positivity)).mpr hsum

lemma cartesianBoxNorm_le_one {t : ℕ} (m s : Fin t → ℕ)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) :
    cartesianBoxNorm m s F ≤ 1 := by
  rw [cartesianBoxNorm_eq_avg]
  exact Real.rpow_le_one (norm_nonneg _) (cartesianBoxAvg_norm_le_one m s F hF) (by positivity)

/-- Any unit-modulus function `G` that does not depend on coordinate `b₀` (with `s b₀ ≥ 1`)
has trivial alternating cube product `1` at every `(x, h)`. -/
lemma cubeProd_indep_coord_eq_one {t : ℕ} (m s : Fin t → ℕ) (b₀ : Fin t) (hs : 1 ≤ s b₀)
    (G : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ)
    (hG_norm : ∀ x, ‖G x‖ = 1)
    (hG_indep : ∀ x x', (∀ b, b ≠ b₀ → x b = x' b) → G x = G x')
    (x : ∀ b : Fin t, ZMod (2 ^ m b))
    (h : ∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)) :
    (∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
      conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
        (G (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0))) = 1 := by
  let l₀ : Fin (s b₀) := ⟨0, hs⟩
  let Ω := ∀ b : Fin t, Fin (s b) → Bool
  let pop : Ω → ℕ := fun ω =>
    ∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card
  let eval : Ω → ℂ := fun ω =>
    G (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0)
  let flip : Ω → Ω := fun ω b l =>
    if hb : b = b₀ then
      if l = hb ▸ l₀ then !(ω b l) else ω b l
    else ω b l
  let Ω₀ : Finset Ω := Finset.univ.filter (fun ω => ω b₀ l₀ = false)
  let Ω₁ : Finset Ω := Finset.univ.filter (fun ω => ω b₀ l₀ = true)
  have hdisj : Disjoint Ω₀ Ω₁ := by
    rw [Finset.disjoint_left]; intro ω h0 h1
    have := (Finset.mem_filter.mp h0).2
    have := (Finset.mem_filter.mp h1).2
    simp_all
  have hunion : (Finset.univ : Finset Ω) = Ω₀ ∪ Ω₁ := by
    ext ω; simp [Ω₀, Ω₁]
  have hflip_invol : ∀ ω : Ω, flip (flip ω) = ω := by
    intro ω; funext b l
    by_cases hb : b = b₀
    · subst hb
      by_cases hl : l = l₀
      · subst hl; simp [flip]
      · simp [flip, hl]
    · simp [flip, hb]
  have hflip_eval : ∀ ω : Ω, eval (flip ω) = eval ω := by
    intro ω; apply hG_indep; intro b hb
    congr 1; apply Finset.sum_congr rfl; intro l _
    simp [flip, hb]
  have hflip_pop : ∀ ω ∈ Ω₀, pop (flip ω) = pop ω + 1 := by
    intro ω hω
    have hfalse : ω b₀ l₀ = false := (Finset.mem_filter.mp hω).2
    unfold pop
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
    have hrest :
        ∑ b ∈ Finset.univ.erase b₀, (Finset.univ.filter (fun l : Fin (s b) => flip ω b l = true)).card =
        ∑ b ∈ Finset.univ.erase b₀, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card := by
      apply Finset.sum_congr rfl; intro b hb
      have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      congr 1; ext l; simp [flip, hne]
    rw [hrest]
    have hset : Finset.univ.filter (fun l : Fin (s b₀) => flip ω b₀ l = true) =
        insert l₀ (Finset.univ.filter (fun l : Fin (s b₀) => ω b₀ l = true)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hl : l = l₀
      · subst hl; simp [flip, hfalse]
      · simp [flip, hl]
    have hnot : l₀ ∉ Finset.univ.filter (fun l : Fin (s b₀) => ω b₀ l = true) := by
      simp [hfalse]
    rw [hset, Finset.card_insert_eq_ite, if_neg hnot]
    omega
  change ∏ ω : Ω, conjBy (pop ω) (eval ω) = 1
  rw [hunion, Finset.prod_union hdisj]
  have hprod1 : ∏ ω ∈ Ω₁, conjBy (pop ω) (eval ω) =
      ∏ ω ∈ Ω₀, conjBy (pop (flip ω)) (eval (flip ω)) := by
    symm
    refine Finset.prod_bij (fun ω _ => flip ω) ?_ ?_ ?_ ?_
    · intro ω hω
      have hfalse : ω b₀ l₀ = false := (Finset.mem_filter.mp hω).2
      simp [Ω₁, flip, hfalse]
    · intro ω₁ _ ω₂ _ heq
      have := congrArg flip heq; simpa [hflip_invol] using this
    · intro ω hω
      have htrue : ω b₀ l₀ = true := (Finset.mem_filter.mp hω).2
      exact ⟨flip ω, by simp [Ω₀, flip, htrue], hflip_invol ω⟩
    · intro _ _; rfl
  rw [hprod1, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun ω hω => ?_
  rw [hflip_pop ω hω, hflip_eval ω]
  exact conjBy_mul_succ_eq_one (pop ω) (eval ω) (hG_norm _)

/-- Helper: every bit index `i : Fin (totalLen m)` lies in a unique block `b : Fin t`. -/
lemma blockOffset_add_le_of_lt {t : ℕ} (m : Fin t → ℕ) {b₁ b₂ : Fin t} (h : b₁.val < b₂.val) :
    blockOffset m b₁ + m b₁ ≤ blockOffset m b₂ := by
  unfold blockOffset
  have hsub : insert b₁ (Finset.univ.filter (fun c : Fin t => c.val < b₁.val)) ⊆
      Finset.univ.filter (fun c : Fin t => c.val < b₂.val) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with rfl | hc'
    · exact h
    · omega
  have hnot : b₁ ∉ Finset.univ.filter (fun c : Fin t => c.val < b₁.val) := by simp
  calc ∑ c ∈ Finset.univ.filter (fun c : Fin t => c.val < b₁.val), m c + m b₁
      = ∑ c ∈ insert b₁ (Finset.univ.filter (fun c : Fin t => c.val < b₁.val)), m c := by
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin t => c.val < b₂.val), m c :=
        Finset.sum_le_sum_of_subset hsub

lemma block_interval_disjoint {t : ℕ} (m : Fin t → ℕ) {b₁ b₂ : Fin t} (hne : b₁ ≠ b₂)
    {k : ℕ} (h1 : blockOffset m b₁ ≤ k ∧ k < blockOffset m b₁ + m b₁)
    (h2 : blockOffset m b₂ ≤ k ∧ k < blockOffset m b₂ + m b₂) : False := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := blockOffset_add_le_of_lt m hlt; omega
  · have := blockOffset_add_le_of_lt m hgt; omega

lemma exists_unique_block {t : ℕ} (m : Fin t → ℕ) (i : Fin (totalLen m)) :
    ∃! b : Fin t, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b := by
  have hex : ∃ b : Fin t, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b := by
    -- Induction on `k` showing `[0, ∑_{c < k} m c)` is covered by blocks `< k`
    have hcov : ∀ k : ℕ, k ≤ t → ∀ x : ℕ,
        x < ∑ c ∈ Finset.univ.filter (fun c : Fin t => c.val < k), m c →
        ∃ b : Fin t, b.val < k ∧ blockOffset m b ≤ x ∧ x < blockOffset m b + m b := by
      intro k
      induction k with
      | zero => intro _ x hx; simp at hx
      | succ k ih =>
        intro hk x hx
        let bk : Fin t := ⟨k, hk⟩
        have hsplit : Finset.univ.filter (fun c : Fin t => c.val < k + 1) =
            insert bk (Finset.univ.filter (fun c : Fin t => c.val < k)) := by
          ext c; simp [bk, Fin.ext_iff]; omega
        have hnot : bk ∉ Finset.univ.filter (fun c : Fin t => c.val < k) := by simp [bk]
        rw [hsplit, Finset.sum_insert hnot] at hx
        by_cases hlt : x < ∑ c ∈ Finset.univ.filter (fun c : Fin t => c.val < k), m c
        · obtain ⟨b, hb1, hb2, hb3⟩ := ih (by omega) x hlt
          exact ⟨b, by omega, hb2, hb3⟩
        · push_neg at hlt
          exact ⟨bk, by simp [bk], by simpa [blockOffset, bk] using hlt,
            by simpa [blockOffset, bk, add_comm] using hx⟩
    have htot : totalLen m = ∑ c ∈ Finset.univ.filter (fun c : Fin t => c.val < t), m c := by
      unfold totalLen; congr 1; ext c; simp [c.isLt]
    obtain ⟨b, _, hb1, hb2⟩ := hcov t le_rfl i.val (htot ▸ i.isLt)
    exact ⟨b, hb1, hb2⟩
  obtain ⟨b, hb⟩ := hex
  exact ⟨b, hb, fun b' hb' => by
    by_contra hne
    exact block_interval_disjoint m hne hb' hb⟩

lemma keepBlocks_univ {t : ℕ} (m : Fin t → ℕ) (w : Word (totalLen m)) :
    keepBlocks m Finset.univ w = w := by
  funext i
  unfold keepBlocks
  obtain ⟨b, hb, _⟩ := exists_unique_block m i
  rw [if_pos ⟨b, Finset.mem_univ b, hb⟩]

lemma keepBlocks_concatCyclic_indep {t : ℕ} (m : Fin t → ℕ) (V : Finset (Fin t))
    (b₀ : Fin t) (hb₀ : b₀ ∉ V)
    (x x' : ∀ b : Fin t, ZMod (2 ^ m b)) (hEq : ∀ b, b ≠ b₀ → x b = x' b) :
    keepBlocks m V (concatCyclic m x) = keepBlocks m V (concatCyclic m x') := by
  funext i
  unfold keepBlocks
  by_cases h : ∃ b ∈ V, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b
  · rw [if_pos h, if_pos h]
    obtain ⟨b, hbV, hb_int⟩ := h
    have hbne : b ≠ b₀ := fun heq => hb₀ (heq ▸ hbV)
    unfold concatCyclic
    apply Finset.sum_congr rfl
    intro c _
    by_cases hcb : c = b
    · subst hcb; rw [hEq c hbne]
    · have hnot : ¬ (blockOffset m c ≤ i.val ∧ i.val < blockOffset m c + m c) := fun hc =>
        block_interval_disjoint m hcb hc hb_int
      simp [hnot]
  · rw [if_neg h, if_neg h]

def keepBlocksLin {t : ℕ} (m : Fin t → ℕ) (V : Finset (Fin t)) :
    Word (totalLen m) →ₗ[ZMod 2] Word (totalLen m) where
  toFun := keepBlocks m V
  map_add' x y := by
    funext i; unfold keepBlocks
    by_cases hc : ∃ b ∈ V, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b <;> simp [hc]
  map_smul' a x := by
    funext i; unfold keepBlocks
    by_cases hc : ∃ b ∈ V, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b <;> simp [hc]

lemma degreeLE_anchoredPhase {t j : ℕ} (m : Fin t → ℕ) {P : Phase (totalLen m)}
    (hP : degreeLE j P) :
    degreeLE j (anchoredPhase m P) := by
  unfold anchoredPhase
  apply D40dRestriction.degreeLE_sum
  intro V _
  apply D40dRestriction.degreeLE_zsmul
  have hrew : (fun w => P (keepBlocks m V w)) = (fun w => P (keepBlocksLin m V w + 0)) := by
    funext w; simp [keepBlocksLin]
  rw [hrew]
  exact D40dRestriction.degreeLE_affine (keepBlocksLin m V) 0 hP

lemma anchoredPhase_eq_zero_of_block_zero {t : ℕ} (m : Fin t → ℕ) (P : Phase (totalLen m))
    (b₀ : Fin t) (w : Word (totalLen m))
    (hw : ∀ i : Fin (totalLen m), blockOffset m b₀ ≤ i.val → i.val < blockOffset m b₀ + m b₀ → w i = 0) :
    anchoredPhase m P w = 0 := by
  unfold anchoredPhase
  apply Finset.sum_involution (fun V _ => if b₀ ∈ V then V.erase b₀ else insert b₀ V)
  · intro V _
    have hkeep : keepBlocks m (if b₀ ∈ V then V.erase b₀ else insert b₀ V) w = keepBlocks m V w := by
      funext i; unfold keepBlocks
      by_cases hi : blockOffset m b₀ ≤ i.val ∧ i.val < blockOffset m b₀ + m b₀
      · have hw0 : w i = 0 := hw i hi.1 hi.2
        split_ifs <;> simp [hw0]
      · have hiff : (∃ b ∈ (if b₀ ∈ V then V.erase b₀ else insert b₀ V),
              blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b) ↔
            (∃ b ∈ V, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b) := by
          split_ifs with hmem
          · constructor
            · rintro ⟨b, hb, hbi⟩; exact ⟨b, Finset.erase_subset _ _ hb, hbi⟩
            · rintro ⟨b, hb, hbi⟩
              have hne : b ≠ b₀ := fun heq => hi (heq ▸ hbi)
              exact ⟨b, Finset.mem_erase.mpr ⟨hne, hb⟩, hbi⟩
          · constructor
            · rintro ⟨b, hb, hbi⟩
              rcases Finset.mem_insert.mp hb with rfl | hbV
              · exact absurd hbi hi
              · exact ⟨b, hbV, hbi⟩
            · rintro ⟨b, hb, hbi⟩; exact ⟨b, Finset.mem_insert_of_mem hb, hbi⟩
        by_cases hcond : ∃ b ∈ V, blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b
        · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
    rw [hkeep]
    have hle : V.card ≤ t := by simpa using Finset.card_le_univ V
    split_ifs with hmem
    · have h1 : 1 ≤ V.card := Finset.one_le_card.mpr ⟨b₀, hmem⟩
      rw [Finset.card_erase_of_mem hmem]
      rw [show t - (V.card - 1) = (t - V.card) + 1 by omega, pow_succ, mul_neg_one, neg_zsmul]
      abel
    · rw [Finset.card_insert_eq_ite, if_neg hmem]
      have hlt : V.card < t := by
        have hss : V ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun heq => hmem (heq ▸ Finset.mem_univ b₀))
        simpa using Finset.card_lt_card hss
      rw [show t - V.card = (t - (V.card + 1)) + 1 by omega, pow_succ, mul_neg_one, neg_zsmul]
      abel
  · intro V _ _ heq
    by_cases hmem : b₀ ∈ V
    · simp only [if_pos hmem] at heq
      have h := Finset.notMem_erase b₀ V
      rw [heq] at h
      exact h hmem
    · simp only [if_neg hmem] at heq
      have h := Finset.mem_insert_self b₀ V
      rw [heq] at h
      exact hmem h
  · intro V _
    by_cases hmem : b₀ ∈ V
    · rw [if_pos hmem]; split_ifs with h1
      · exact absurd h1 (Finset.notMem_erase b₀ V)
      · exact Finset.insert_erase hmem
    · rw [if_neg hmem]; split_ifs with h1
      · exact Finset.erase_insert hmem
      · exact absurd (Finset.mem_insert_self b₀ V) h1
  · intro _ _; exact Finset.mem_univ _

/-- Anchoring invariance: `cartesianBoxNorm m s (e(P)) = cartesianBoxNorm m s (e(anchoredPhase m P))`
whenever `∀ b, 1 ≤ s b`. -/
lemma cartesianBoxNorm_anchoredPhase {t : ℕ} (m s : Fin t → ℕ) (hs : ∀ b, 1 ≤ s b)
    (P : Phase (totalLen m)) :
    cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) =
      cartesianBoxNorm m s (fun x => phaseVal (anchoredPhase m P) (concatCyclic m x)) := by
  rw [cartesianBoxNorm_eq_avg, cartesianBoxNorm_eq_avg]
  suffices havg : cartesianBoxAvg m s (fun x => phaseVal P (concatCyclic m x)) =
      cartesianBoxAvg m s (fun x => phaseVal (anchoredPhase m P) (concatCyclic m x)) by
    rw [havg]
  unfold cartesianBoxAvg
  congr 1
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro h _
  -- Decompose `anchoredPhase m P w = P w + ∑_{V ≠ univ} (-1)^{t - |V|} P(keepBlocks m V w)`
  have hdecomp : ∀ y : (∀ b : Fin t, ZMod (2 ^ m b)),
      phaseVal (anchoredPhase m P) (concatCyclic m y) =
        phaseVal P (concatCyclic m y) *
          ∏ V ∈ (Finset.univ : Finset (Finset (Fin t))).erase Finset.univ,
            phaseVal (fun w => ((-1 : ℤ) ^ (t - V.card) : ℤ) • P (keepBlocks m V w)) (concatCyclic m y) := by
    intro y
    have hsum : anchoredPhase m P (concatCyclic m y) =
        P (concatCyclic m y) +
          ∑ V ∈ (Finset.univ : Finset (Finset (Fin t))).erase Finset.univ,
            (((-1 : ℤ) ^ (t - V.card) : ℤ) • P (keepBlocks m V (concatCyclic m y))) := by
      unfold anchoredPhase
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)]
      have hcard : (Finset.univ : Finset (Fin t)).card = t := by simp
      rw [hcard, Nat.sub_self, pow_zero, one_zsmul, keepBlocks_univ]
    unfold phaseVal
    rw [hsum, AddCircle.toCircle_add, Circle.coe_mul]
    congr 1
    have hprod_toCircle : ∀ (S : Finset (Finset (Fin t))) (f : Finset (Fin t) → AddCircle (1 : ℝ)),
        (AddCircle.toCircle (∑ V ∈ S, f V) : ℂ) = ∏ V ∈ S, (AddCircle.toCircle (f V) : ℂ) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.toCircle_add, Circle.coe_mul, ih]
    exact hprod_toCircle _ _
  have hprod_split :
      (∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
        conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
          (phaseVal (anchoredPhase m P) (concatCyclic m (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0)))) =
      (∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
        conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
          (phaseVal P (concatCyclic m (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0)))) *
      (∏ V ∈ (Finset.univ : Finset (Finset (Fin t))).erase Finset.univ,
        ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
          conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
            (phaseVal (fun w => ((-1 : ℤ) ^ (t - V.card) : ℤ) • P (keepBlocks m V w))
              (concatCyclic m (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0)))) := by
    simp_rw [hdecomp, conjBy_mul, Finset.prod_mul_distrib]
    congr 1
    have hconj_prod : ∀ (k : ℕ) (S : Finset (Finset (Fin t))) (f : Finset (Fin t) → ℂ),
        conjBy k (∏ V ∈ S, f V) = ∏ V ∈ S, conjBy k (f V) := by
      intro k S f
      induction S using Finset.induction_on with
      | empty => unfold conjBy; split_ifs <;> simp
      | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, conjBy_mul, ih]
    simp_rw [hconj_prod]
    exact Finset.prod_comm
  rw [hprod_split]
  have hfactor1 :
      (∏ V ∈ (Finset.univ : Finset (Finset (Fin t))).erase Finset.univ,
        ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
          conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
            (phaseVal (fun w => ((-1 : ℤ) ^ (t - V.card) : ℤ) • P (keepBlocks m V w))
              (concatCyclic m (fun b => x b + ∑ l : Fin (s b), if ω b l then h b l else 0)))) = 1 := by
    refine Finset.prod_eq_one fun V hV => ?_
    have hne : V ≠ Finset.univ := (Finset.mem_erase.mp hV).1
    have hex : ∃ b₀ : Fin t, b₀ ∉ V := by
      by_contra hall; push_neg at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨b₀, hb₀⟩ := hex
    exact cubeProd_indep_coord_eq_one m s b₀ (hs b₀) _
      (fun y => phaseVal_norm _ _)
      (fun y y' hEq => by
        unfold phaseVal
        dsimp only
        rw [keepBlocks_concatCyclic_indep m V b₀ hb₀ y y' hEq])
      x h
  rw [hfactor1, mul_one]

/-- Single-coordinate Cauchy-Schwarz identity: incrementing `s b₀` by 1 expresses
`cartesianBoxAvg` as an average of squared norms, yielding both non-negativity
and `s`-monotonicity. -/
lemma cartesianBoxAvg_update_succ_real {t : ℕ} (m s : Fin t → ℕ) (b₀ : Fin t)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) :
    let s' := Function.update s b₀ (s b₀ + 1)
    let Xrest := ∀ b : {b : Fin t // b ≠ b₀}, ZMod (2 ^ m b.1)
    let Htype := ∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)
    let Φ : Xrest → Htype → ZMod (2 ^ m b₀) → ℂ := fun xr h u =>
      ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
        conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
          (F (fun b =>
            (if hb : b = b₀ then hb ▸ u else xr ⟨b, hb⟩) +
              ∑ l : Fin (s b), if ω b l then h b l else 0))
    cartesianBoxAvg m s F =
      (∑ xr : Xrest, ∑ h : Htype, (∑ u : ZMod (2 ^ m b₀), Φ xr h u) / (2 : ℂ) ^ m b₀) /
        ((2 : ℂ) ^ (∑ b ∈ Finset.univ.erase b₀, m b + ∑ b : Fin t, m b * s b)) ∧
    cartesianBoxAvg m s' F =
      ((∑ xr : Xrest, ∑ h : Htype,
          ‖(∑ u : ZMod (2 ^ m b₀), Φ xr h u) / (2 : ℂ) ^ m b₀‖ ^ 2) /
        ((2 : ℝ) ^ (∑ b ∈ Finset.univ.erase b₀, m b + ∑ b : Fin t, m b * s b)) : ℝ) := by
  intro s' Xrest Htype Φ
  -- Equivalence splitting `x : ∀ b, ZMod (2^m b)` into `(xr : Xrest, u : ZMod (2^m b₀))`
  let eX : (∀ b : Fin t, ZMod (2 ^ m b)) ≃ Xrest × ZMod (2 ^ m b₀) :=
    { toFun := fun x => (fun b => x b.1, x b₀)
      invFun := fun p b => if hb : b = b₀ then hb ▸ p.2 else p.1 ⟨b, hb⟩
      left_inv := fun x => by
        funext b; by_cases hb : b = b₀
        · subst hb; simp
        · simp [hb]
      right_inv := fun ⟨xr, u⟩ => by
        refine Prod.ext (funext fun b => ?_) ?_
        · dsimp only; rw [dif_neg b.2]
        · simp }
  -- Equivalence splitting `h' : ∀ b, Fin (s' b) → ZMod (2^m b)` into `(h : Htype, hnew : ZMod (2^m b₀))`
  let castS : ∀ b : Fin t, s b = if b = b₀ then s b₀ else s' b := fun b => by
    by_cases hb : b = b₀
    · subst hb; simp
    · simp [s', hb]
  let eH : (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b)) ≃ Htype × ZMod (2 ^ m b₀) :=
    { toFun := fun h' =>
        (fun b l =>
          if hb : b = b₀ then
            hb ▸ h' b₀ (Fin.cast (by subst hb; simp [s']) l.castSucc)
          else
            h' b (Fin.cast (by simp [s', hb]) l),
         h' b₀ (Fin.cast (by simp [s']) (Fin.last (s b₀))))
      invFun := fun p b l =>
        if hb : b = b₀ then
          hb ▸ Fin.lastCases p.2 (fun l₀ => p.1 b₀ l₀) (Fin.cast (by subst hb; simp [s']) l)
        else
          p.1 b (Fin.cast (by simp [s', hb]) l)
      left_inv := fun h' => by
        funext b l
        by_cases hb : b = b₀
        · subst hb
          dsimp only; rw [dif_pos rfl]
          by_cases hl : l.val < s b
          · have hce : ∀ heq : s' b = s b + 1,
                Fin.cast heq l = (⟨l.val, hl⟩ : Fin (s b)).castSucc := fun _ => Fin.ext rfl
            rw [hce _, Fin.lastCases_castSucc, dif_pos rfl]
            exact congrArg (h' b) (Fin.ext rfl)
          · have hlast : l.val = s b := by have := l.isLt; simp [s'] at *; omega
            have hce : ∀ heq : s' b = s b + 1,
                Fin.cast heq l = Fin.last (s b) := fun _ => Fin.ext hlast
            rw [hce _, Fin.lastCases_last]
            congr 1; exact Fin.ext hlast.symm
        · simp [hb]
      right_inv := fun ⟨h, hnew⟩ => by
        refine Prod.ext (funext fun b => funext fun l => ?_) ?_
        · by_cases hb : b = b₀
          · subst hb; simp
          · simp [hb]
        · simp }
  -- Equivalence splitting `ω' : ∀ b, Fin (s' b) → Bool` into `(ω, ε : Bool)`
  let Ω := ∀ b : Fin t, Fin (s b) → Bool
  let eΩ : (∀ b : Fin t, Fin (s' b) → Bool) ≃ Ω × Bool :=
    { toFun := fun ω' =>
        (fun b l =>
          if hb : b = b₀ then
            ω' b₀ (Fin.cast (by subst hb; simp [s']) l.castSucc)
          else
            ω' b (Fin.cast (by simp [s', hb]) l),
         ω' b₀ (Fin.cast (by simp [s']) (Fin.last (s b₀))))
      invFun := fun p b l =>
        if hb : b = b₀ then
          Fin.lastCases p.2 (fun l₀ => p.1 b₀ l₀) (Fin.cast (by subst hb; simp [s']) l)
        else
          p.1 b (Fin.cast (by simp [s', hb]) l)
      left_inv := fun ω' => by
        funext b l
        by_cases hb : b = b₀
        · subst hb
          dsimp only; rw [dif_pos rfl]
          by_cases hl : l.val < s b
          · have hce : ∀ heq : s' b = s b + 1,
                Fin.cast heq l = (⟨l.val, hl⟩ : Fin (s b)).castSucc := fun _ => Fin.ext rfl
            rw [hce _, Fin.lastCases_castSucc, dif_pos rfl]
            exact congrArg (ω' b) (Fin.ext rfl)
          · have hlast : l.val = s b := by have := l.isLt; simp [s'] at *; omega
            have hce : ∀ heq : s' b = s b + 1,
                Fin.cast heq l = Fin.last (s b) := fun _ => Fin.ext hlast
            rw [hce _, Fin.lastCases_last]
            exact congrArg (ω' b) (Fin.ext hlast.symm)
        · simp [hb]
      right_inv := fun ⟨ω, ε⟩ => by
        refine Prod.ext (funext fun b => funext fun l => ?_) ?_
        · by_cases hb : b = b₀
          · subst hb; simp
          · simp [hb]
        · simp }
  have hexp_s : ∑ b : Fin t, m b * (s b + 1) =
      (∑ b ∈ Finset.univ.erase b₀, m b + ∑ b : Fin t, m b * s b) + m b₀ := by
    have h1 : ∑ b : Fin t, m b * (s b + 1) = (∑ b : Fin t, m b * s b) + ∑ b : Fin t, m b := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1, ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ b₀)]; ring
  have hexp_s' : ∑ b : Fin t, m b * (s' b + 1) =
      (∑ b ∈ Finset.univ.erase b₀, m b + ∑ b : Fin t, m b * s b) + (m b₀ + m b₀) := by
    have h1 : ∑ b : Fin t, m b * (s' b + 1) = (∑ b : Fin t, m b * (s b + 1)) + m b₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
      have hrest : ∑ b ∈ Finset.univ.erase b₀, m b * (s' b + 1) =
          ∑ b ∈ Finset.univ.erase b₀, m b * (s b + 1) := by
        apply Finset.sum_congr rfl; intro b hb
        simp [s', (Finset.mem_erase.mp hb).1]
      rw [hrest]; simp [s']; ring
    omega
  constructor
  · -- Part 1: formula for `cartesianBoxAvg m s F`
    unfold cartesianBoxAvg
    rw [hexp_s, pow_add, mul_comm ((2 : ℂ) ^ _), ← div_div]
    congr 1
    simp_rw [← Finset.sum_div]
    congr 1
    rw [Fintype.sum_equiv eX _ (fun p => ∑ h : Htype, Φ p.1 h p.2) (fun x => by
      apply Finset.sum_congr rfl; intro h _
      apply Finset.prod_congr rfl; intro ω _
      congr 2; funext b; by_cases hb : b = b₀
      · subst hb; simp [eX]
      · simp [eX, hb])]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro xr _
    rw [Finset.sum_comm]
  · -- Part 2: formula for `cartesianBoxAvg m s' F`
    unfold cartesianBoxAvg
    rw [Fintype.sum_equiv eX _
      (fun p => ∑ h' : (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b)),
        ∏ ω' : (∀ b : Fin t, Fin (s' b) → Bool),
          conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s' b) => ω' b l = true)).card)
            (F (fun b => (if hb : b = b₀ then hb ▸ p.2 else p.1 ⟨b, hb⟩) +
              ∑ l : Fin (s' b), if ω' b l then h' b l else 0)))
      (fun x => by
        apply Finset.sum_congr rfl; intro h' _
        apply Finset.prod_congr rfl; intro ω' _
        congr 2; funext b; by_cases hb : b = b₀
        · subst hb; simp [eX]
        · simp [eX, hb])]
    rw [Fintype.sum_prod_type]
    -- Rewrite inner sum over `h'` via `eH` and product over `ω'` via `eΩ`
    have hinner : ∀ (xr : Xrest) (u : ZMod (2 ^ m b₀)),
        (∑ h' : (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b)),
          ∏ ω' : (∀ b : Fin t, Fin (s' b) → Bool),
            conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s' b) => ω' b l = true)).card)
              (F (fun b => (if hb : b = b₀ then hb ▸ u else xr ⟨b, hb⟩) +
                ∑ l : Fin (s' b), if ω' b l then h' b l else 0))) =
        ∑ h : Htype, ∑ hnew : ZMod (2 ^ m b₀), Φ xr h u * starRingEnd ℂ (Φ xr h (u + hnew)) := by
      intro xr u
      rw [Fintype.sum_equiv eH _
        (fun q => Φ xr q.1 u * starRingEnd ℂ (Φ xr q.1 (u + q.2)))
        (fun h' => by
          rw [Fintype.prod_equiv eΩ _
            (fun r =>
              let pop_r := (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => r.1 b l = true)).card) +
                if r.2 then 1 else 0
              conjBy pop_r
                (F (fun b =>
                  (if hb : b = b₀ then hb ▸ (if r.2 then u + (eH h').2 else u) else xr ⟨b, hb⟩) +
                    ∑ l : Fin (s b), if r.1 b l then (eH h').1 b l else 0)))
            (fun ω' => by
              -- Match popcount and argument of `F` under `eΩ` and `eH`
              have hpop :
                  (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s' b) => ω' b l = true)).card) =
                  (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => (eΩ ω').1 b l = true)).card) +
                    if (eΩ ω').2 then 1 else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
                have hrest :
                    ∑ b ∈ Finset.univ.erase b₀, (Finset.univ.filter (fun l : Fin (s' b) => ω' b l = true)).card =
                    ∑ b ∈ Finset.univ.erase b₀, (Finset.univ.filter (fun l : Fin (s b) => (eΩ ω').1 b l = true)).card := by
                  apply Finset.sum_congr rfl; intro b hb
                  have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
                  refine Finset.card_bij (fun l _ => Fin.cast (by simp [s', hne]) l) ?_ ?_ ?_
                  · intro l hl; simp [eΩ, hne, (Finset.mem_filter.mp hl).2]
                  · intro l₁ _ l₂ _ heq; exact Fin.ext (by simpa [Fin.ext_iff] using heq)
                  · intro l hl
                    refine ⟨Fin.cast (by simp [s', hne]) l, ?_, by ext; simp⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
                    simpa [eΩ, hne] using hl
                rw [hrest]
                -- Compare `b₀` coordinate (`Fin (s b₀ + 1)` vs `Fin (s b₀)` + last)
                have hcard_b0 :
                    (Finset.univ.filter (fun l : Fin (s' b₀) => ω' b₀ l = true)).card =
                    (Finset.univ.filter (fun l : Fin (s b₀) => (eΩ ω').1 b₀ l = true)).card +
                      if (eΩ ω').2 then 1 else 0 := by
                  have hequiv : (Finset.univ.filter (fun l : Fin (s' b₀) => ω' b₀ l = true)).card =
                      (Finset.univ.filter (fun l : Fin (s b₀ + 1) =>
                        ω' b₀ (Fin.cast (by simp [s']) l) = true)).card := by
                    refine Finset.card_bij (fun l _ => Fin.cast (by simp [s']) l) ?_ ?_ ?_
                    · intro l hl
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
                      simpa using hl
                    · intro l₁ _ l₂ _ heq; exact Fin.ext (by simpa [Fin.ext_iff] using heq)
                    · intro l hl
                      exact ⟨Fin.cast (by simp [s']) l, by simpa using hl, by ext; simp⟩
                  rw [hequiv]
                  have hsplit : ∑ l : Fin (s b₀ + 1), (if ω' b₀ (Fin.cast (by simp [s']) l) = true then 1 else 0) =
                      (∑ l : Fin (s b₀), if ω' b₀ (Fin.cast (by simp [s']) l.castSucc) = true then 1 else 0) +
                        (if ω' b₀ (Fin.cast (by simp [s']) (Fin.last (s b₀))) = true then 1 else 0) :=
                    Fin.sum_univ_castSucc _
                  simp only [Finset.card_filter] at hsplit ⊢
                  simpa [eΩ] using hsplit
                omega
              rw [hpop]
              congr 2
              funext b
              by_cases hb : b = b₀
              · subst hb
                simp only [↓reduceDIte]
                have hsum_b0 :
                    (∑ l : Fin (s' b), if ω' b l then h' b l else 0) =
                    (∑ l : Fin (s b), if (eΩ ω').1 b l then (eH h').1 b l else 0) +
                      (if (eΩ ω').2 then (eH h').2 else 0) := by
                  have hcast :
                      (∑ l : Fin (s' b), if ω' b l then h' b l else 0) =
                      ∑ l : Fin (s b + 1),
                        if ω' b (Fin.cast (by simp [s']) l) then h' b (Fin.cast (by simp [s']) l) else 0 := by
                    exact Fintype.sum_equiv (finCongr (by simp [s'])) _ _ (fun _ => rfl)
                  rw [hcast, Fin.sum_univ_castSucc]
                  simp [eΩ, eH]
                rw [hsum_b0]
                cases (eΩ ω').2 <;> simp <;> abel
              · simp only [hb, ↓reduceDIte]
                congr 1
                exact Fintype.sum_equiv (finCongr (by simp [s', hb])) _ _ (fun l => by
                  simp [eΩ, eH, hb]) )]
          rw [Fintype.prod_prod_type]
          -- Split `∏ ω, ∏ ε : Bool, ...` into `(∏ ω, ε=false) * (∏ ω, ε=true)`
          have hbool : ∀ (g : Bool → ℂ), (∏ ε : Bool, g ε) = g false * g true := fun g => by
            rw [Fintype.prod_bool, mul_comm]
          simp_rw [hbool, Finset.prod_mul_distrib]
          congr 1
          dsimp only [Φ]
          rw [map_prod]
          apply Finset.prod_congr rfl; intro ω _
          simp only [↓reduceIte, conjBy_succ])]
      rw [Fintype.sum_prod_type]
    simp_rw [hinner]
    -- Rearrange `∑ xr, ∑ u, ∑ h, ∑ hnew` to `∑ xr, ∑ h, (∑ u, Φ u) * conj (∑ v, Φ v)`
    have hrearr :
        (∑ xr : Xrest, ∑ u : ZMod (2 ^ m b₀), ∑ h : Htype, ∑ hnew : ZMod (2 ^ m b₀),
          Φ xr h u * starRingEnd ℂ (Φ xr h (u + hnew))) =
        ∑ xr : Xrest, ∑ h : Htype,
          ((‖∑ u : ZMod (2 ^ m b₀), Φ xr h u‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl; intro xr _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _
      have hshift : ∀ u : ZMod (2 ^ m b₀),
          (∑ hnew : ZMod (2 ^ m b₀), Φ xr h u * starRingEnd ℂ (Φ xr h (u + hnew))) =
          Φ xr h u * starRingEnd ℂ (∑ v : ZMod (2 ^ m b₀), Φ xr h v) := by
        intro u
        rw [← Finset.mul_sum, map_sum]
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)
      simp_rw [hshift, ← Finset.sum_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hrearr, hexp_s']
    push_cast
    rw [pow_add _ _ (m b₀ + m b₀), pow_add _ (m b₀) (m b₀), mul_comm ((2 : ℂ) ^ _), ← div_div]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro xr _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro h _
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    push_cast
    ring

lemma cartesianBoxAvg_nonneg_of_pos {t : ℕ} (m s : Fin t → ℕ)
    (b₀ : Fin t) (hs : 1 ≤ s b₀) (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ cartesianBoxAvg m s F = (r : ℂ) := by
  let s₀ := Function.update s b₀ (s b₀ - 1)
  have hs_eq : s = Function.update s₀ b₀ (s₀ b₀ + 1) := by
    funext b; by_cases hb : b = b₀
    · subst hb; simp [s₀]; omega
    · simp [s₀, hb]
  rw [hs_eq]
  have h2 := (cartesianBoxAvg_update_succ_real m s₀ b₀ F).2
  refine ⟨_, ?_, h2⟩
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · positivity

/-- Monotonicity of `cartesianBoxNorm` under incrementing a single coordinate order `s b₀`. -/
lemma cartesianBoxNorm_le_update_succ {t : ℕ} (m s : Fin t → ℕ) (b₀ : Fin t)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) :
    cartesianBoxNorm m s F ≤ cartesianBoxNorm m (Function.update s b₀ (s b₀ + 1)) F := by
  let s' := Function.update s b₀ (s b₀ + 1)
  have hreal := cartesianBoxAvg_update_succ_real m s b₀ F
  set D_exp := ∑ b ∈ Finset.univ.erase b₀, m b + ∑ b : Fin t, m b * s b
  set Xrest := ∀ b : {b : Fin t // b ≠ b₀}, ZMod (2 ^ m b.1)
  set Htype := ∀ b : Fin t, Fin (s b) → ZMod (2 ^ m b)
  let g : Xrest × Htype → ℂ := fun p =>
    (∑ u : ZMod (2 ^ m b₀),
      ∏ ω : (∀ b : Fin t, Fin (s b) → Bool),
        conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card)
          (F (fun b =>
            (if hb : b = b₀ then hb ▸ u else p.1 ⟨b, hb⟩) +
              ∑ l : Fin (s b), if ω b l then p.2 b l else 0))) / (2 : ℂ) ^ m b₀
  have hcard_I : (Fintype.card (Xrest × Htype) : ℝ) = (2 : ℝ) ^ D_exp := by
    have hpos : ∀ b : Fin t, NeZero (2 ^ m b) := fun b => ⟨by positivity⟩
    have h1 : Fintype.card Xrest = 2 ^ (∑ b ∈ Finset.univ.erase b₀, m b) := by
      have hX : Fintype.card Xrest = ∏ b : {b : Fin t // b ≠ b₀}, 2 ^ m b.1 := by
        simp [Xrest, Fintype.card_pi, ZMod.card]
      rw [hX, Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩
      · intro b₁ _ b₂ _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have h2 : Fintype.card Htype = 2 ^ (∑ b : Fin t, m b * s b) := card_cyclic_shifts m s
    rw [Fintype.card_prod, h1, h2]
    push_cast; rw [← pow_add]
  have hsq_le : ‖cartesianBoxAvg m s F‖ ^ 2 ≤ ‖cartesianBoxAvg m s' F‖ := by
    have h1 : ‖cartesianBoxAvg m s F‖ ≤ (∑ p : Xrest × Htype, ‖g p‖) / (2 : ℝ) ^ D_exp := by
      rw [hreal.1, norm_div, norm_pow, Complex.norm_ofNat]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc ‖∑ xr : Xrest, ∑ h : Htype, g (xr, h)‖
          = ‖∑ p : Xrest × Htype, g p‖ := by rw [Fintype.sum_prod_type]
        _ ≤ ∑ p : Xrest × Htype, ‖g p‖ := norm_sum_le _ _
    have h2 : ‖cartesianBoxAvg m s' F‖ = (∑ p : Xrest × Htype, ‖g p‖ ^ 2) / (2 : ℝ) ^ D_exp := by
      rw [hreal.2, Complex.norm_real, Real.norm_of_nonneg]
      · congr 1; exact (Fintype.sum_prod_type (fun p : Xrest × Htype => ‖g p‖ ^ 2)).symm
      · apply div_nonneg
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        · positivity
    rw [h2]
    have hcs : (∑ p : Xrest × Htype, ‖g p‖) ^ 2 ≤
        (Fintype.card (Xrest × Htype) : ℝ) * ∑ p : Xrest × Htype, ‖g p‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Xrest × Htype)))
        (f := fun p => ‖g p‖)
    rw [hcard_I] at hcs
    calc ‖cartesianBoxAvg m s F‖ ^ 2
        ≤ ((∑ p : Xrest × Htype, ‖g p‖) / (2 : ℝ) ^ D_exp) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (∑ p : Xrest × Htype, ‖g p‖) ^ 2 / ((2 : ℝ) ^ D_exp * (2 : ℝ) ^ D_exp) := by
          rw [div_pow, sq, sq]
      _ ≤ ((2 : ℝ) ^ D_exp * ∑ p : Xrest × Htype, ‖g p‖ ^ 2) / ((2 : ℝ) ^ D_exp * (2 : ℝ) ^ D_exp) :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = (∑ p : Xrest × Htype, ‖g p‖ ^ 2) / (2 : ℝ) ^ D_exp := by
          have hD : (2 : ℝ) ^ D_exp ≠ 0 := by positivity
          field_simp [hD]
  rw [cartesianBoxNorm_eq_avg, cartesianBoxNorm_eq_avg]
  have hsum_s' : ∑ b : Fin t, s' b = (∑ b : Fin t, s b) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
    have hrest : ∑ b ∈ Finset.univ.erase b₀, s' b = ∑ b ∈ Finset.univ.erase b₀, s b :=
      Finset.sum_congr rfl fun b hb => by simp [s', (Finset.mem_erase.mp hb).1]
    rw [hrest]; simp [s']; omega
  have hexp_eq : (1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s b) =
      (2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) := by
    rw [hsum_s', pow_succ]; field_simp
  calc ‖cartesianBoxAvg m s F‖ ^ ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s b))
      = (‖cartesianBoxAvg m s F‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) := by
        rw [← Real.rpow_mul (norm_nonneg _), ← hexp_eq]
    _ = (‖cartesianBoxAvg m s F‖ ^ 2) ^ ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) := by
        rw [Real.rpow_two]
    _ ≤ ‖cartesianBoxAvg m s' F‖ ^ ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity)

/-- Full order monotonicity of `cartesianBoxNorm`: if `∀ b, s b ≤ s' b`, then
`cartesianBoxNorm m s F ≤ cartesianBoxNorm m s' F`. -/
lemma cartesianBoxNorm_mono {t : ℕ} (m s s' : Fin t → ℕ) (hle : ∀ b, s b ≤ s' b)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ) :
    cartesianBoxNorm m s F ≤ cartesianBoxNorm m s' F := by
  suffices h : ∀ k : ℕ, ∀ s : Fin t → ℕ, (∀ b, s b ≤ s' b) →
      (∑ b : Fin t, (s' b - s b)) = k → cartesianBoxNorm m s F ≤ cartesianBoxNorm m s' F by
    exact h _ s hle rfl
  intro k
  induction k with
  | zero =>
    intro s hle hsum
    have heq : s = s' := by
      funext b
      have h0 : s' b - s b = 0 :=
        Finset.sum_eq_zero_iff.mp hsum b (Finset.mem_univ b)
      have := hle b; omega
    rw [heq]
  | succ k ih =>
    intro s hle hsum
    have hex : ∃ b₀ : Fin t, s b₀ < s' b₀ := by
      by_contra hall; push_neg at hall
      have h0 : ∑ b : Fin t, (s' b - s b) = 0 :=
        Finset.sum_eq_zero fun b _ => by have := hall b; omega
      omega
    obtain ⟨b₀, hb₀⟩ := hex
    let s₁ := Function.update s b₀ (s b₀ + 1)
    have hle₁ : ∀ b, s₁ b ≤ s' b := fun b => by
      by_cases hb : b = b₀
      · subst hb; simp [s₁]; omega
      · simp [s₁, hb, hle b]
    have hsum₁ : ∑ b : Fin t, (s' b - s₁ b) = k := by
      have hdiff : ∑ b : Fin t, (s' b - s b) = (∑ b : Fin t, (s' b - s₁ b)) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
        have hrest : ∑ b ∈ Finset.univ.erase b₀, (s' b - s b) =
            ∑ b ∈ Finset.univ.erase b₀, (s' b - s₁ b) :=
          Finset.sum_congr rfl fun b hb => by simp [s₁, (Finset.mem_erase.mp hb).1]
        rw [hrest]; simp [s₁]; omega
      omega
    exact le_trans (cartesianBoxNorm_le_update_succ m s b₀ F) (ih s₁ hle₁ hsum₁)

/-! ## Section 3: Degree lowering of `2 • P` and parity of `Nat.choose (2 ^ g) k` -/

lemma degreeLE_two_nsmul {n j : ℕ} (hj : 1 ≤ j) {P : Phase n} (hP : degreeLE j P) :
    degreeLE (j - 1) (fun x => (2 : ℕ) • P x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_sub_one]
  clear hj
  induction k generalizing P with
  | zero =>
    intro x y
    have hx := D40cMass.degreeLE_two_pow_torsion hP x
    have hy := D40cMass.degreeLE_two_pow_torsion hP y
    simp only [pow_one, smul_sub, sub_eq_zero] at hx hy
    exact hx.trans hy.symm
  | succ k ih =>
    intro h
    have hrew : (fun x => (2 : ℕ) • P (x + h) - (2 : ℕ) • P x) =
        (fun x => (2 : ℕ) • (P (x + h) - P x)) := by
      funext x; rw [smul_sub]
    rw [hrew]
    exact ih (hP h)

lemma degreeLE_even_nsmul {n j : ℕ} (hj : 1 ≤ j) {P : Phase n} (hP : degreeLE j P)
    {c : ℕ} (hc : 2 ∣ c) :
    degreeLE (j - 1) (fun x => c • P x) := by
  obtain ⟨m, rfl⟩ := hc
  have hrew : (fun x => (2 * m) • P x) = (fun x => (m : ℤ) • ((2 : ℕ) • P x)) := by
    funext x; rw [natCast_zsmul, ← mul_nsmul, mul_comm 2 m]
  rw [hrew]
  exact D40dRestriction.degreeLE_zsmul m (degreeLE_two_nsmul hj hP)

lemma two_dvd_choose_two_pow {g k : ℕ} (hk0 : 0 < k) (hkg : k < 2 ^ g) :
    2 ∣ Nat.choose (2 ^ g) k := by
  -- Use `k * choose (2^g) k = 2^g * choose (2^g - 1) (k - 1)` and 2-adic valuation of `k`
  have h2g_pos : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by norm_num)
  have hid : k * Nat.choose (2 ^ g) k = 2 ^ g * Nat.choose (2 ^ g - 1) (k - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (2 ^ g - 1) (k - 1)
    -- `h1 : (2^g - 1 + 1) * choose (2^g - 1) (k - 1) = choose (2^g - 1 + 1) (k - 1 + 1) * (k - 1 + 1)`
    have h2 : 2 ^ g - 1 + 1 = 2 ^ g := Nat.sub_add_cancel h2g_pos
    have h3 : k - 1 + 1 = k := Nat.sub_add_cancel hk0
    rw [h2, h3] at h1
    linarith
  -- Write `k = 2 ^ a * r` with `Odd r`
  have hdecomp : ∃ a r : ℕ, Odd r ∧ k = 2 ^ a * r := by
    clear hkg hid
    induction k using Nat.strong_induction_on with
    | ind n ih =>
      by_cases heven : 2 ∣ n
      · obtain ⟨m, rfl⟩ := heven
        have hm0 : 0 < m := by omega
        obtain ⟨a, r, hr, hm⟩ := ih m (by omega) hm0
        exact ⟨a + 1, r, hr, by rw [hm, pow_succ]; ring⟩
      · exact ⟨0, n, Nat.not_even_iff_odd.mp (fun ⟨m, hm⟩ => heven ⟨m, by omega⟩), by simp⟩
  obtain ⟨a, r, hr_odd, hk_eq⟩ := hdecomp
  have hr_pos : 0 < r := by
    by_contra h0; push_neg at h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hk_eq; omega
  have ha_lt_g : a < g := by
    by_contra hge; push_neg at hge
    have hpow : 2 ^ g ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hge
    have hle : 2 ^ g ≤ 2 ^ a * r := le_trans hpow (Nat.le_mul_of_pos_right _ hr_pos)
    omega
  have hdvd_pow : 2 ^ (a + 1) ∣ 2 ^ g := Nat.pow_dvd_pow 2 ha_lt_g
  have hdvd_rhs : 2 ^ (a + 1) ∣ 2 ^ a * (r * Nat.choose (2 ^ g) k) := by
    have heq : 2 ^ a * (r * Nat.choose (2 ^ g) k) = 2 ^ g * Nat.choose (2 ^ g - 1) (k - 1) := by
      rw [← mul_assoc, ← hk_eq]; exact hid
    rw [heq]
    exact dvd_mul_of_dvd_left hdvd_pow _
  have hdvd_2 : 2 ∣ r * Nat.choose (2 ^ g) k := by
    rw [pow_succ] at hdvd_rhs
    exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ a)).mp hdvd_rhs
  have hcop : Nat.Coprime 2 r := by
    rw [Nat.coprime_comm]
    exact hr_odd.coprime_two_right
  exact hcop.dvd_of_dvd_mul_left hdvd_2

/-! ## Section 4: Computable box parameters, cyclic gap, and carry isolation -/

def boxG (smax : ℕ) : ℕ := smax
def boxH (smax : ℕ) : ℕ := 2 ^ boxG smax
def boxh (j smax : ℕ) : ℕ := boxH smax + j + 2
def boxD (j smax : ℕ) : ℕ := boxG smax + boxh j smax + 2
def boxL (j smax : ℕ) : ℕ := 10 * (j + 1) * boxD j smax

/-- `boxG ≤ boxD` (repair helper, Q9117). -/
theorem boxG_le_boxD (j smax : ℕ) : boxG smax ≤ boxD j smax := by unfold boxD; omega

/-- `boxD ≤ boxL` (repair helper, Q9117). -/
theorem boxD_le_boxL (j smax : ℕ) : boxD j smax ≤ boxL j smax := by
  unfold boxL; exact Nat.le_mul_of_pos_left _ (by positivity)

/-- `boxG ≤ boxL` (repair helper, Q9117). -/
theorem boxG_le_boxL (j smax : ℕ) : boxG smax ≤ boxL j smax :=
  (boxG_le_boxD j smax).trans (boxD_le_boxL j smax)

/-- Explicit primitive-recursive scale function `boxK` for `DigitSums.H1A.InternalSpecs.prop_box`. -/
def boxK (u : ℕ) : ℕ :=
  let j := (Nat.unpair u).1
  let t := (Nat.unpair (Nat.unpair u).2).1
  let smax := (Nat.unpair (Nat.unpair u).2).2
  let H := boxH smax
  let D := boxD j smax
  let L := boxL j smax
  let N_int := 2 ^ (t * L)
  let E_pkt := (H + j) * L
  let R_den := restrDenom j j E_pkt
  let C_loss := 2 * L * t + j * t * N_int
  let C_exp := 2 * N_int * 2 ^ (t * (H + j)) * R_den
  2 * C_loss + C_exp + 10

lemma primrec_boxK : Primrec boxK := by
  unfold boxK boxH boxG boxD boxh boxL restrDenom
  have h1 : Primrec (fun u : ℕ => (Nat.unpair u).1) := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun u : ℕ => (Nat.unpair (Nat.unpair u).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have h3 : Primrec (fun u : ℕ => (Nat.unpair (Nat.unpair u).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hH : Primrec (fun u : ℕ => 2 ^ (Nat.unpair (Nat.unpair u).2).2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) h3
  have hh : Primrec (fun u : ℕ => 2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hH h1) (Primrec.const 2)
  have hD : Primrec (fun u : ℕ => (Nat.unpair (Nat.unpair u).2).2 +
      (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp h3 hh) (Primrec.const 2)
  have hL : Primrec (fun u : ℕ => 10 * ((Nat.unpair u).1 + 1) *
      ((Nat.unpair (Nat.unpair u).2).2 +
        (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.nat_add.comp h1 (Primrec.const 1))) hD
  have hN : Primrec (fun u : ℕ => 2 ^ ((Nat.unpair (Nat.unpair u).2).1 *
      (10 * ((Nat.unpair u).1 + 1) *
        ((Nat.unpair (Nat.unpair u).2).2 +
          (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2)))) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) (Primrec.nat_mul.comp h2 hL)
  have hE : Primrec (fun u : ℕ => (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1) *
      (10 * ((Nat.unpair u).1 + 1) *
        ((Nat.unpair (Nat.unpair u).2).2 +
          (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2))) :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hH h1) hL
  have hR : Primrec (fun u : ℕ => 2 * (Nat.unpair u).1 *
      (2 ^ (2 * (Nat.unpair u).1 * 2 ^ ((2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1) *
        (10 * ((Nat.unpair u).1 + 1) *
          ((Nat.unpair (Nat.unpair u).2).2 +
            (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2)))) *
        2 ^ (Nat.unpair u).1)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) h1)
      (Primrec.nat_mul.comp
        ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) h1)
            ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) hE)))
        ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) h1))
  have hCloss : Primrec (fun u : ℕ => 2 * (10 * ((Nat.unpair u).1 + 1) *
      ((Nat.unpair (Nat.unpair u).2).2 +
        (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2)) *
        (Nat.unpair (Nat.unpair u).2).1 +
      (Nat.unpair u).1 * (Nat.unpair (Nat.unpair u).2).1 *
        2 ^ ((Nat.unpair (Nat.unpair u).2).1 *
          (10 * ((Nat.unpair u).1 + 1) *
            ((Nat.unpair (Nat.unpair u).2).2 +
              (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2)))) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hL) h2)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) hN)
  have hCexp : Primrec (fun u : ℕ => 2 *
      2 ^ ((Nat.unpair (Nat.unpair u).2).1 *
        (10 * ((Nat.unpair u).1 + 1) *
          ((Nat.unpair (Nat.unpair u).2).2 +
            (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2))) *
      2 ^ ((Nat.unpair (Nat.unpair u).2).1 * (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1)) *
      (2 * (Nat.unpair u).1 *
        (2 ^ (2 * (Nat.unpair u).1 * 2 ^ ((2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1) *
          (10 * ((Nat.unpair u).1 + 1) *
            ((Nat.unpair (Nat.unpair u).2).2 +
              (2 ^ (Nat.unpair (Nat.unpair u).2).2 + (Nat.unpair u).1 + 2) + 2)))) *
          2 ^ (Nat.unpair u).1))) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2) hN)
        ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
          (Primrec.nat_mul.comp h2 (Primrec.nat_add.comp hH h1))))
      hR
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hCloss) hCexp)
    (Primrec.const 10)

lemma computable_boxK : Computable boxK := primrec_boxK.to_comp

/-- Cyclic gap lemma: any nonempty subset `T ⊆ Fin L` of size `≤ j` (with `L ≥ (D + 2) * j`
and `L > 0`) has an element `r_spec ∈ T` whose preceding `D` residues mod `L` are outside `T`. -/
lemma exists_cyclic_gap {L D j : ℕ} (hL : 0 < L) (hj : 1 ≤ j) (hgap : (D + 2) * j ≤ L)
    (T : Finset (Fin L)) (hT_ne : T.Nonempty) (hT_le : T.card ≤ j) :
    ∃ r_spec ∈ T, ∀ d : ℕ, 1 ≤ d → d ≤ D →
      (⟨(r_spec.val + L - d) % L, Nat.mod_lt _ hL⟩ : Fin L) ∉ T := by
  -- For each `r ∈ T`, define `nextDist r` as the least `d ≥ 1` with `(r + d) % L ∈ T`.
  have hex_d : ∀ r ∈ T, ∃ d : ℕ, 1 ≤ d ∧ d ≤ L ∧
      (⟨(r.val + d) % L, Nat.mod_lt _ hL⟩ : Fin L) ∈ T := by
    intro r hr
    refine ⟨L, hL, le_rfl, ?_⟩
    have hmod : (r.val + L) % L = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    simpa [Fin.ext_iff, hmod] using hr
  let nextDist : Fin L → ℕ := fun r =>
    if hr : r ∈ T then Nat.find (hex_d r hr) else 0
  have hnd_spec : ∀ r (hr : r ∈ T),
      1 ≤ nextDist r ∧ nextDist r ≤ L ∧
      (⟨(r.val + nextDist r) % L, Nat.mod_lt _ hL⟩ : Fin L) ∈ T ∧
      ∀ d : ℕ, 1 ≤ d → d < nextDist r →
        (⟨(r.val + d) % L, Nat.mod_lt _ hL⟩ : Fin L) ∉ T := by
    intro r hr
    have hspec := Nat.find_spec (hex_d r hr)
    refine ⟨by simp [nextDist, hr, hspec.1], by simp [nextDist, hr, hspec.2.1],
      by simpa [nextDist, hr] using hspec.2.2, ?_⟩
    intro d hd1 hdlt hmem
    simp only [nextDist, hr, ↓reduceDIte] at hdlt
    have hlt_L : d ≤ L := le_trans (le_of_lt hdlt) hspec.2.1
    exact Nat.find_min (hex_d r hr) hdlt ⟨hd1, hlt_L, hmem⟩
  -- Every `x : Fin L` is reached from some `r ∈ T` by `k < nextDist r` steps
  have hcover : (Finset.univ : Finset (Fin L)) ⊆
      T.biUnion (fun r => (Finset.range (nextDist r)).image
        (fun k => (⟨(r.val + k) % L, Nat.mod_lt _ hL⟩ : Fin L))) := by
    intro x _
    -- Find the least `k ≥ 0` such that `(x - k) % L ∈ T`
    have hex_back : ∃ k : ℕ, k < L ∧
        (⟨(x.val + L - k) % L, Nat.mod_lt _ hL⟩ : Fin L) ∈ T := by
      obtain ⟨r₀, hr₀⟩ := hT_ne
      let k := (x.val + L - r₀.val) % L
      refine ⟨k, Nat.mod_lt _ hL, ?_⟩
      have hmod : (x.val + L - k) % L = r₀.val := by
        have hx := x.isLt; have hr := r₀.isLt
        by_cases hxr : r₀.val ≤ x.val
        · have hk : k = x.val - r₀.val := by
            dsimp only [k]; rw [show x.val + L - r₀.val = (x.val - r₀.val) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hk, show x.val + L - (x.val - r₀.val) = r₀.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have hk : k = x.val + L - r₀.val := by
            dsimp only [k]; exact Nat.mod_eq_of_lt (by omega)
          rw [hk, show x.val + L - (x.val + L - r₀.val) = r₀.val by omega,
            Nat.mod_eq_of_lt hr]
      simpa [Fin.ext_iff, hmod] using hr₀
    let k := Nat.find hex_back
    have hk_spec := Nat.find_spec hex_back
    let r : Fin L := ⟨(x.val + L - k) % L, Nat.mod_lt _ hL⟩
    have hrT : r ∈ T := hk_spec.2
    have hrx : (⟨(r.val + k) % L, Nat.mod_lt _ hL⟩ : Fin L) = x := by
      ext; dsimp only [r]
      have hx := x.isLt; have hk := hk_spec.1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show x.val + L - k + k = x.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hk_lt : k < nextDist r := by
      by_contra hge; push_neg at hge
      have hnd := hnd_spec r hrT
      have hpos : nextDist r ≤ k := hge
      let k' := k - nextDist r
      have hk'_lt : k' < k := by omega
      have hmem' : (⟨(x.val + L - k') % L, Nat.mod_lt _ hL⟩ : Fin L) ∈ T := by
        have hmod : (x.val + L - k') % L = (r.val + nextDist r) % L := by
          have hx := x.isLt; have hk := hk_spec.1
          dsimp only [r, k']
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show x.val + L - k + nextDist r = x.val + L - (k - nextDist r) by omega]
        simpa [Fin.ext_iff, hmod] using hnd.2.2.1
      exact Nat.find_min hex_back hk'_lt ⟨by omega, hmem'⟩
    exact Finset.mem_biUnion.mpr ⟨r, hrT, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hrx⟩⟩
  -- Therefore `L ≤ ∑ r ∈ T, nextDist r`
  have hsum_ge : L ≤ ∑ r ∈ T, nextDist r := by
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ ≤ (T.biUnion (fun r => (Finset.range (nextDist r)).image
            (fun k => (⟨(r.val + k) % L, Nat.mod_lt _ hL⟩ : Fin L)))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ r ∈ T, ((Finset.range (nextDist r)).image
            (fun k => (⟨(r.val + k) % L, Nat.mod_lt _ hL⟩ : Fin L))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ r ∈ T, (Finset.range (nextDist r)).card :=
          Finset.sum_le_sum fun r _ => Finset.card_image_le
      _ = ∑ r ∈ T, nextDist r := by simp
  -- By pigeonhole, some `r_prev ∈ T` has `nextDist r_prev ≥ D + 2`
  have hex_big : ∃ r ∈ T, D + 2 ≤ nextDist r := by
    by_contra hall; push_neg at hall
    have hlt : ∑ r ∈ T, nextDist r ≤ T.card * (D + 1) := by
      calc ∑ r ∈ T, nextDist r
          ≤ ∑ _r ∈ T, (D + 1) := Finset.sum_le_sum fun r hr => by have := hall r hr; omega
        _ = T.card * (D + 1) := by simp
    have : T.card * (D + 1) ≤ j * (D + 1) := Nat.mul_le_mul_right _ hT_le
    nlinarith
  obtain ⟨r_prev, hr_prev, hbig⟩ := hex_big
  have hnd := hnd_spec r_prev hr_prev
  let r_spec : Fin L := ⟨(r_prev.val + nextDist r_prev) % L, Nat.mod_lt _ hL⟩
  refine ⟨r_spec, hnd.2.2.1, ?_⟩
  intro d hd1 hdD
  have hmod : (r_spec.val + L - d) % L = (r_prev.val + (nextDist r_prev - d)) % L := by
    have h1 := hnd.2.1
    have h2 : d < nextDist r_prev := by omega
    dsimp only [r_spec]
    have hsub : (r_prev.val + nextDist r_prev) % L + L - d =
        (r_prev.val + nextDist r_prev) % L + (L - d) := by omega
    rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : r_prev.val + nextDist r_prev + (L - d) =
        r_prev.val + (nextDist r_prev - d) + L := by omega
    rw [heq, Nat.add_mod_right]
  have hnot := hnd.2.2.2 (nextDist r_prev - d) (by omega) (by omega)
  simpa [Fin.ext_iff, hmod] using hnot

/-- Core `ℕ` bit-for-bit carry isolation for a single packet `[lo, hi)` inside a word sum:
if `c_in < 2 ^ h` and `S_mid` is supported on `[h + 2, D]` (via `k_spec * u_spec * 2^(h+2)`
with `k_spec ≤ 2^g`, `D = g + h + 2`) plus distinct single bits in `(D, hi - lo)`, then
`c_in + S_mid < 2 ^ (hi - lo)` (zero carry out!) and every bit of `c_in + S_mid` is
determined cleanly without carry interaction. -/
lemma packet_sum_bit_isolation {g h D len : ℕ} (hD : D = g + h + 2) (hD_lt : D < len)
    (c_in k_spec u_spec : ℕ) (hc : c_in < 2 ^ h) (hk : k_spec ≤ 2 ^ g) (hu : u_spec ≤ 1)
    (ord_bits : ℕ → Bool) (hord_lo : ∀ p, p ≤ D → ord_bits p = false)
    (hord_hi : ∀ p, len ≤ p → ord_bits p = false) :
    let ord_sum := ∑ p ∈ Finset.range len, if ord_bits p then 2 ^ p else 0
    let S_pkt := c_in + (k_spec * u_spec) * 2 ^ (h + 2) + ord_sum
    S_pkt < 2 ^ len ∧
    (∀ p < h + 2, S_pkt.testBit p = c_in.testBit p) ∧
    (∀ p, h + 2 ≤ p → p ≤ D → S_pkt.testBit p = (k_spec * u_spec).testBit (p - (h + 2))) ∧
    (∀ p, D < p → p < len → S_pkt.testBit p = ord_bits p) := by
  intro ord_sum S_pkt
  -- Note: `c_in < 2^(h+2)` and `k_spec * u_spec ≤ 2^g`, so `c_in + (k_spec * u_spec) * 2^(h+2) < 2^(D+1)`
  have hc_lt : c_in < 2 ^ (h + 2) := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hku_le : k_spec * u_spec ≤ 2 ^ g := by
    calc k_spec * u_spec ≤ k_spec * 1 := Nat.mul_le_mul_left _ hu
      _ = k_spec := mul_one _
      _ ≤ 2 ^ g := hk
  -- Wait: if `k_spec * u_spec = 2^g`, then `(k_spec * u_spec) * 2^(h+2) = 2^(g+h+2) = 2^D`,
  -- and `c_in < 2^h < 2^D`, so `c_in + (k_spec * u_spec) * 2^(h+2) < 2^D + 2^D = 2^(D+1)`!
  have hlow_lt : c_in + (k_spec * u_spec) * 2 ^ (h + 2) < 2 ^ (D + 1) := by
    have h1 : (k_spec * u_spec) * 2 ^ (h + 2) ≤ 2 ^ D := by
      calc (k_spec * u_spec) * 2 ^ (h + 2)
          ≤ 2 ^ g * 2 ^ (h + 2) := Nat.mul_le_mul_right _ hku_le
        _ = 2 ^ (g + (h + 2)) := (pow_add 2 g (h + 2)).symm
        _ = 2 ^ D := by congr 1; omega
    have h2 : c_in < 2 ^ D := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ 2 D]; omega
  -- `ord_sum` is a multiple of `2^(D+1)` and `< 2^len`
  have hord_eq : ord_sum = 2 ^ (D + 1) *
      ∑ q ∈ Finset.range (len - (D + 1)), if ord_bits (q + (D + 1)) then 2 ^ q else 0 := by
    dsimp only [ord_sum]
    rw [Finset.mul_sum]
    have hsplit : Finset.range len =
        Finset.range (D + 1) ∪ (Finset.range (len - (D + 1))).image (fun q => q + (D + 1)) := by
      ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hp
        by_cases hle : p < D + 1
        · left; exact hle
        · right; exact ⟨p - (D + 1), by omega, by omega⟩
      · rintro (hp | ⟨q, hq, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (D + 1))
        ((Finset.range (len - (D + 1))).image (fun q => q + (D + 1))) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨q, _, rfl⟩
      simp only [Finset.mem_range] at hp1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ p ∈ Finset.range (D + 1), (if ord_bits p then 2 ^ p else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [hord_lo p (by have := Finset.mem_range.mp hp; omega)]; simp
    rw [hzero, zero_add, Finset.sum_image (fun _ _ _ _ h => by omega)]
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> simp [pow_add, mul_comm]
  set ord_hi := ∑ q ∈ Finset.range (len - (D + 1)), if ord_bits (q + (D + 1)) then 2 ^ q else 0
  have hord_hi_lt : ord_hi < 2 ^ (len - (D + 1)) := by
    have hgeom : ∀ n : ℕ, ∑ q ∈ Finset.range n, 2 ^ q = 2 ^ n - 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
        omega
    have hle : ord_hi ≤ ∑ q ∈ Finset.range (len - (D + 1)), 2 ^ q :=
      Finset.sum_le_sum fun q _ => by split_ifs <;> simp
    have hpos : 1 ≤ 2 ^ (len - (D + 1)) := Nat.one_le_pow _ 2 (by norm_num)
    rw [hgeom] at hle; omega
  have hord_hi_bit : ∀ q < len - (D + 1), ord_hi.testBit q = ord_bits (q + (D + 1)) := by
    have hgen : ∀ (N : ℕ) (f : ℕ → Bool) (q : ℕ), q < N →
        (∑ r ∈ Finset.range N, if f r then 2 ^ r else 0).testBit q = f q := by
      intro N
      induction N with
      | zero => intro _ q hq; omega
      | succ N ih =>
        intro f q hq
        rw [Finset.sum_range_succ]
        set S := ∑ r ∈ Finset.range N, if f r then 2 ^ r else 0
        have hS_lt : S < 2 ^ N := by
          have hgeom : ∀ n : ℕ, ∑ r ∈ Finset.range n, 2 ^ r = 2 ^ n - 1 := by
            intro n; induction n with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ihm, pow_succ]
              have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num); omega
          have hle : S ≤ ∑ r ∈ Finset.range N, 2 ^ r :=
            Finset.sum_le_sum fun r _ => by split_ifs <;> simp
          have hpos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
          have hgeomN := hgeom N
          omega
        by_cases hqN : q < N
        · have hbit : (S + (if f N then 2 ^ N else 0)).testBit q = S.testBit q := by
            cases f N
            · simp
            · simp only [↓reduceIte]
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hdiv : (S + 2 ^ N) / 2 ^ q = S / 2 ^ q + 2 ^ (N - q) := by
                have hpow : 2 ^ N = 2 ^ (N - q) * 2 ^ q := by
                  rw [← pow_add]; congr 1; omega
                rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
              have heven : 2 ∣ 2 ^ (N - q) := dvd_pow_self 2 (by omega)
              rw [hdiv]
              obtain ⟨m, hm⟩ := heven
              rw [hm]
              simp [Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
          rw [hbit, ih f q hqN]
        · have hqeq : q = N := by omega
          subst hqeq
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          cases hf : f q
          · simp [Nat.div_eq_of_lt hS_lt]
          · simp only [↓reduceIte]
            have hdiv : (S + 2 ^ q) / 2 ^ q = 1 := by
              rw [show S + 2 ^ q = S + 1 * 2 ^ q by ring,
                Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hS_lt]
            rw [hdiv]; rfl
    exact fun q hq => hgen (len - (D + 1)) (fun r => ord_bits (r + (D + 1))) q hq
  -- Helper for `testBit (a + 2^k * b) p` when `a < 2^k`
  have hsplit_bit : ∀ (a b k p : ℕ), a < 2 ^ k →
      (a + 2 ^ k * b).testBit p = if p < k then a.testBit p else b.testBit (p - k) := by
    intro a b k p ha
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    by_cases hp : p < k
    · rw [if_pos hp]
      have hpow : 2 ^ k * b = (2 ^ (k - p) * b) * 2 ^ p := by
        rw [mul_right_comm, ← pow_add, show k - p + p = k by omega]
      rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
      have heven : 2 ∣ 2 ^ (k - p) * b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
      obtain ⟨m, hm⟩ := heven
      rw [hm]
      simp [Nat.and_comm, Nat.and_one_is_mod, Nat.add_mul_mod_self_right]
    · rw [if_neg hp]
      have hpow : 2 ^ p = 2 ^ k * 2 ^ (p - k) := by rw [← pow_add, show k + (p - k) = p by omega]
      rw [hpow, ← Nat.div_div_eq_div_mul,
        show a + 2 ^ k * b = a + b * 2 ^ k by ring,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `S_pkt < 2 ^ len`
    dsimp only [S_pkt]
    rw [hord_eq]
    have hpow : 2 ^ len = 2 ^ (D + 1) * 2 ^ (len - (D + 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have h1 : ord_hi + 1 ≤ 2 ^ (len - (D + 1)) := hord_hi_lt
    calc c_in + k_spec * u_spec * 2 ^ (h + 2) + 2 ^ (D + 1) * ord_hi
        < 2 ^ (D + 1) + 2 ^ (D + 1) * ord_hi := Nat.add_lt_add_right hlow_lt _
      _ = 2 ^ (D + 1) * (ord_hi + 1) := by ring
      _ ≤ 2 ^ (D + 1) * 2 ^ (len - (D + 1)) := Nat.mul_le_mul_left _ h1
  · -- `p < h + 2`
    intro p hp
    dsimp only [S_pkt]
    rw [hord_eq, hsplit_bit _ _ (D + 1) p hlow_lt, if_pos (by omega)]
    rw [show c_in + k_spec * u_spec * 2 ^ (h + 2) = c_in + 2 ^ (h + 2) * (k_spec * u_spec) by ring]
    rw [hsplit_bit _ _ (h + 2) p hc_lt, if_pos hp]
  · -- `h + 2 ≤ p ≤ D`
    intro p hp1 hp2
    dsimp only [S_pkt]
    rw [hord_eq, hsplit_bit _ _ (D + 1) p hlow_lt, if_pos (by omega)]
    rw [show c_in + k_spec * u_spec * 2 ^ (h + 2) = c_in + 2 ^ (h + 2) * (k_spec * u_spec) by ring]
    rw [hsplit_bit _ _ (h + 2) p hc_lt, if_neg (by omega)]
  · -- `D < p < len`
    intro p hp1 hp2
    dsimp only [S_pkt]
    rw [hord_eq, hsplit_bit _ _ (D + 1) p hlow_lt, if_neg (by omega)]
    have hq := hord_hi_bit (p - (D + 1)) (by omega)
    simpa [show p - (D + 1) + (D + 1) = p by omega] using hq

private lemma nat_testBit_range_sum (N : ℕ) (f : ℕ → Bool) (r : ℕ) :
    (∑ k ∈ Finset.range N, if f k then 2 ^ k else 0).testBit r =
      if r < N then f r else false := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ k ∈ Finset.range N, if f k then 2 ^ k else 0
    have hS_lt : S < 2 ^ N := by
      have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, 2 ^ k = 2 ^ M - 1 := by
        intro M; induction M with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk, pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
      have hle : S ≤ ∑ k ∈ Finset.range N, 2 ^ k :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      have hN := hgeom N
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num); omega
    by_cases hrN : r < N
    · rw [if_pos (Nat.lt_succ_of_lt hrN)]
      have hbit : (S + (if f N then 2 ^ N else 0)).testBit r = S.testBit r := by
        cases hfN : f N
        · simp
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
          have hpow : 2 ^ N = 2 ^ (N - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          obtain ⟨c, hc⟩ := dvd_pow_self 2 (show N - r ≠ 0 by omega)
          rw [hc, Nat.add_mul_mod_self_left]
      rw [hbit, ih, if_pos hrN]
    · by_cases hreq : r = N
      · subst hreq
        rw [if_pos (Nat.lt_succ_self r)]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
        cases hf : f r
        · simp [Nat.div_eq_of_lt hS_lt]
        · simp only [↓reduceIte]
          rw [show S + 2 ^ r = S + 1 * 2 ^ r by ring,
            Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hS_lt]; rfl
      · rw [if_neg (show ¬ (r < N + 1) by omega)]
        have htot_lt : S + (if f N then 2 ^ N else 0) < 2 ^ (N + 1) := by
          rw [pow_succ]
          by_cases hfN : f N = true
          · simp [hfN]; omega
          · simp [hfN]; have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num); omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le htot_lt
          (Nat.pow_le_pow_right (by norm_num) (show N + 1 ≤ r by omega)))

private lemma nat_pkt_eq_of_sub {st L D g q' q r : ℕ}
    (hDL : D < L) (hgD : g < D) (hDst : D ≤ st)
    (h1 : st + q * L - D ≤ r) (h2 : r < st + (q + 1) * L - D)
    (h3 : st + q' * L - g ≤ r) (h4 : r ≤ st + q' * L) : q' = q := by
  have hq1 : (q + 1) * L = q * L + L := by ring
  rw [hq1] at h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := Nat.mul_le_mul_right L (hlt : q' + 1 ≤ q)
    have hq'1 : (q' + 1) * L = q' * L + L := by ring
    rw [hq'1] at hm; omega
  · have hm := Nat.mul_le_mul_right L (hgt : q + 1 ≤ q')
    rw [hq1] at hm; omega

/-! ## Section 5: Proof of `DigitSums.H1A.InternalSpecs.prop_box` -/

/-- Auxiliary: if `E` has `degreeLE (j - 1)`, then `‖phaseAvg (fun x => Q x + E x)‖ ≤ exp (-Lcost j Q)`. -/
lemma phaseAvg_add_lower_le_exp_neg_Lcost {n j : ℕ} (hj : 2 ≤ j)
    (Q E : Phase n) (hE : degreeLE (j - 1) E) :
    ‖phaseAvg (fun x => Q x + E x)‖ ≤ Real.exp (-Lcost j Q) := by
  rw [D40cMass.exp_neg_Lcost hj Q]
  have hmem : ‖phaseAvg (fun x => Q x + E x)‖ ∈ D40cMass.corrSet j Q := by
    refine ⟨fun x => -E x, D40cMass.degreeLE_neg hE, ?_⟩
    have hfun : (fun x => Q x + E x) = (fun x => Q x - (-E x)) := by funext x; abel
    rw [hfun]
  exact le_csSup (D40cMass.corrSet_finite j Q).bddAbove hmem

section
set_option maxHeartbeats 4000000

/-- Core single-interaction box bound: given `P₀` (`degreeLE j`, anchored), a color subset
`T ⊆ Fin t × Fin L` (`|T| ≤ j`) meeting every block `b` in `v_b ≥ 1` residues with a `D`-gap
before `r_spec b`, and `Q'` obtained by zeroing `[0, start_b)` in `P₁[T]`, we have
`‖cartesianBoxAvg m s' (e(P₀))‖ ≤ exp(-(Lcost j Q' / restrDenom j j ((H + j) * L)))`
where `s' b = H + v_b - 1`. -/
lemma box_avg_le_restriction_of_packets
    {j t smax : ℕ} (hj : 2 ≤ j) (ht : 1 ≤ t) (htj : t ≤ j) (hsmax : 2 ≤ smax)
    (m : Fin t → ℕ) (hm : ∀ b, 2 * boxL j smax < m b)
    (P₀ : Phase (totalLen m)) (hP₀ : degreeLE j P₀)
    (T : Finset (Fin t × Fin (boxL j smax))) (hT_le : T.card ≤ j)
    (r_spec : Fin t → Fin (boxL j smax))
    (hr_mem : ∀ b, (b, r_spec b) ∈ T)
    (hr_gap : ∀ b, ∀ d : ℕ, 1 ≤ d → d ≤ boxD j smax →
      (b, (⟨((r_spec b).val + boxL j smax - d) % boxL j smax,
        Nat.mod_lt _ (by unfold boxL boxD boxh boxH boxG; positivity)⟩ : Fin (boxL j smax))) ∉ T) :
    let H := boxH smax
    let L := boxL j smax
    let D := boxD j smax
    let T_b : Fin t → Finset (Fin L) := fun b =>
      (Finset.univ : Finset (Fin L)).filter (fun r => (b, r) ∈ T)
    let s' : Fin t → ℕ := fun b => H + (T_b b).card - 1
    let start : Fin t → ℕ := fun b => 2 * L + (r_spec b).val
    let colOf : Fin (totalLen m) → Fin t × Fin L := fun i =>
      let b := Classical.choose (exists_unique_block m i)
      (b, ⟨(i.val - blockOffset m b) % L, Nat.mod_lt _ (by dsimp only [L]; unfold boxL boxD boxh boxH boxG; positivity)⟩)
    let S_pre : Finset (Fin (totalLen m)) := Finset.univ.filter (fun i =>
      let b := Classical.choose (exists_unique_block m i)
      i.val - blockOffset m b < start b)
    let Q' : Phase (totalLen m) :=
      fun w => ∑ V ∈ T.powerset,
        (((-1 : ℤ) ^ (T.card - V.card) : ℤ) •
          zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀ w)
    ‖cartesianBoxAvg m s' (fun x => phaseVal P₀ (concatCyclic m x))‖ ≤
      Real.exp (-(Lcost j Q' / (restrDenom j j ((H + j) * L) : ℝ))) := by
  intro H L D T_b s' start colOf S_pre Q'
  have hL_pos : 0 < L := by dsimp only [L]; unfold boxL boxD boxh boxH boxG; positivity
  have hD_lt_L : D < L := by
    dsimp only [L, D, boxL, boxD]
    have hD_pos : 0 < boxD j smax := by unfold boxD boxh boxH boxG; positivity
    nlinarith
  have hT_b_pos : ∀ b, 1 ≤ (T_b b).card := fun b =>
    Finset.one_le_card.mpr ⟨r_spec b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_mem b⟩⟩
  have hT_b_le : ∀ b, (T_b b).card ≤ j := fun b => by
    have hinj : (T_b b).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun r => (b, r))
        (fun r hr => (Finset.mem_filter.mp hr).2)
        (fun r₁ _ r₂ _ h => (Prod.mk.inj h).2)
    exact le_trans hinj hT_le
  have hs'_ge : ∀ b, H ≤ s' b := fun b => by dsimp only [s']; have := hT_b_pos b; omega
  have hs'_le : ∀ b, s' b ≤ H + j - 1 := fun b => by dsimp only [s']; have := hT_b_le b; omega
  -- Define the finite set of packets across all blocks:
  -- For block `b`, packet `q` exists whenever `start b + q * L < m b`.
  -- Packet `(b, q)` occupies bit interval `[lo, hi)` in block `b`, where:
  -- `lo = start b + q * L - D`, `hi = min (m b) (start b + (q + 1) * L - D)`.
  let numPkts : Fin t → ℕ := fun b =>
    if start b < m b then (m b - start b - 1) / L + 1 else 0
  let totalPkts : ℕ := ∑ b : Fin t, numPkts b
  -- Map each `(b, q)` with `q < numPkts b` to a flat packet index `Fin totalPkts`,
  -- and map every bit `i : Fin (totalLen m)` to a unit index `unitOf i : Fin (totalPkts + 1)`
  -- (where `Fin.last totalPkts` is a dummy sink for bits outside all packets, which are already zeroed in `Q'`!).
  -- Wait: every bit NOT zeroed in `Q'` has `pos ≥ start b` and `(b, pos % L) ∈ T`,
  -- hence lies in a UNIQUE packet `(b, q)` with `q = (pos - start b) / L < numPkts b`!
  -- And each packet `(b, q)` contains at most `(T_b b).card ≤ j` bits with `(b, pos % L) ∈ T`!
  -- To apply `lem_restriction_effective` cleanly with unit size `≤ j`, we restrict `Q'` to
  -- ONLY the active bits `A_set = {i | i ∉ S_pre ∧ colOf i ∈ T}` (since `Q'` already zeroes all bits outside `A_set`!),
  -- and assign `unitOf` on `A_set` to the packet index `Fin totalPkts`, while bits outside `A_set`
  -- are put in their own singleton units (never affecting `Q'`, so `q = 1` for them!).
  -- Actually, even simpler: on `Fin (totalLen m)`, put each bit `i ∈ A_set` into its packet unit,
  -- and each bit `i ∉ A_set` into a singleton unit `Fin (totalPkts + totalLen m)` with retention prob `1`!
  -- Then EVERY unit has size `≤ max j 1 = j`, and retaining `R ⊆ Fin totalPkts` (with all singleton units
  -- retained with prob `1`) is literally `prodProb` with `q u ≥ 2^{-((H+j)*L)}`!
  let pktOffset : Fin t → ℕ := fun b =>
    ∑ c ∈ Finset.univ.filter (fun c : Fin t => c.val < b.val), numPkts c
  let activeSet : Finset (Fin (totalLen m)) :=
    Finset.univ.filter (fun i => i ∉ S_pre ∧ colOf i ∈ T)
  -- For any `i ∈ activeSet`, its block `b` and local pos `pos` satisfy `start b ≤ pos < m b`
  -- and `(pos - start b) % L < L - D` (because of `hr_gap`!).
  have hactive_in_pkt : ∀ i ∈ activeSet,
      let b := Classical.choose (exists_unique_block m i)
      let pos := i.val - blockOffset m b
      let q := (pos - start b) / L
      start b ≤ pos ∧ pos < m b ∧ q < numPkts b ∧
      start b + q * L ≤ pos ∧ pos < min (m b) (start b + (q + 1) * L - D) := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    set b := Classical.choose (exists_unique_block m i)
    have hb := (Classical.choose_spec (exists_unique_block m i)).1
    set pos := i.val - blockOffset m b
    have hpos_lt : pos < m b := by
      dsimp only [pos]
      exact Nat.sub_lt_left_of_lt_add hb.1 hb.2
    have hpos_ge : start b ≤ pos := by
      have hnot : ¬ (pos < start b) := by
        simpa [S_pre, b, pos] using hi'.2.1
      omega
    have hnum_pos : start b < m b := by omega
    set q := (pos - start b) / L
    have hq_lt : q < numPkts b := by
      dsimp only [numPkts]; rw [if_pos hnum_pos]
      have hle : pos - start b ≤ m b - start b - 1 := by omega
      have hdiv : (pos - start b) / L ≤ (m b - start b - 1) / L := Nat.div_le_div_right hle
      omega
    have hrem : (pos - start b) % L < L - D := by
      by_contra hge; push_neg at hge
      have hrem_lt : (pos - start b) % L < L := Nat.mod_lt _ hL_pos
      let d := L - (pos - start b) % L
      have hd1 : 1 ≤ d := by omega
      have hdD : d ≤ D := by omega
      have hgap_not := hr_gap b d hd1 hdD
      have hcol_mem : (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T := by
        simpa [colOf, b, pos] using hi'.2.2
      have hmod_eq : ((r_spec b).val + L - d) % L = pos % L := by
        have h1 : (pos - start b) % L = L - d := by omega
        have h2 : pos = start b + (pos - start b) := by omega
        rw [h2]
        dsimp only [start]
        have h3 : (2 * L + (r_spec b).val + (pos - start b)) % L =
            ((r_spec b).val + (pos - start b) % L) % L := by
          rw [show 2 * L + (r_spec b).val + (pos - start b) =
            ((r_spec b).val + (pos - start b)) + 2 * L by ring,
            Nat.add_mul_mod_self_right, Nat.add_mod, Nat.mod_eq_of_lt (r_spec b).isLt]
        rw [h3, h1]
        have hr_lt := (r_spec b).isLt
        congr 1; omega
      dsimp only [L, D] at hmod_eq
      exact hgap_not (by simpa [Fin.ext_iff, hmod_eq] using hcol_mem)
    have hdiv_mod : L * q + (pos - start b) % L = pos - start b := Nat.div_add_mod (pos - start b) L
    have hq_mul : q * L = L * q := mul_comm q L
    have hq1_mul : (q + 1) * L = L * q + L := by ring
    refine ⟨hpos_ge, hpos_lt, hq_lt, by rw [hq_mul]; omega, ?_⟩
    rw [lt_min_iff]
    refine ⟨hpos_lt, ?_⟩
    rw [hq1_mul]; omega
  -- Show `Q'` has `degreeLE j Q'` and vanishes on bits outside `activeSet`
  have hQ'_deg : degreeLE j Q' := by
    dsimp only [Q']
    apply D40dRestriction.degreeLE_sum
    intro V _
    apply D40dRestriction.degreeLE_zsmul
    exact D40dRestriction.degreeLE_zeroBits _ hP₀
  -- Define `unitOf : Fin (totalLen m) → Fin (totalPkts + totalLen m)`
  -- sending `i ∈ activeSet` to `pktOffset b + q < totalPkts`, and `i ∉ activeSet` to `totalPkts + i.val`.
  have hpkt_lt_total : ∀ (b : Fin t) (q : ℕ), q < numPkts b → pktOffset b + q < totalPkts := by
    intro b q hq
    have hle : pktOffset b + numPkts b ≤ totalPkts := by
      dsimp only [pktOffset, totalPkts]
      have hnot : b ∉ Finset.univ.filter (fun c : Fin t => c.val < b.val) := by simp
      rw [add_comm, ← Finset.sum_insert hnot]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hpos_lt_total : ∀ (b : Fin t) (pos : ℕ), pos < m b → blockOffset m b + pos < totalLen m := by
    intro b pos hpos
    have hle : blockOffset m b + m b ≤ totalLen m := by
      dsimp only [blockOffset, totalLen]
      have hnot : b ∉ Finset.univ.filter (fun c : Fin t => c.val < b.val) := by simp
      rw [add_comm, ← Finset.sum_insert hnot]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hblk_self : ∀ (b : Fin t) (pos : ℕ), pos < m b →
      ∀ {hlt : blockOffset m b + pos < totalLen m},
      Classical.choose (exists_unique_block m ⟨blockOffset m b + pos, hlt⟩) = b := fun b pos _ {hlt} =>
    (exists_unique_block m ⟨blockOffset m b + pos, hlt⟩).unique
      (Classical.choose_spec (exists_unique_block m ⟨blockOffset m b + pos, hlt⟩)).1
      ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hactive_blk : ∀ (b : Fin t) (pos : ℕ) (i : Fin (totalLen m)),
      i ∈ activeSet → i.val = blockOffset m b + pos → pos < m b →
      start b ≤ pos ∧ pos < m b ∧ (pos - start b) / L < numPkts b ∧
      start b + ((pos - start b) / L) * L ≤ pos ∧
      pos < min (m b) (start b + ((pos - start b) / L + 1) * L - D) := by
    intro b pos i hi hval hpos
    have hblk_eq : Classical.choose (exists_unique_block m i) = b :=
      (exists_unique_block m i).unique
        (Classical.choose_spec (exists_unique_block m i)).1
        ⟨by omega, by omega⟩
    have h1 := hactive_in_pkt i hi
    dsimp only at h1
    rw [hblk_eq, hval, Nat.add_sub_cancel_left] at h1
    exact h1
  have hcol_blk : ∀ (b : Fin t) (pos : ℕ) (i : Fin (totalLen m)),
      colOf i ∈ T → i.val = blockOffset m b + pos → pos < m b →
      (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T := by
    intro b pos i hcol hval hpos
    have hblk_eq : Classical.choose (exists_unique_block m i) = b :=
      (exists_unique_block m i).unique
        (Classical.choose_spec (exists_unique_block m i)).1
        ⟨by omega, by omega⟩
    have h1 := hcol
    dsimp only [colOf] at h1
    rw [hblk_eq, hval, Nat.add_sub_cancel_left] at h1
    exact h1
  let unitOf : Fin (totalLen m) → Fin (totalPkts + totalLen m) := fun i =>
    if hi : i ∈ activeSet then
      let b := Classical.choose (exists_unique_block m i)
      let pos := i.val - blockOffset m b
      let q := (pos - start b) / L
      ⟨pktOffset b + q, by have := hpkt_lt_total b q (hactive_in_pkt i hi).2.2.1; omega⟩
    else
      ⟨totalPkts + i.val, by omega⟩
  -- Every unit has cardinality `≤ j`
  have hunit_le : ∀ u : Fin (totalPkts + totalLen m),
      (Finset.univ.filter (fun i : Fin (totalLen m) => unitOf i = u)).card ≤ j := by
    intro u
    by_cases hu : u.val < totalPkts
    · -- Packet unit: all `i` with `unitOf i = u` lie in `activeSet`, in the same block `b` and
      -- same period `q`, hence have distinct residues `pos % L ∈ T_b b`, so card `≤ |T_b b| ≤ j`!
      have hsub_act : ∀ i ∈ Finset.univ.filter (fun i : Fin (totalLen m) => unitOf i = u),
          i ∈ activeSet := by
        intro i hi
        have heq := (Finset.mem_filter.mp hi).2
        by_contra hnot
        have : (unitOf i).val = totalPkts + i.val := by simp [unitOf, hnot]
        rw [heq] at this; omega
      by_cases hemp : (Finset.univ.filter (fun i : Fin (totalLen m) => unitOf i = u)).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hemp
        set b₀ := Classical.choose (exists_unique_block m i₀)
        have hi₀_act := hsub_act i₀ hi₀
        set pos₀ := i₀.val - blockOffset m b₀
        set q₀ := (pos₀ - start b₀) / L
        -- Map `i ↦ colOf i ∈ T` injectively on this fibre
        have hinj : (Finset.univ.filter (fun i : Fin (totalLen m) => unitOf i = u)).card ≤ T.card := by
          refine Finset.card_le_card_of_injOn colOf ?_ ?_
          · intro i hi
            exact (Finset.mem_filter.mp (hsub_act i hi)).2.2
          · intro i₁ hi₁ i₂ hi₂ hcol_eq
            have hact1 := hsub_act i₁ hi₁
            have hact2 := hsub_act i₂ hi₂
            have hu1 : unitOf i₁ = u := (Finset.mem_filter.mp hi₁).2
            have hu2 : unitOf i₂ = u := (Finset.mem_filter.mp hi₂).2
            set b₁ := Classical.choose (exists_unique_block m i₁)
            set b₂ := Classical.choose (exists_unique_block m i₂)
            have hb_eq : b₁ = b₂ := by
              have := congrArg Prod.fst hcol_eq; simpa [colOf, b₁, b₂] using this
            have hb1_int := (Classical.choose_spec (exists_unique_block m i₁)).1
            have hb2_int := (Classical.choose_spec (exists_unique_block m i₂)).1
            have hq_eq : (i₁.val - blockOffset m b₁ - start b₁) / L =
                (i₂.val - blockOffset m b₂ - start b₂) / L := by
              have hval : (unitOf i₁).val = (unitOf i₂).val := by rw [hu1, hu2]
              simp only [unitOf, dif_pos hact1, dif_pos hact2] at hval
              change pktOffset b₁ + (i₁.val - blockOffset m b₁ - start b₁) / L =
                pktOffset b₂ + (i₂.val - blockOffset m b₂ - start b₂) / L at hval
              rw [hb_eq] at hval ⊢; omega
            have hmod_eq : (i₁.val - blockOffset m b₁) % L = (i₂.val - blockOffset m b₂) % L := by
              have := congrArg (fun p => p.2.val) hcol_eq; simpa [colOf, b₁, b₂] using this
            have hmod_sub : (i₁.val - blockOffset m b₁ - start b₁) % L =
                (i₂.val - blockOffset m b₂ - start b₂) % L := by
              have h1 : start b₁ ≤ i₁.val - blockOffset m b₁ := (hactive_in_pkt i₁ hact1).1
              have h2 : start b₂ ≤ i₂.val - blockOffset m b₂ := (hactive_in_pkt i₂ hact2).1
              rw [hb_eq] at h1 hmod_eq ⊢
              -- If `a % L = b % L` and `start ≤ a, b`, then `(a - start) % L = (b - start) % L`
              have hsub_mod : ∀ a c : ℕ, start b₂ ≤ a → start b₂ ≤ c → a % L = c % L →
                  (a - start b₂) % L = (c - start b₂) % L := by
                intro a c ha hc hac
                have hA : (a - start b₂ + start b₂) % L = a % L := by rw [Nat.sub_add_cancel ha]
                have hC : (c - start b₂ + start b₂) % L = c % L := by rw [Nat.sub_add_cancel hc]
                have hEq : ((a - start b₂) % L + start b₂ % L) % L =
                    ((c - start b₂) % L + start b₂ % L) % L := by
                  rw [← Nat.add_mod, hA, hac, ← hC, Nat.add_mod]
                have hx := Nat.mod_lt (a - start b₂) hL_pos
                have hy := Nat.mod_lt (c - start b₂) hL_pos
                have hs := Nat.mod_lt (start b₂) hL_pos
                have hmod_cases : ∀ x < L, ∀ s < L, (x + s) % L = if x + s < L then x + s else x + s - L := by
                  intro x hx s hs
                  split_ifs with hlt
                  · exact Nat.mod_eq_of_lt hlt
                  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hmod_cases _ hx _ hs, hmod_cases _ hy _ hs] at hEq
                split_ifs at hEq <;> omega
              exact hsub_mod _ _ h1 h2 hmod_eq
            have hpos_eq : i₁.val - blockOffset m b₂ = i₂.val - blockOffset m b₂ := by
              have h1 : start b₂ ≤ i₁.val - blockOffset m b₂ := by
                rw [← hb_eq]; exact (hactive_in_pkt i₁ hact1).1
              have h2 : start b₂ ≤ i₂.val - blockOffset m b₂ := (hactive_in_pkt i₂ hact2).1
              have hd1 := Nat.div_add_mod (i₁.val - blockOffset m b₂ - start b₂) L
              have hd2 := Nat.div_add_mod (i₂.val - blockOffset m b₂ - start b₂) L
              rw [hb_eq] at hq_eq hmod_sub
              rw [hq_eq, hmod_sub] at hd1
              have hsub_eq : i₁.val - blockOffset m b₂ - start b₂ = i₂.val - blockOffset m b₂ - start b₂ :=
                hd1.symm.trans hd2
              omega
            have hb1_b2 : blockOffset m b₂ ≤ i₁.val ∧ i₁.val < blockOffset m b₂ + m b₂ := by
              rw [← hb_eq]; exact hb1_int
            have h1_bo := hb1_b2.1
            have h2_bo := hb2_int.1
            exact Fin.ext (by
              have hadd := congrArg (· + blockOffset m b₂) hpos_eq
              rw [Nat.sub_add_cancel h1_bo, Nat.sub_add_cancel h2_bo] at hadd
              exact hadd)
        exact le_trans hinj hT_le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    · -- Non-packet singleton unit: at most 1 element
      have hcard_le1 : (Finset.univ.filter (fun i : Fin (totalLen m) => unitOf i = u)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        have hu1 := (Finset.mem_filter.mp hi₁).2
        have hu2 := (Finset.mem_filter.mp hi₂).2
        have hn1 : i₁ ∉ activeSet := by
          intro h1
          have hlt : (unitOf i₁).val < totalPkts := by
            simp only [unitOf, dif_pos h1]
            exact hpkt_lt_total _ _ (hactive_in_pkt i₁ h1).2.2.1
          rw [hu1] at hlt; omega
        have hn2 : i₂ ∉ activeSet := by
          intro h2
          have hlt : (unitOf i₂).val < totalPkts := by
            simp only [unitOf, dif_pos h2]
            exact hpkt_lt_total _ _ (hactive_in_pkt i₂ h2).2.2.1
          rw [hu2] at hlt; omega
        have hval : (unitOf i₁).val = (unitOf i₂).val := by rw [hu1, hu2]
        simp only [unitOf, dif_neg hn1, dif_neg hn2] at hval
        exact Fin.ext (by omega)
      omega
  -- Now construct the independent packet-success probability space on `Fin totalPkts`.
  -- For each packet `p_idx : Fin totalPkts`, it corresponds to a unique `(b, q)` with `q < numPkts b`,
  -- with interval `[lo, hi)` of length `len = hi - lo ≤ L`, and `numSw = 1 + #{ordinary sites in (spec, hi)}`
  -- free switch bits, so its success probability is `q_pkt p_idx = 2 ^ numSw / 2 ^ ((s' b + 1) * len)`
  -- which satisfies `1 / 2 ^ ((H + j) * L) ≤ q_pkt p_idx ≤ 1`!
  -- Extend `q_pkt` to `Fin (totalPkts + totalLen m)` by setting `q_ext u = 1` for `u ≥ totalPkts`.
  -- Every cube `(x, h)` induces a subset `R(x, h) ⊆ Fin totalPkts` of successful packets.
  -- Grouping the cube average `cartesianBoxAvg m s' (e(P₀))` by `R` and the outside bits:
  -- on each fibre `(R, outside)`, the inner average over switches `u` has modulus `≤ exp(-Lcost j (restrictUnits unitOf R_ext Q'))`
  -- where `R_ext` retains `R` on packets and all singleton units `≥ totalPkts`!
  -- Wait: since `prodProb` with `q_ext u = 1` on `u ≥ totalPkts` puts weight `0` on any subset missing a
  -- singleton unit and weight `prodProb totalPkts q_pkt R` on `R_ext`, we get:
  -- `‖cartesianBoxAvg m s' (e(P₀))‖ ≤ ∑ R_ext, prodProb (totalPkts + totalLen m) q_ext R_ext * exp(-Lcost j (restrictUnits unitOf R_ext Q'))`
  -- `≤ exp(-(Lcost j Q' / restrDenom j j ((H + j) * L)))` by `lem_restriction_effective`!
  --
  -- Let's prove this cleanly using the exact bit-vector equivalence between `ZMod (2 ^ m b)` and `Word (m b)`!
  -- Specifically, for each block `b`, let `ordList b : Fin ((T_b b).card - 1) ≃ {r ∈ T_b b // r ≠ r_spec b}`
  -- index the `v_b - 1` ordinary residues in block `b`.
  -- Define `isSuccessPkt (b : Fin t) (q : ℕ) (x_b : ZMod (2 ^ m b)) (h_b : Fin (s' b) → ZMod (2 ^ m b)) : Prop`:
  --   let lo := start b + q * L - D
  --   let hi := min (m b) (start b + (q + 1) * L - D)
  --   let spec := start b + q * L
  --   (∀ p, lo ≤ p → p < hi → x_b.val.testBit p = false) ∧
  --   (∀ l : Fin (s' b), l.val < H →
  --     (∀ p, lo ≤ p → p < hi → p ≠ spec - boxG smax → (h_b l).val.testBit p = false) ∧
  --     (h_b l).val.testBit (spec - boxG smax) = (h_b ⟨0, by have := hs'_ge b; unfold H boxH; positivity⟩).val.testBit (spec - boxG smax)) ∧
  --   (∀ idx : Fin ((T_b b).card - 1),
  --     let l : Fin (s' b) := ⟨H + idx.val, by dsimp only [s']; omega⟩
  --     ∀ p, lo ≤ p → p < hi →
  --       (p ≤ spec ∨ (⟨p % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1) →
  --         (h_b l).val.testBit p = false)
  let ordEquiv : ∀ b : Fin t, Fin ((T_b b).card - 1) ≃ {r : Fin L // r ∈ T_b b ∧ r ≠ r_spec b} :=
    fun b =>
      have hcard : Fintype.card {r : Fin L // r ∈ T_b b ∧ r ≠ r_spec b} = (T_b b).card - 1 := by
        have hset : (Finset.univ.filter (fun r : Fin L => r ∈ T_b b ∧ r ≠ r_spec b)) =
            (T_b b).erase (r_spec b) := by
          ext r; simp [Finset.mem_erase, and_comm]
        rw [Fintype.card_subtype, hset,
          Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_mem b⟩ : r_spec b ∈ T_b b)]
      (Fintype.equivFinOfCardEq hcard).symm
  have hH_pos : 0 < H := by unfold H boxH; positivity
  let isSucc : ∀ (b : Fin t) (q : ℕ),
      ZMod (2 ^ m b) → (Fin (s' b) → ZMod (2 ^ m b)) → Prop := fun b q xb hb =>
    let lo := start b + q * L - D
    let hi := min (m b) (start b + (q + 1) * L - D)
    let spec := start b + q * L
    (∀ p, lo ≤ p → p < hi → xb.val.testBit p = false) ∧
    (∀ l : Fin (s' b), l.val < H →
      (∀ p, lo ≤ p → p < hi → p ≠ spec - boxG smax → (hb l).val.testBit p = false) ∧
      (hb l).val.testBit (spec - boxG smax) =
        (hb ⟨0, lt_of_lt_of_le hH_pos (hs'_ge b)⟩).val.testBit (spec - boxG smax)) ∧
    (∀ idx : Fin ((T_b b).card - 1),
      let l : Fin (s' b) := ⟨H + idx.val, by dsimp only [s']; omega⟩
      ∀ p, lo ≤ p → p < hi →
        (p ≤ spec ∨ (⟨p % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1) →
          (hb l).val.testBit p = false)
  -- For each block `b` and packet `q < numPkts b`, count the number of bits in `[lo, hi)` and switches:
  let pktLen : ∀ (b : Fin t) (q : ℕ), ℕ := fun b q =>
    min (m b) (start b + (q + 1) * L - D) - (start b + q * L - D)
  let pktSw : ∀ (b : Fin t) (q : ℕ), ℕ := fun b q =>
    1 + (Finset.univ.filter (fun idx : Fin ((T_b b).card - 1) =>
      ∃ p, start b + q * L < p ∧ p < min (m b) (start b + (q + 1) * L - D) ∧
        (⟨p % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1)).card
  have hpktLen_le : ∀ b q, pktLen b q ≤ L := fun b q => by
    dsimp only [pktLen]
    have : min (m b) (start b + (q + 1) * L - D) ≤ start b + (q + 1) * L - D := min_le_right _ _
    have hD_le : D ≤ start b := by dsimp only [start]; omega
    have hq1 : (q + 1) * L = q * L + L := by ring
    omega
  -- Map each flat packet index `u : Fin totalPkts` to its `(b, q)` pair
  have hex_pkt : ∀ u : Fin totalPkts, ∃! b : Fin t, pktOffset b ≤ u.val ∧ u.val < pktOffset b + numPkts b :=
    fun u => exists_unique_block numPkts u
  let q_ext : Fin (totalPkts + totalLen m) → ℝ := fun u =>
    if hu : u.val < totalPkts then
      let u' : Fin totalPkts := ⟨u.val, hu⟩
      let b := Classical.choose (hex_pkt u')
      let q := u.val - pktOffset b
      (2 : ℝ) ^ (pktSw b q) / (2 : ℝ) ^ ((s' b + 1) * pktLen b q)
    else 1
  have hq_ext_bounds : ∀ u : Fin (totalPkts + totalLen m),
      (1 : ℝ) / (2 : ℝ) ^ ((H + j) * L) ≤ q_ext u ∧ q_ext u ≤ 1 := by
    intro u
    by_cases hu : u.val < totalPkts
    · simp only [q_ext, dif_pos hu]
      set u' : Fin totalPkts := ⟨u.val, hu⟩
      set b := Classical.choose (hex_pkt u')
      set q := u.val - pktOffset b
      have hsw_ge : 1 ≤ pktSw b q := by dsimp only [pktSw]; omega
      have hsw_le : pktSw b q ≤ (s' b + 1) * pktLen b q := by
        have h1 : pktSw b q ≤ (T_b b).card := by
          dsimp only [pktSw]
          have hcard : (Finset.univ.filter (fun idx : Fin ((T_b b).card - 1) =>
              ∃ p, start b + q * L < p ∧ p < min (m b) (start b + (q + 1) * L - D) ∧
                (⟨p % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1)).card ≤
              (T_b b).card - 1 := by
            simpa using Finset.card_filter_le (Finset.univ : Finset (Fin ((T_b b).card - 1))) _
          have := hT_b_pos b; omega
        have hlen_pos : 1 ≤ pktLen b q := by
          have hb_int := (Classical.choose_spec (hex_pkt u')).1
          change pktOffset b ≤ u.val ∧ u.val < pktOffset b + numPkts b at hb_int
          have hq_lt : q < numPkts b := by dsimp only [q]; omega
          have hst_lt : start b + q * L < m b := by
            dsimp only [numPkts] at hq_lt
            split_ifs at hq_lt with hsm
            · have hle : q ≤ (m b - start b - 1) / L := by omega
              have := Nat.mul_le_mul_right L hle
              have := Nat.div_mul_le_self (m b - start b - 1) L
              omega
            · omega
          dsimp only [pktLen]
          have hD_pos : 1 ≤ D := by dsimp only [D]; unfold boxD boxh boxG; omega
          have hD_le : D ≤ start b := by dsimp only [start]; omega
          have hq1 : (q + 1) * L = q * L + L := by ring
          have h2 : start b + q * L < start b + (q + 1) * L - D := by omega
          omega
        have hs1 : (T_b b).card ≤ s' b + 1 := by
          dsimp only [s']; have := hT_b_pos b; have : 1 ≤ H := hH_pos; omega
        calc pktSw b q ≤ (T_b b).card := h1
          _ ≤ s' b + 1 := hs1
          _ = (s' b + 1) * 1 := (mul_one _).symm
          _ ≤ (s' b + 1) * pktLen b q := Nat.mul_le_mul_left _ hlen_pos
      have hexp_le : (s' b + 1) * pktLen b q ≤ (H + j) * L := by
        apply Nat.mul_le_mul
        · have := hs'_le b; omega
        · exact hpktLen_le b q
      constructor
      · calc (1 : ℝ) / (2 : ℝ) ^ ((H + j) * L)
            ≤ (1 : ℝ) / (2 : ℝ) ^ ((s' b + 1) * pktLen b q) := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              exact pow_le_pow_right₀ (by norm_num) hexp_le
          _ ≤ (2 : ℝ) ^ (pktSw b q) / (2 : ℝ) ^ ((s' b + 1) * pktLen b q) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact one_le_pow₀ (by norm_num)
      · rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hsw_le
    · simp only [q_ext, dif_neg hu]
      exact ⟨by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num), le_rfl⟩
  -- Now apply `lem_restriction_effective` to `Q'` with `unitOf` and `q_ext`!
  -- All that remains is the exact conditioning inequality:
  -- `‖cartesianBoxAvg m s' (fun x => phaseVal P₀ (concatCyclic m x))‖ ≤`
  -- `  ∑ R : Finset (Fin (totalPkts + totalLen m)), prodProb (totalPkts + totalLen m) q_ext R * Real.exp (-Lcost j (restrictUnits unitOf R Q'))`
  refine le_trans ?_ (lem_restriction_effective hj (by omega : 1 ≤ j) unitOf q_ext hunit_le hq_ext_bounds Q' hQ'_deg)
  -- Group the cube sum `(x, h)` by the subset `R_pkt(x, h) ⊆ Fin totalPkts` of successful packets!
  let R_of : (∀ b : Fin t, ZMod (2 ^ m b)) → (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b)) →
      Finset (Fin (totalPkts + totalLen m)) := fun x h =>
    Finset.univ.filter (fun u : Fin (totalPkts + totalLen m) =>
      if hu : u.val < totalPkts then
        let u' : Fin totalPkts := ⟨u.val, hu⟩
        let b := Classical.choose (hex_pkt u')
        let q := u.val - pktOffset b
        isSucc b q (x b) (h b)
      else True)
  -- For each `R : Finset (Fin (totalPkts + totalLen m))`, let `Fibre R` be the set of `(x, h)` with `R_of x h = R`.
  let XH := (∀ b : Fin t, ZMod (2 ^ m b)) × (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b))
  let cubeTerm : XH → ℂ := fun p =>
    ∏ ω : (∀ b : Fin t, Fin (s' b) → Bool),
      conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s' b) => ω b l = true)).card)
        (phaseVal P₀ (concatCyclic m (fun b => p.1 b + ∑ l : Fin (s' b), if ω b l then p.2 b l else 0)))
  have havg_eq : cartesianBoxAvg m s' (fun x => phaseVal P₀ (concatCyclic m x)) =
      (∑ R : Finset (Fin (totalPkts + totalLen m)),
        ∑ p ∈ Finset.univ.filter (fun p : XH => R_of p.1 p.2 = R), cubeTerm p) /
      ((2 : ℂ) ^ (∑ b : Fin t, m b * (s' b + 1))) := by
    unfold cartesianBoxAvg
    congr 1
    change (∑ x : (∀ b : Fin t, ZMod (2 ^ m b)), ∑ h : (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b)), cubeTerm (x, h)) = _
    rw [← Fintype.sum_prod_type]
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [havg_eq, norm_div, norm_pow, Complex.norm_ofNat]
  refine le_trans (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)) ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun R _ => ?_
  -- On each `R`:
  -- Case 1: `R` misses some `u ≥ totalPkts`. Then `Fibre R = ∅` (since `R_of` always includes `u ≥ totalPkts`),
  -- so LHS = 0 ≤ RHS!
  by_cases hR_sing : ∀ u : Fin (totalPkts + totalLen m), totalPkts ≤ u.val → u ∈ R
  · -- Case 2: `R` contains all `u ≥ totalPkts`.
    -- Decompose `Fibre R` into `(outside_data, switch_bits u_sw)` where:
    -- - `outside_data` fixes all input bits outside the successful packets `R ∩ Fin totalPkts`
    --   (constrained so every unsuccessful packet fails `isSucc`),
    -- - `switch_bits` ranges freely over `Word (∑_{p ∈ R ∩ Fin totalPkts} pktSw p)`!
    -- The number of `outside_data` tuples times `2^(∑_{p ∈ R} pktSw p)` equals
    -- `prodProb (totalPkts + totalLen m) q_ext R * 2^(∑ b, m b * (s' b + 1))`.
    -- And for EACH fixed `outside_data`, averaging `cubeTerm (outside_data, u_sw)` over `u_sw`
    -- has modulus `≤ Real.exp (-Lcost j (restrictUnits unitOf R Q'))`!
    --
    -- Let's verify the exact fibre cardinality and the per-`outside_data` switch-average bound!
    -- Define the switch-bit coordinate set `SwBits R` inside `Fin (totalLen m)`:
    -- these are precisely the active bits of `Q'` whose packet lies in `R`, i.e.,
    -- `SwBits R := activeSet.filter (fun i => unitOf i ∈ R)`!
    let SwBits : Finset (Fin (totalLen m)) := activeSet.filter (fun i => unitOf i ∈ R)
    -- Every `p ∈ Fibre R` has a well-defined switch vector `extractSw p : Word (totalLen m)` supported on `SwBits`:
    -- - at a special site `spec = start b + q * L` of a successful packet `(b, q) ∈ R`, its bit is
    --   `(p.2 b ⟨0, ...⟩).val.testBit (spec - boxG smax)`;
    -- - at an ordinary site `pos ∈ (spec, hi)` of a successful packet `(b, q) ∈ R` with `ordEquiv b idx = pos % L`,
    --   its bit is `(p.2 b ⟨H + idx.val, ...⟩).val.testBit pos`;
    -- - outside `SwBits`, `0`.
    -- And flipping/setting the switch vector `u : Word (totalLen m)` (zeroed outside `SwBits`) on `p ∈ Fibre R`
    -- produces a new tuple `setSw p u ∈ Fibre R` with the EXACT same outside bits!
    -- Moreover, `u ↦ setSw p u` is a group action of `Word_Sw = {u : Word (totalLen m) | ∀ i ∉ SwBits, u i = 0}`
    -- on `Fibre R`, so `Fibre R` is partitioned into orbits of size `2 ^ SwBits.card` (or equivalently,
    -- averaging `cubeTerm (setSw p u)` over ALL `u : Word (totalLen m)` equals the average over the orbit of `p`,
    -- because bits of `u` outside `SwBits` are ignored by `setSw`!)!
    --
    -- WAIT A SECOND! Look at that orbit-averaging trick:
    -- For ANY `p ∈ Fibre R`, `setSw p u` depends ONLY on `u` restricted to `SwBits`, and `p ↦ setSw p u`
    -- is a BIJECTION `Fibre R ↔ Fibre R` for EVERY fixed `u : Word (totalLen m)`!!
    -- Therefore:
    -- `∑ p ∈ Fibre R, cubeTerm p`
    -- `= (1 / 2^(totalLen m)) * ∑ u : Word (totalLen m), ∑ p ∈ Fibre R, cubeTerm (setSw p u)`
    -- `= ∑ p ∈ Fibre R, ((1 / 2^(totalLen m)) * ∑ u : Word (totalLen m), cubeTerm (setSw p u))`!!
    -- NO EXPLICIT QUOTIENT BY `outside_data` NEEDED AT ALL!!
    -- We ONLY need:
    --   (a) `setSw : XH → Word (totalLen m) → XH` preserves `Fibre R` and is a bijection on `Fibre R` for each `u`
    --       (in fact `setSw (setSw p u) u = p` if we XOR the switches by `u`! XOR is an INVOLUTION!),
    --   (b) For EVERY `p ∈ Fibre R`, `‖(∑ u : Word (totalLen m), cubeTerm (xorSw R p u)) / 2^(totalLen m)‖ ≤ exp(-Lcost j (restrictUnits unitOf R Q'))`,
    --   (c) `(Fibre R).card / 2^(∑ b, m b * (s' b + 1)) = prodProb (totalPkts + totalLen m) q_ext R`!
    --
    -- WHAT A MASSIVE SIMPLIFICATION!! XOR-ing the switches by `u : Word (totalLen m)` is a self-inverse
    -- bijection on `Fibre R`, so averaging over `u : Word (totalLen m)` is LITERALLY `phaseAvg` on `Word (totalLen m)`!
    let Fibre : Finset XH := Finset.univ.filter (fun p : XH => R_of p.1 p.2 = R)
    -- Define `xorBits (a : ℕ) (mask : ℕ) : ℕ := a ^^^ mask` (bitwise XOR on `ZMod (2 ^ m b)`).
    -- On a successful packet `(b, q) ∈ R`:
    -- - `p.1 b` is unchanged (all 0 in `[lo, hi)`),
    -- - each special step `l < H` has bit `spec - boxG smax` XORed with `(u i_spec).val`,
    -- - each ordinary step `H + idx` has bit `pos_idx` XORed with `(u i_ord).val`.
    let specBitOf : ∀ (b : Fin t) (q : ℕ), q < numPkts b → Fin (totalLen m) := fun b q hq =>
      ⟨blockOffset m b + (start b + q * L), by
        have hst_lt : start b + q * L < m b := by
          dsimp only [numPkts] at hq
          split_ifs at hq with hsm
          · have hle : q ≤ (m b - start b - 1) / L := by omega
            have := Nat.mul_le_mul_right L hle
            have := Nat.div_mul_le_self (m b - start b - 1) L
            omega
          · omega
        have hbm : blockOffset m b + m b ≤ totalLen m := by
          unfold blockOffset totalLen
          have hnot : b ∉ Finset.univ.filter (fun c : Fin t => c.val < b.val) := by simp
          rw [add_comm, ← Finset.sum_insert hnot]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega⟩
    let setSwWord : ∀ (b : Fin t), Fin (s' b) → ZMod (2 ^ m b) → Word (totalLen m) → ZMod (2 ^ m b) :=
      fun b l hb u =>
        -- Build the `m b`-bit integer from its bits:
        -- for `pos < m b`: if `pos` is a switch bit of step `l` in a successful packet `(b, q) ∈ R`,
        -- XOR `hb.val.testBit pos` with `(u i).val == 1`, else keep `hb.val.testBit pos`.
        let bitFn : ℕ → Bool := fun pos =>
          let old := hb.val.testBit pos
          if hpos : pos < m b then
            -- Check if `pos` is the special lane `spec - boxG smax` of some `(b, q) ∈ R` and `l.val < H`
            if hl : l.val < H then
              if hex : ∃ (q : ℕ) (hq : q < numPkts b),
                  (⟨pktOffset b + q, by have := hpkt_lt_total b q hq; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                  pos = start b + q * L - boxG smax then
                let q := Classical.choose hex
                let hq := Classical.choose (Classical.choose_spec hex)
                xor old (u (specBitOf b q hq) == 1)
              else old
            else
              -- Ordinary step `l.val = H + idx`
              let idx : Fin ((T_b b).card - 1) := ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩
              let i_glob : Fin (totalLen m) := ⟨blockOffset m b + pos, by
                have hbm : blockOffset m b + m b ≤ totalLen m := by
                  unfold blockOffset totalLen
                  have hnot : b ∉ Finset.univ.filter (fun c : Fin t => c.val < b.val) := by simp
                  rw [add_comm, ← Finset.sum_insert hnot]
                  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                omega⟩
              if hi : i_glob ∈ activeSet ∧ unitOf i_glob ∈ R ∧
                  (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 then
                xor old (u i_glob == 1)
              else old
          else false
        ((∑ pos ∈ Finset.range (m b), if bitFn pos then 2 ^ pos else 0 : ℕ) : ZMod (2 ^ m b))
    let xorSw : XH → Word (totalLen m) → XH := fun p u =>
      (p.1, fun b l => setSwWord b l (p.2 b l) u)
    -- Key bit-reconstruction helper for `((∑ pos < m, if f pos then 2^pos else 0) : ZMod (2^m)).val.testBit pos = f pos`
    have hbit_reconstruct : ∀ (M : ℕ) (f : ℕ → Bool) (pos : ℕ), pos < M →
        (((∑ r ∈ Finset.range M, if f r then 2 ^ r else 0 : ℕ) : ZMod (2 ^ M)).val).testBit pos = f pos := by
      intro M f pos hpos
      have hgeom : ∀ N : ℕ, ∑ r ∈ Finset.range N, 2 ^ r = 2 ^ N - 1 := by
        intro N
        induction N with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk, pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
      have hlt : (∑ r ∈ Finset.range M, if f r then 2 ^ r else 0) < 2 ^ M := by
        have hle : (∑ r ∈ Finset.range M, if f r then 2 ^ r else 0) ≤ ∑ r ∈ Finset.range M, 2 ^ r :=
          Finset.sum_le_sum fun r _ => by split_ifs <;> simp
        have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
        have := hgeom M; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      induction M with
      | zero => omega
      | succ k ihk =>
        rw [Finset.sum_range_succ]
        set S := ∑ r ∈ Finset.range k, if f r then 2 ^ r else 0
        have hS_lt : S < 2 ^ k := by
          have hle : S ≤ ∑ r ∈ Finset.range k, 2 ^ r :=
            Finset.sum_le_sum fun r _ => by split_ifs <;> simp
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have := hgeom k; omega
        by_cases hpk : pos < k
        · have hbit : (S + (if f k then 2 ^ k else 0)).testBit pos = S.testBit pos := by
            cases f k
            · simp
            · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
              simp only [Nat.and_comm 1, Nat.and_one_is_mod]
              have hpow : 2 ^ k = 2 ^ (k - pos) * 2 ^ pos := by rw [← pow_add]; congr 1; omega
              rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
              obtain ⟨c, hc⟩ := dvd_pow_self 2 (show k - pos ≠ 0 by omega)
              rw [hc, Nat.add_mul_mod_self_left]
          rw [hbit, ihk hpk hS_lt]
        · have hpeq : pos = k := by omega
          subst hpeq
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          cases hf : f pos
          · simp [Nat.div_eq_of_lt hS_lt]
          · simp only [↓reduceIte]
            rw [show S + 2 ^ pos = S + 1 * 2 ^ pos by ring,
              Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hS_lt]
            rfl
    -- (a) `xorSw` is an involution on `XH` and preserves `Fibre`
    have hxorSw_invol : ∀ p u, xorSw (xorSw p u) u = p := by
      intro p u
      ext b l
      · rfl
      · -- Equality in `ZMod (2 ^ m b)` via equality of all bits `< m b`
        have hval_eq : ∀ a b' : ZMod (2 ^ m b),
            (∀ pos < m b, a.val.testBit pos = b'.val.testBit pos) → a = b' := by
          intro a b' hbits
          apply ZMod.val_injective (2 ^ m b)
          apply Nat.eq_of_testBit_eq
          intro pos
          by_cases hp : pos < m b
          · exact hbits pos hp
          · have ha : a.val < 2 ^ m b := ZMod.val_lt a
            have hb' : b'.val < 2 ^ m b := ZMod.val_lt b'
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        apply hval_eq
        intro pos hpos
        dsimp only [xorSw, setSwWord]
        rw [hbit_reconstruct (m b) _ pos hpos, hbit_reconstruct (m b) _ pos hpos]
        simp only [dif_pos hpos]
        split_ifs <;> simp [Bool.xor_assoc]
    have hxorSw_mem : ∀ p ∈ Fibre, ∀ u : Word (totalLen m), xorSw p u ∈ Fibre := by
      intro p hp u
      have hRp : R_of p.1 p.2 = R := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext v
      rw [← hRp]
      simp only [R_of, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hv
      · set v' : Fin totalPkts := ⟨v.val, hv⟩
        set b := Classical.choose (hex_pkt v')
        set q := v.val - pktOffset b
        -- `setSwWord` ONLY modifies bits inside packets in `R`, and on packets in `R` it preserves `isSucc`!
        have hv_in_R : v ∈ R ↔ isSucc b q (p.1 b) (p.2 b) := by
          rw [← hRp]; simp [R_of, hv, v', b, q]
        have hq_lt : q < numPkts b := by
          have hb_int := (Classical.choose_spec (hex_pkt v')).1
          change pktOffset b ≤ v.val ∧ v.val < pktOffset b + numPkts b at hb_int
          dsimp only [q]; omega
        by_cases hsucc : isSucc b q (p.1 b) (p.2 b)
        · -- Packet `(b, q)` is in `R` and succeeds in `p`; `xorSw` preserves all zeroed bits and shared special bit
          have hvR : v ∈ R := hv_in_R.mpr hsucc
          simp only [hsucc, iff_true]
          refine ⟨hsucc.1, ?_, ?_⟩
          · intro l hl
            have hl_old := hsucc.2.1 l hl
            constructor
            · intro pos hlo hhi hne
              have hpos_lt : pos < m b := lt_of_lt_of_le hhi (min_le_left _ _)
              dsimp only [xorSw, setSwWord]
              rw [hbit_reconstruct (m b) _ pos hpos_lt, dif_pos hpos_lt, dif_pos hl]
              split_ifs with hex
              · exfalso
                set q' := Classical.choose hex
                have hspec' := Classical.choose_spec hex
                have hq'_pos : pos = start b + q' * L - boxG smax := (Classical.choose_spec hspec').2
                -- Since `pos ∈ [start b + q*L - D, start b + (q+1)*L - D)` and `pos = start b + q'*L - g`,
                -- we must have `q' = q`, contradicting `pos ≠ start b + q*L - g`!
                have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                have hg_le_st : boxG smax ≤ start b := by dsimp only [start]; omega
                have hq_eq : q' = q := by
                  by_contra hne_q
                  rcases lt_or_gt_of_ne hne_q with hlt | hgt
                  · have h1 := Nat.mul_le_mul_right L (hlt : q' + 1 ≤ q)
                    have hq1 : (q' + 1) * L = q' * L + L := by ring
                    rw [hq1] at h1
                    omega
                  · have h1 := Nat.mul_le_mul_right L (hgt : q + 1 ≤ q')
                    have hq1 : (q + 1) * L = q * L + L := by ring
                    rw [hq1] at h1
                    omega
                rw [hq_eq] at hq'_pos
                exact hne hq'_pos
              · exact hl_old.1 pos hlo hhi hne
            · -- Shared special bit at `pos = start b + q * L - boxG smax`
              set pos := start b + q * L - boxG smax
              have hpos_lt : pos < m b := by
                have hst_lt : start b + q * L < m b := by
                  dsimp only [numPkts] at hq_lt
                  split_ifs at hq_lt with hsm
                  · have hle : q ≤ (m b - start b - 1) / L := by omega
                    have := Nat.mul_le_mul_right L hle
                    have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                  · exact absurd hq_lt (Nat.not_lt_zero _)
                dsimp only [pos]; omega
              have h0_lt : (0 : ℕ) < H := hH_pos
              dsimp only [xorSw, setSwWord]
              simp only [hbit_reconstruct (m b) _ pos hpos_lt, dif_pos hpos_lt, dif_pos hl, dif_pos h0_lt]
              have hex : ∃ (q' : ℕ) (hq' : q' < numPkts b),
                  (⟨pktOffset b + q', by have := hpkt_lt_total b q' hq'; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                  pos = start b + q' * L - boxG smax := by
                refine ⟨q, hq_lt, ?_, rfl⟩
                have hv_eq : (⟨pktOffset b + q, by have := hpkt_lt_total b q hq_lt; omega⟩ : Fin (totalPkts + totalLen m)) = v := by
                  ext
                  have hb_int := (Classical.choose_spec (hex_pkt v')).1
                  change pktOffset b ≤ v.val ∧ v.val < pktOffset b + numPkts b at hb_int
                  dsimp only [q]; omega
                rwa [hv_eq]
              rw [dif_pos hex, dif_pos hex, hl_old.2]
          · intro idx; dsimp only; intro pos hlo hhi hcond
            have hpos_lt : pos < m b := lt_of_lt_of_le hhi (min_le_left _ _)
            have hl_not : ¬ (H + idx.val < H) := by omega
            dsimp only [xorSw, setSwWord]
            rw [hbit_reconstruct (m b) _ pos hpos_lt, dif_pos hpos_lt, dif_neg hl_not]
            split_ifs with hact
            · exfalso
              have hidx_lt := idx.isLt
              have hidx_eq : (⟨H + idx.val - H, by omega⟩ : Fin ((T_b b).card - 1)) = idx := Fin.ext (by dsimp only; omega)
              have hact_r : (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 := by
                simpa [hidx_eq] using hact.2.2
              rcases hcond with hle | hne
              · -- `pos ≤ spec` contradicts `pos ∈ activeSet` with `pos % L = ordEquiv b idx ≠ r_spec b`
                have hpos_ge : start b ≤ pos :=
                  (hactive_blk b pos _ hact.1 rfl hpos_lt).1
                -- If `pos < spec`, then `pos` lies in `[start b + q*L - D, start b + q*L)`, contradicting `hr_gap`!
                by_cases hpeq : pos = start b + q * L
                · have hmod : pos % L = (r_spec b).val := by
                    rw [hpeq]; dsimp only [start]
                    rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (r_spec b).isLt]
                  have heq_r : (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = r_spec b := Fin.ext hmod
                  exact (ordEquiv b idx).2.2 (hact_r.symm.trans heq_r)
                · have hd1 : 1 ≤ start b + q * L - pos := by omega
                  have hdD : start b + q * L - pos ≤ D := by omega
                  have hgap := hr_gap b (start b + q * L - pos) hd1 hdD
                  have hmod : ((r_spec b).val + L - (start b + q * L - pos)) % L = pos % L := by
                    have hr_lt := (r_spec b).isLt
                    have hmod_sp : (start b + q * L) % L = (r_spec b).val := by
                      dsimp only [start]
                      rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
                    have hEq_mod : ((r_spec b).val + L - (start b + q * L - pos)) % L =
                        (start b + q * L + L - (start b + q * L - pos)) % L := by
                      have hsub1 : (r_spec b).val + L - (start b + q * L - pos) =
                          (r_spec b).val + (L - (start b + q * L - pos)) := by omega
                      have hsub2 : start b + q * L + L - (start b + q * L - pos) =
                          start b + q * L + (L - (start b + q * L - pos)) := by omega
                      rw [hsub1, hsub2, Nat.add_mod ((r_spec b).val), Nat.add_mod (start b + q * L),
                        hmod_sp, Nat.mod_eq_of_lt hr_lt]
                    rw [hEq_mod, show start b + q * L + L - (start b + q * L - pos) = pos + L by omega,
                      Nat.add_mod_right]
                  have hmemT : (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T :=
                    hcol_blk b pos _ (Finset.mem_filter.mp hact.1).2.2 rfl hpos_lt
                  have hpt_eq : (b, (⟨((r_spec b).val + boxL j smax - (start b + q * L - pos)) % boxL j smax,
                      Nat.mod_lt _ (by dsimp only [L] at hL_pos; exact hL_pos)⟩ : Fin (boxL j smax))) =
                      (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) := Prod.ext rfl (Fin.ext hmod)
                  rw [hpt_eq] at hgap
                  exact hgap hmemT
              · exact hne hact_r
            · exact hsucc.2.2 idx pos hlo hhi hcond
        · -- Packet `(b, q)` is NOT in `R`: `setSwWord` does NOT modify any bit in `[lo, hi)` of packet `(b, q)`!
          have hvnotR : v ∉ R := fun hvR => hsucc (hv_in_R.mp hvR)
          simp only [hsucc, iff_false]
          intro hsucc_new
          apply hsucc
          have hsame : ∀ l : Fin (s' b), ∀ pos,
              start b + q * L - D ≤ pos → pos < min (m b) (start b + (q + 1) * L - D) →
              (setSwWord b l (p.2 b l) u).val.testBit pos = (p.2 b l).val.testBit pos := by
            intro l pos hlo hhi
            have hpos_lt : pos < m b := lt_of_lt_of_le hhi (min_le_left _ _)
            dsimp only [setSwWord]
            rw [hbit_reconstruct (m b) _ pos hpos_lt, dif_pos hpos_lt]
            split_ifs with hl hex hact
            · exfalso
              set q' := Classical.choose hex
              have hspec' := Classical.choose_spec hex
              have hq'_lt := Classical.choose hspec'
              have hq'_R := (Classical.choose_spec hspec').1
              have hq'_pos := (Classical.choose_spec hspec').2
              have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
              have hg_le_st : boxG smax ≤ start b := by dsimp only [start]; omega
              have hD_le : D ≤ start b := by dsimp only [start]; omega
              have hhi' : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hhi (min_le_right _ _)
              have hq_eq : q' = q :=
                nat_pkt_eq_of_sub hD_lt_L hg_lt_D hD_le hlo hhi' (le_of_eq hq'_pos.symm) (le_trans (le_of_eq hq'_pos) (Nat.sub_le _ _))
              have hv_eq : (⟨pktOffset b + Classical.choose hex,
                  by have := hpkt_lt_total b (Classical.choose hex) hq'_lt; omega⟩ : Fin (totalPkts + totalLen m)) = v := by
                ext; dsimp only
                have hb_int := (Classical.choose_spec (hex_pkt v')).1
                change pktOffset b ≤ v.val ∧ v.val < pktOffset b + numPkts b at hb_int
                have hcq : Classical.choose hex = q := hq_eq
                dsimp only [q] at hcq; omega
              exact hvnotR (hv_eq ▸ hq'_R)
            · rfl
            · exfalso
              have h1 := hactive_blk b pos _ hact.1 rfl hpos_lt
              have hq_eq : (pos - start b) / L = q := by
                have hpos_ge : start b ≤ pos := h1.1
                have hhi_le : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hhi (min_le_right _ _)
                have hlo_ge : start b + q * L ≤ pos := by
                  -- `pos` is in `activeSet`, so `pos` cannot lie in the `D`-gap `[start b + q*L - D, start b + q*L)`
                  by_contra hlt; push_neg at hlt
                  have hd1 : 1 ≤ start b + q * L - pos := by omega
                  have hdD : start b + q * L - pos ≤ D := by omega
                  have hgap := hr_gap b (start b + q * L - pos) hd1 hdD
                  have hmemT : (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T :=
                    hcol_blk b pos _ (Finset.mem_filter.mp hact.1).2.2 rfl hpos_lt
                  have hr_lt := (r_spec b).isLt
                  have hmod_sp : (start b + q * L) % L = (r_spec b).val := by
                    dsimp only [start]
                    rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
                  have hmod : ((r_spec b).val + L - (start b + q * L - pos)) % L = pos % L := by
                    have hEq_mod : ((r_spec b).val + L - (start b + q * L - pos)) % L =
                        (start b + q * L + L - (start b + q * L - pos)) % L := by
                      have hsub1 : (r_spec b).val + L - (start b + q * L - pos) =
                          (r_spec b).val + (L - (start b + q * L - pos)) := by omega
                      have hsub2 : start b + q * L + L - (start b + q * L - pos) =
                          start b + q * L + (L - (start b + q * L - pos)) := by omega
                      rw [hsub1, hsub2, Nat.add_mod ((r_spec b).val), Nat.add_mod (start b + q * L),
                        hmod_sp, Nat.mod_eq_of_lt hr_lt]
                    rw [hEq_mod, show start b + q * L + L - (start b + q * L - pos) = pos + L by omega,
                      Nat.add_mod_right]
                  have hpt_eq : (b, (⟨((r_spec b).val + boxL j smax - (start b + q * L - pos)) % boxL j smax,
                      Nat.mod_lt _ (by dsimp only [L] at hL_pos; exact hL_pos)⟩ : Fin (boxL j smax))) =
                      (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) := Prod.ext rfl (Fin.ext hmod)
                  rw [hpt_eq] at hgap
                  exact hgap hmemT
                exact (Nat.div_eq_iff (by omega)).mpr (by
                  have hq1_w : (q + 1) * L = q * L + L := by ring
                  have hpos_ge_st : start b ≤ pos := h1.1
                  exact ⟨by omega, by omega⟩)
              have hu_eq : unitOf ⟨blockOffset m b + pos, hpos_lt_total b pos h1.2.1⟩ = v := by
                have hblk_u : Classical.choose (exists_unique_block m
                    ⟨blockOffset m b + pos, hpos_lt_total b pos h1.2.1⟩) = b := hblk_self b pos h1.2.1
                ext
                dsimp only [unitOf]
                rw [dif_pos hact.1]
                have hb_int := (Classical.choose_spec (hex_pkt v')).1
                change pktOffset b ≤ v.val ∧ v.val < pktOffset b + numPkts b at hb_int
                simp only [hblk_u, Nat.add_sub_cancel_left, hq_eq]
                change pktOffset b + q = v.val
                dsimp only [q]; omega
              exact hvnotR (hu_eq ▸ hact.2.1)
            · rfl
          refine ⟨hsucc_new.1, ?_, ?_⟩
          · intro l hl
            have hnew := hsucc_new.2.1 l hl
            have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
            have hst_lt : start b + q * L < m b := by
              dsimp only [numPkts] at hq_lt
              split_ifs at hq_lt with hsm
              · have hle : q ≤ (m b - start b - 1) / L := by omega
                have := Nat.mul_le_mul_right L hle
                have := Nat.div_mul_le_self (m b - start b - 1) L; omega
              · omega
            have hD_le : D ≤ start b := by dsimp only [start]; omega
            have hq1 : (q + 1) * L = q * L + L := by ring
            have hspec_in : start b + q * L - D ≤ start b + q * L - boxG smax ∧
                start b + q * L - boxG smax < min (m b) (start b + (q + 1) * L - D) := by
              refine ⟨by omega, lt_min_iff.mpr ⟨by omega, by rw [hq1]; omega⟩⟩
            exact ⟨fun pos hlo hhi hne => by rw [← hsame l pos hlo hhi]; exact hnew.1 pos hlo hhi hne,
              by rw [← hsame l _ hspec_in.1 hspec_in.2, ← hsame ⟨0, _⟩ _ hspec_in.1 hspec_in.2]; exact hnew.2⟩
          · intro idx; dsimp only; intro pos hlo hhi hcond
            rw [← hsame ⟨H + idx.val, by dsimp only [s']; omega⟩ pos hlo hhi]
            exact hsucc_new.2.2 idx pos hlo hhi hcond
      · rfl
    -- (b) Orbit averaging: `∑ p ∈ Fibre, cubeTerm p = ∑ p ∈ Fibre, (∑ u, cubeTerm (xorSw p u)) / 2^(totalLen m)`
    have horbit : ∑ p ∈ Fibre, cubeTerm p =
        ∑ p ∈ Fibre, ((∑ u : Word (totalLen m), cubeTerm (xorSw p u)) / (2 : ℂ) ^ totalLen m) := by
      have h2n : (2 : ℂ) ^ totalLen m ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsum_u : ∀ u : Word (totalLen m), ∑ p ∈ Fibre, cubeTerm (xorSw p u) = ∑ p ∈ Fibre, cubeTerm p := by
        intro u
        refine Finset.sum_bij (fun p _ => xorSw p u)
          (fun p hp => hxorSw_mem p hp u)
          (fun p₁ _ p₂ _ heq => by
            have := congrArg (fun x => xorSw x u) heq
            rwa [hxorSw_invol, hxorSw_invol] at this)
          (fun p hp => ⟨xorSw p u, hxorSw_mem p hp u, hxorSw_invol p u⟩)
          (fun _ _ => rfl)
      calc ∑ p ∈ Fibre, cubeTerm p
          = (∑ _u : Word (totalLen m), ∑ p ∈ Fibre, cubeTerm p) / (2 : ℂ) ^ totalLen m := by
            rw [Finset.sum_const, Finset.card_univ, D40cMass.card_word, nsmul_eq_mul,
              Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2n]
        _ = (∑ u : Word (totalLen m), ∑ p ∈ Fibre, cubeTerm (xorSw p u)) / (2 : ℂ) ^ totalLen m := by
            have hsum_u' : (∑ _u : Word (totalLen m), ∑ p ∈ Fibre, cubeTerm p) =
                ∑ u : Word (totalLen m), ∑ p ∈ Fibre, cubeTerm (xorSw p u) :=
              Finset.sum_congr rfl fun u _ => (hsum_u u).symm
            rw [hsum_u']
        _ = ∑ p ∈ Fibre, ((∑ u : Word (totalLen m), cubeTerm (xorSw p u)) / (2 : ℂ) ^ totalLen m) := by
            rw [Finset.sum_comm, Finset.sum_div]
    -- (c) For every `p ∈ Fibre`, the switch-average satisfies
    --     `‖(∑ u, cubeTerm (xorSw p u)) / 2^(totalLen m)‖ ≤ Real.exp (-Lcost j (restrictUnits unitOf R Q'))`!
    --     Proof: By `packet_sum_bit_isolation` applied inductively across successful packets in each block `b`,
    --     for every `ω`, `u ↦ concatCyclic m (vertex(xorSw p u, ω))` is an affine map `A_ω u + c_ω` where:
    --     - `A_ω` is linear over `ZMod 2`,
    --     - on non-active bits `[spec - g, spec)` in successful packets, `A_ω` depends only on `k_b(ω)` (number of active
    --       special steps in block `b`), and vanishes when `k_b(ω) ∈ {0, H}`,
    --     - on active bits in `SwBits`, `A_ω` puts `u i_spec` when `k_b(ω) = H` and `u i_ord` when `ω b (H + idx) = true`.
    --     Hence `∑ ω, (-1)^{|ω|} P₀ (A_ω u + c_ω) = restrictUnits unitOf R Q' u + E u` with `degreeLE (j - 1) E`
    --     (using `degreeLE_even_nsmul` and `two_dvd_choose_two_pow` for intermediate `0 < k_b < H`),
    --     and `phaseAvg_add_lower_le_exp_neg_Lcost` immediately gives the bound!
    have hper_p : ∀ p ∈ Fibre,
        ‖(∑ u : Word (totalLen m), cubeTerm (xorSw p u)) / (2 : ℂ) ^ totalLen m‖ ≤
          Real.exp (-Lcost j (restrictUnits unitOf R Q')) := by
      intro p hp
      have hRp : R_of p.1 p.2 = R := (Finset.mem_filter.mp hp).2
      -- Define the explicit linear map `A_ω : Word (totalLen m) →ₗ[ZMod 2] Word (totalLen m)`
      -- and constant offset `c_ω : Word (totalLen m)` for each `ω`!
      let Ω := ∀ b : Fin t, Fin (s' b) → Bool
      let kSpec : Ω → Fin t → ℕ := fun ω b =>
        (Finset.univ.filter (fun l : Fin (s' b) => l.val < H ∧ ω b l = true)).card
      let A_lin : Ω → Word (totalLen m) →ₗ[ZMod 2] Word (totalLen m) := fun ω =>
        { toFun := fun u i =>
            let b := Classical.choose (exists_unique_block m i)
            let pos := i.val - blockOffset m b
            if hex : ∃ (q : ℕ) (hq : q < numPkts b),
                (⟨pktOffset b + q, by have := hpkt_lt_total b q hq; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                start b + q * L - boxG smax ≤ pos ∧ pos ≤ start b + q * L then
              let q := Classical.choose hex
              let hq := Classical.choose (Classical.choose_spec hex)
              if (kSpec ω b).testBit (pos - (start b + q * L - boxG smax)) then
                u (specBitOf b q hq)
              else 0
            else if hi : i ∈ activeSet ∧ unitOf i ∈ R then
              if hord : ∃ idx : Fin ((T_b b).card - 1),
                  (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 then
                let idx := Classical.choose hord
                if ω b ⟨H + idx.val, by dsimp only [s']; omega⟩ then u i else 0
              else 0
            else 0
          map_add' := fun u₁ u₂ => by
            funext i; simp only [Pi.add_apply]; split_ifs <;> simp [Pi.add_apply]
          map_smul' := fun a u => by
            funext i; simp only [Pi.smul_apply]; split_ifs <;> simp [Pi.smul_apply, smul_zero] }
      let c_off : Ω → Word (totalLen m) := fun ω =>
        concatCyclic m (fun b => p.1 b + ∑ l : Fin (s' b), if ω b l then p.2 b l else 0)
      -- Wait: `xorSw p u` XORs the switch bits of `p` by `u`, so `vertex(xorSw p u, ω)` equals
      -- `A_lin ω (u + u_p) + c_base ω = A_lin ω u + (A_lin ω u_p + c_base ω)` where `u_p` is the
      -- initial switch vector of `p`! And at `u = 0`, `xorSw p 0 = p`, so `A_lin ω u_p + c_base ω = c_off ω`!
      -- Thus `concatCyclic m (vertex(xorSw p u, ω)) = A_lin ω u + c_off ω`!
      have hvertex_affine : ∀ (ω : Ω) (u : Word (totalLen m)),
          concatCyclic m (fun b => (xorSw p u).1 b +
              ∑ l : Fin (s' b), if ω b l then (xorSw p u).2 b l else 0) =
            A_lin ω u + c_off ω := by
        -- Prove coordinate-by-coordinate on each block `b` using `packet_sum_bit_isolation`!
        intro ω u
        funext i
        set b := Classical.choose (exists_unique_block m i)
        have hb_int := (Classical.choose_spec (exists_unique_block m i)).1
        set pos := i.val - blockOffset m b
        have hpos_lt : pos < m b := by
          dsimp only [pos]
          exact Nat.sub_lt_left_of_lt_add hb_int.1 hb_int.2
        -- Reduce `concatCyclic m x i` to `(x b).val.testBit pos`
        have hcc_eval : ∀ (y : ∀ b : Fin t, ZMod (2 ^ m b)),
            concatCyclic m y i = if (y b).val.testBit pos then (1 : ZMod 2) else 0 := by
          intro y; unfold concatCyclic
          rw [Finset.sum_eq_single b]
          · rw [if_pos hb_int]
          · intro c _ hcb
            have hnot : ¬ (blockOffset m c ≤ i.val ∧ i.val < blockOffset m c + m c) :=
              fun hc => block_interval_disjoint m hcb hc hb_int
            simp [hnot]
          · intro hb'; exact absurd (Finset.mem_univ b) hb'
        dsimp only [c_off]
        rw [Pi.add_apply, hcc_eval, hcc_eval]
        -- Let `val_u` and `val_0` be the `ℕ` sums in block `b` for `xorSw p u` and `p` respectively:
        set val_u : ℕ := ((p.1 b).val + ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val else 0) % 2 ^ m b
        set val_0 : ℕ := ((p.1 b).val + ∑ l : Fin (s' b), if ω b l then (p.2 b l).val else 0) % 2 ^ m b
        have hval_u_eq : ((xorSw p u).1 b + ∑ l : Fin (s' b), if ω b l then (xorSw p u).2 b l else 0).val = val_u := by
          dsimp only [xorSw, val_u]
          rw [ZMod.val_add]
          have hsum_val : (∑ l : Fin (s' b), if ω b l then (xorSw p u).2 b l else 0).val =
              (∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val else 0) % 2 ^ m b := by
            have hcast : (∑ l : Fin (s' b), if ω b l then (xorSw p u).2 b l else 0) =
                ((∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val else 0 : ℕ) : ZMod (2 ^ m b)) := by
              push_cast; apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp
            rw [hcast, ZMod.val_natCast]
          rw [hsum_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hval_0_eq : (p.1 b + ∑ l : Fin (s' b), if ω b l then p.2 b l else 0).val = val_0 := by
          dsimp only [val_0]
          rw [ZMod.val_add]
          have hsum_val : (∑ l : Fin (s' b), if ω b l then p.2 b l else 0).val =
              (∑ l : Fin (s' b), if ω b l then (p.2 b l).val else 0) % 2 ^ m b := by
            have hcast : (∑ l : Fin (s' b), if ω b l then p.2 b l else 0) =
                ((∑ l : Fin (s' b), if ω b l then (p.2 b l).val else 0 : ℕ) : ZMod (2 ^ m b)) := by
              push_cast; apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp
            rw [hcast, ZMod.val_natCast]
          rw [hsum_val, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hval_u_eq, hval_0_eq]
        -- Now prove by strong induction on packets `q` in block `b` that `val_u` and `val_0` have:
        -- (1) identical carry out of every successful packet `(b, q) ∈ R` (namely 0!),
        -- (2) identical bits outside all successful packets,
        -- (3) inside each successful packet `(b, q) ∈ R`, bit `pos` of `val_u` equals
        --     `xor (bit pos of val_0) (A_lin ω u i == 1)`!
        -- Specifically, let `S_u := (p.1 b).val + ∑ l, if ω b l then ((xorSw p u).2 b l).val else 0`
        -- and `S_0 := (p.1 b).val + ∑ l, if ω b l then (p.2 b l).val else 0`.
        -- Since `pos < m b`, `(S % 2 ^ m b).testBit pos = S.testBit pos`.
        set S_u : ℕ := (p.1 b).val + ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val else 0
        set S_0 : ℕ := (p.1 b).val + ∑ l : Fin (s' b), if ω b l then (p.2 b l).val else 0
        have hmod_bit : ∀ S : ℕ, (S % 2 ^ m b).testBit pos = S.testBit pos := fun S => by
          rw [Nat.testBit_mod_two_pow, decide_eq_true hpos_lt, Bool.true_and]
        rw [hmod_bit S_u, hmod_bit S_0]
        -- Every successful packet `(b, q) ∈ R` has `[lo_q, hi_q)` disjoint from every other packet.
        -- Prove that for EVERY `k ≤ numPkts b`, the prefixes `S_u % 2 ^ cut_k` and `S_0 % 2 ^ cut_k`
        -- have the SAME carry into `cut_k` (namely `S_u / 2 ^ cut_k` and `S_0 / 2 ^ cut_k` agree on all
        -- packets `< k`, i.e., `S_u % 2 ^ lo_k` and `S_0 % 2 ^ lo_k` satisfy
        -- `(S_u_low / 2 ^ lo_k) = (S_0_low / 2 ^ lo_k)`), and bit-by-bit `S_u.testBit pos = xor (S_0.testBit pos) (A_lin ω u i == 1)`.
        -- For a single packet `[lo, hi)` of a successful packet `(b, q) ∈ R`:
        -- `S_u` on `[0, hi)` equals `S_u_below_lo + (S_u_in_pkt) * 2^lo`, and by `packet_sum_bit_isolation`,
        -- `c_in + S_u_in_pkt < 2 ^ (hi - lo)`, so `(S_u_below_lo + S_u_in_pkt * 2^lo) / 2^hi = 0`!
        -- That means the carry out of `[lo, hi)` into bit `hi` is LITERALLY ZERO for BOTH `S_u` and `S_0`!
        -- Therefore, at EVERY boundary `lo_q` (start of packet `q`), the incoming carry `c_in` from `< lo_q`
        -- is IDENTICAL for `S_u` and `S_0`!
        have hcarry_agree : ∀ q : ℕ, q ≤ numPkts b →
            let cut := if q < numPkts b then start b + q * L - D else m b
            ((p.1 b).val % 2 ^ cut +
              ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val % 2 ^ cut else 0) / 2 ^ cut =
            ((p.1 b).val % 2 ^ cut +
              ∑ l : Fin (s' b), if ω b l then (p.2 b l).val % 2 ^ cut else 0) / 2 ^ cut := by
          intro q
          induction q with
          | zero =>
            intro _
            -- Below `cut = start b - D` (or `m b` if `numPkts b = 0`), NO bit is modified by `xorSw`!
            have hsame_low : ∀ l : Fin (s' b),
                ((xorSw p u).2 b l).val % 2 ^ (if 0 < numPkts b then start b + 0 * L - D else m b) =
                (p.2 b l).val % 2 ^ (if 0 < numPkts b then start b + 0 * L - D else m b) := by
              intro l
              apply Nat.eq_of_testBit_eq; intro r
              rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
              by_cases hr : r < (if 0 < numPkts b then start b + 0 * L - D else m b)
              · simp only [decide_eq_true hr, Bool.true_and]
                have hr_lt : r < m b := by
                  split_ifs at hr with h0
                  · have hst : start b < m b := by
                      dsimp only [numPkts] at h0; split_ifs at h0 <;> omega
                    omega
                  · exact hr
                dsimp only [xorSw, setSwWord]
                rw [hbit_reconstruct (m b) _ r hr_lt, dif_pos hr_lt]
                split_ifs with hl hex hact
                · exfalso
                  set q' := Classical.choose hex
                  have hspec' := Classical.choose_spec hex
                  have hq'_lt : q' < numPkts b := Classical.choose hspec'
                  have hq'_pos : r = start b + q' * L - boxG smax := (Classical.choose_spec hspec').2
                  have h0 : 0 < numPkts b := by omega
                  rw [if_pos h0] at hr
                  have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                  omega
                · rfl
                · exfalso
                  have hact_blk := hactive_blk b r _ hact.1 rfl hr_lt
                  have hge : start b ≤ r := hact_blk.1
                  have hq_lt : (r - start b) / L < numPkts b := hact_blk.2.2.1
                  have h0 : 0 < numPkts b := Nat.lt_of_le_of_lt (Nat.zero_le _) hq_lt
                  rw [if_pos h0] at hr; omega
                · rfl
              · rw [zero_mul, add_zero] at hr; simp [hr]
            congr 1; congr 1
            exact Finset.sum_congr rfl fun l _ => by rw [hsame_low l]
          | succ q ih =>
            intro hq_le
            have hq_lt : q < numPkts b := by omega
            set lo := start b + q * L - D
            set hi := min (m b) (start b + (q + 1) * L - D)
            set cut_next := if q + 1 < numPkts b then start b + (q + 1) * L - D else m b
            -- Note: `hi ≤ cut_next`, and between `hi` and `cut_next` NO bit is modified!
            -- On `[lo, hi)`: either packet `(b, q)` is NOT in `R` (so NO bit in `[lo, hi)` is modified,
            -- and carry into `lo` agrees by `ih`, hence carry out of `cut_next` agrees!),
            -- OR packet `(b, q)` IS in `R` (so BOTH `S_u` and `S_0` have carry `0` out of `hi` by
            -- `packet_sum_bit_isolation`, hence carry out of `cut_next` agrees!).
            let v_pkt : Fin (totalPkts + totalLen m) :=
              ⟨pktOffset b + q, by have := hpkt_lt_total b q hq_lt; omega⟩
            -- Helper: bit-slice identity `(a % 2^hi) / 2^lo = ∑ r < hi - lo, if a.testBit (lo + r) then 2^r else 0`
            have hnat_bit_sum : ∀ (N : ℕ) (f : ℕ → Bool) (r : ℕ),
                (∑ k ∈ Finset.range N, if f k then 2 ^ k else 0).testBit r =
                  if r < N then f r else false := nat_testBit_range_sum
            have hnat_slice : ∀ (a c₁ c₂ : ℕ), c₁ ≤ c₂ →
                a % 2 ^ c₂ = a % 2 ^ c₁ + 2 ^ c₁ * ((a % 2 ^ c₂) / 2 ^ c₁) ∧
                (a % 2 ^ c₂) / 2 ^ c₁ =
                  ∑ r ∈ Finset.range (c₂ - c₁), if a.testBit (c₁ + r) then 2 ^ r else 0 := by
              intro a c₁ c₂ hc
              constructor
              · have hdvd : 2 ^ c₁ ∣ 2 ^ c₂ := Nat.pow_dvd_pow 2 hc
                have hmod : (a % 2 ^ c₂) % 2 ^ c₁ = a % 2 ^ c₁ := Nat.mod_mod_of_dvd a hdvd
                have hdiv := Nat.mod_add_div (a % 2 ^ c₂) (2 ^ c₁)
                rw [hmod] at hdiv; exact hdiv.symm
              · apply Nat.eq_of_testBit_eq; intro r
                rw [hnat_bit_sum]
                have hdiv_bit : ((a % 2 ^ c₂) / 2 ^ c₁).testBit r = (a % 2 ^ c₂).testBit (c₁ + r) := by
                  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
                rw [hdiv_bit, Nat.testBit_mod_two_pow]
                by_cases hr : r < c₂ - c₁
                · simp [hr, show c₁ + r < c₂ by omega]
                · simp [hr, show ¬ (c₁ + r < c₂) by omega]
            -- Helper: if carry into `c₁` agrees and no bit in `[c₁, c₂)` is modified, carry into `c₂` agrees
            have hcarry_step_same : ∀ (c₁ c₂ : ℕ), c₁ ≤ c₂ → c₂ ≤ m b →
                ((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val % 2 ^ c₁ else 0) / 2 ^ c₁ =
                ((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then (p.2 b l).val % 2 ^ c₁ else 0) / 2 ^ c₁ →
                (∀ l : Fin (s' b), ∀ r, c₁ ≤ r → r < c₂ →
                  ((xorSw p u).2 b l).val.testBit r = (p.2 b l).val.testBit r) →
                ((p.1 b).val % 2 ^ c₂ + ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val % 2 ^ c₂ else 0) / 2 ^ c₂ =
                ((p.1 b).val % 2 ^ c₂ + ∑ l : Fin (s' b), if ω b l then (p.2 b l).val % 2 ^ c₂ else 0) / 2 ^ c₂ := by
              intro c₁ c₂ hc₁₂ hc₂ hcarry1 hbits
              have hmid_eq : ∀ l : Fin (s' b),
                  (((xorSw p u).2 b l).val % 2 ^ c₂) / 2 ^ c₁ = ((p.2 b l).val % 2 ^ c₂) / 2 ^ c₁ := by
                intro l
                rw [(hnat_slice _ c₁ c₂ hc₁₂).2, (hnat_slice _ c₁ c₂ hc₁₂).2]
                refine Finset.sum_congr rfl fun r hr => ?_
                rw [hbits l (c₁ + r) (by omega) (by have := Finset.mem_range.mp hr; omega)]
              have hsplit_sum : ∀ (f : Fin (s' b) → ℕ),
                  ((p.1 b).val % 2 ^ c₂ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₂ else 0) =
                  (((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) % 2 ^ c₁) +
                  2 ^ c₁ * ((((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) / 2 ^ c₁) +
                    (((p.1 b).val % 2 ^ c₂) / 2 ^ c₁ +
                      ∑ l : Fin (s' b), if ω b l then (f l % 2 ^ c₂) / 2 ^ c₁ else 0)) := by
                intro f
                have h1 := (hnat_slice (p.1 b).val c₁ c₂ hc₁₂).1
                have h2 : ∑ l : Fin (s' b), (if ω b l then f l % 2 ^ c₂ else 0) =
                    (∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) +
                    2 ^ c₁ * (∑ l : Fin (s' b), if ω b l then (f l % 2 ^ c₂) / 2 ^ c₁ else 0) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  split_ifs
                  · exact (hnat_slice (f l) c₁ c₂ hc₁₂).1
                  · simp
                have hmod_div := Nat.mod_add_div
                  ((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) (2 ^ c₁)
                linarith
              have hpow : 2 ^ c₂ = 2 ^ c₁ * 2 ^ (c₂ - c₁) := by rw [← pow_add]; congr 1; omega
              rw [hsplit_sum (fun l => ((xorSw p u).2 b l).val),
                  hsplit_sum (fun l => (p.2 b l).val), hpow,
                  ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
              have hdiv_simp : ∀ (A B : ℕ), (A % 2 ^ c₁ + 2 ^ c₁ * B) / 2 ^ c₁ = B := fun A B => by
                rw [mul_comm, Nat.add_mul_div_right _ _ (by positivity),
                  Nat.div_eq_of_lt (Nat.mod_lt A (by positivity)), zero_add]
              rw [hdiv_simp, hdiv_simp, hcarry1]
              have hsum_mid : (∑ l : Fin (s' b), if ω b l then (((xorSw p u).2 b l).val % (2 ^ c₁ * 2 ^ (c₂ - c₁))) / 2 ^ c₁ else 0) =
                  ∑ l : Fin (s' b), if ω b l then ((p.2 b l).val % (2 ^ c₁ * 2 ^ (c₂ - c₁))) / 2 ^ c₁ else 0 :=
                Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [← hpow, hmid_eq l]
              rw [hsum_mid]
            -- No bit in `[hi, cut_next)` is modified by `xorSw`
            have hno_mod_tail : ∀ l : Fin (s' b), ∀ r, hi ≤ r → r < cut_next →
                ((xorSw p u).2 b l).val.testBit r = (p.2 b l).val.testBit r := by
              intro l r hr_lo hr_hi
              have hr_lt : r < m b := by
                dsimp only [cut_next] at hr_hi
                split_ifs at hr_hi with hq1
                · have hst1 : start b + (q + 1) * L < m b := by
                    dsimp only [numPkts] at hq1
                    split_ifs at hq1 with hsm
                    · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                      have := Nat.mul_le_mul_right L hle
                      have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                    · exact absurd hq1 (Nat.not_lt_zero _)
                  omega
                · exact hr_hi
              dsimp only [xorSw, setSwWord]
              rw [hbit_reconstruct (m b) _ r hr_lt, dif_pos hr_lt]
              split_ifs with hl hex hact
              · exfalso
                set q' := Classical.choose hex
                have hspec' := Classical.choose_spec hex
                have hq'_lt : q' < numPkts b := Classical.choose hspec'
                have hq'_pos : r = start b + q' * L - boxG smax := (Classical.choose_spec hspec').2
                have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                have hhi_eq_sub : hi = start b + (q + 1) * L - D := by
                  dsimp only [hi]; exact min_eq_right (by omega)
                rw [hhi_eq_sub] at hr_lo
                have hq1_not : ¬ (q + 1 < numPkts b) := by
                  intro hq1; dsimp only [cut_next] at hr_hi; rw [if_pos hq1] at hr_hi; omega
                have hq'_le : q' ≤ q := by omega
                have hm := Nat.mul_le_mul_right L hq'_le
                have hq1 : (q + 1) * L = q * L + L := by ring
                have hD_le : D ≤ start b := by dsimp only [start]; omega
                rw [hq1] at hr_lo; omega
              · rfl
              · exfalso
                have hact_pkt := hactive_blk b r _ hact.1 rfl hr_lt
                have hq'_lt : (r - start b) / L < numPkts b := hact_pkt.2.2.1
                have hhi_eq_sub : hi = start b + (q + 1) * L - D := by
                  dsimp only [hi]; exact min_eq_right (by omega)
                rw [hhi_eq_sub] at hr_lo
                have hq1_not : ¬ (q + 1 < numPkts b) := by
                  intro hq1; dsimp only [cut_next] at hr_hi; rw [if_pos hq1] at hr_hi; omega
                have hq'_le : (r - start b) / L ≤ q := by omega
                have hr_lt_hi : r < min (m b) (start b + ((r - start b) / L + 1) * L - D) :=
                  hact_pkt.2.2.2.2
                have hr_lt_sub : r < start b + ((r - start b) / L + 1) * L - D :=
                  lt_of_lt_of_le hr_lt_hi (min_le_right _ _)
                have hm := Nat.mul_le_mul_right L (show (r - start b) / L + 1 ≤ q + 1 by omega)
                have hD_le : D ≤ start b := by dsimp only [start]; omega
                omega
              · rfl
            have hhi_le : hi ≤ cut_next := by
              dsimp only [hi, cut_next]
              split_ifs with hq1
              · exact min_le_right _ _
              · exact min_le_left _ _
            have hcut_le_m : cut_next ≤ m b := by
              dsimp only [cut_next]
              split_ifs with hq1
              · have hst1 : start b + (q + 1) * L < m b := by
                  dsimp only [numPkts] at hq1
                  split_ifs at hq1 with hsm
                  · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                    have := Nat.mul_le_mul_right L hle
                    have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                  · exact absurd hq1 (Nat.not_lt_zero _)
                omega
              · exact le_rfl
            by_cases hvR : v_pkt ∈ R
            · -- Successful packet `(b, q) ∈ R`: carry out of `hi` is `0` for BOTH `xorSw p u` and `p`!
              have hcarry_hi_zero : ∀ p' : XH, p' ∈ Fibre →
                  ((p'.1 b).val % 2 ^ hi +
                    ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ hi else 0) / 2 ^ hi = 0 := by
                intro p' hp'
                have hsucc' : isSucc b q (p'.1 b) (p'.2 b) := by
                  have hRp' : R_of p'.1 p'.2 = R := (Finset.mem_filter.mp hp').2
                  have hvmem : v_pkt ∈ R_of p'.1 p'.2 := hRp'.symm ▸ hvR
                  have hlt_tp : v_pkt.val < totalPkts := hpkt_lt_total b q hq_lt
                  have hv_val : v_pkt.val = pktOffset b + q := rfl
                  have hblk : Classical.choose (hex_pkt ⟨v_pkt.val, hlt_tp⟩) = b :=
                    (hex_pkt ⟨v_pkt.val, hlt_tp⟩).unique
                      (Classical.choose_spec (hex_pkt ⟨v_pkt.val, hlt_tp⟩)).1
                      ⟨by rw [hv_val]; exact Nat.le_add_right _ _,
                       by rw [hv_val]; exact Nat.add_lt_add_left hq_lt _⟩
                  have hq' : (⟨v_pkt.val, hlt_tp⟩ : Fin totalPkts).val - pktOffset b = q := by
                    change v_pkt.val - pktOffset b = q; rw [hv_val]; exact Nat.add_sub_cancel_left _ _
                  dsimp only [R_of] at hvmem
                  have hvmem' := (Finset.mem_filter.mp hvmem).2
                  rw [dif_pos hlt_tp] at hvmem'
                  generalize hb_eq : Classical.choose (hex_pkt ⟨v_pkt.val, hlt_tp⟩) = b₁ at hblk hvmem'
                  subst hblk
                  rw [hq'] at hvmem'
                  exact hvmem'
                have hlo_le_hi : lo ≤ hi := by
                  have hst_lt : start b + q * L < m b := by
                    dsimp only [numPkts] at hq_lt
                    split_ifs at hq_lt with hsm
                    · have hle : q ≤ (m b - start b - 1) / L := by omega
                      have := Nat.mul_le_mul_right L hle
                      have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                    · omega
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hq1 : (q + 1) * L = q * L + L := by ring
                  exact le_min (by omega) (by rw [hq1]; omega)
                set low_sum := (p'.1 b).val % 2 ^ lo +
                    ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ lo else 0
                have hcin_lt : low_sum / 2 ^ lo < 2 ^ boxh j smax := by
                  have hle_sum : low_sum < (s' b + 1) * 2 ^ lo := by
                    have h1 : (p'.1 b).val % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (by positivity)
                    have h2 : ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ lo else 0) ≤
                        s' b * (2 ^ lo - 1) := by
                      calc _ ≤ ∑ _l : Fin (s' b), (2 ^ lo - 1) := by
                            apply Finset.sum_le_sum; intro l _
                            split_ifs
                            · have := Nat.mod_lt (p'.2 b l).val (by positivity : 0 < 2 ^ lo); omega
                            · omega
                        _ = s' b * (2 ^ lo - 1) := by simp
                    have hpos : 1 ≤ 2 ^ lo := Nat.one_le_pow lo 2 (by norm_num)
                    calc low_sum ≤ (2 ^ lo - 1) + s' b * (2 ^ lo - 1) := by omega
                      _ = (s' b + 1) * (2 ^ lo - 1) := by ring
                      _ < (s' b + 1) * 2 ^ lo := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
                  have hdiv_le : low_sum / 2 ^ lo < s' b + 1 :=
                    Nat.div_lt_of_lt_mul (by linarith)
                  have hs_lt : s' b + 1 ≤ boxh j smax := by
                    have := hs'_le b; unfold boxh; omega
                  exact lt_of_lt_of_le (lt_of_lt_of_le hdiv_le hs_lt) (le_of_lt (Nat.lt_two_pow_self))
                apply Nat.div_eq_of_lt
                let u_spec_b : ℕ := if (p'.2 b ⟨0, lt_of_lt_of_le hH_pos (hs'_ge b)⟩).val.testBit
                    (start b + q * L - boxG smax) then 1 else 0
                let ord_bits_b : ℕ → Bool := fun r =>
                  if hr : D < r ∧ r < hi - lo then
                    if hord : ∃ idx : Fin ((T_b b).card - 1),
                        (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 then
                      let idx := Classical.choose hord
                      ω b ⟨H + idx.val, by dsimp only [s']; omega⟩ &&
                        (p'.2 b ⟨H + idx.val, by dsimp only [s']; omega⟩).val.testBit (lo + r)
                    else false
                  else false
                have hD_lt_len : D < hi - lo := by
                  have hst_lt : start b + q * L < m b := by
                    dsimp only [numPkts] at hq_lt
                    split_ifs at hq_lt with hsm
                    · have hle : q ≤ (m b - start b - 1) / L := by omega
                      have := Nat.mul_le_mul_right L hle
                      have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                    · omega
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hq1 : (q + 1) * L = q * L + L := by ring
                  have : start b + q * L < hi := lt_min_iff.mpr ⟨hst_lt, by have := hD_lt_L; omega⟩
                  omega
                have hkSpec_le_H : kSpec ω b ≤ H := by
                  calc kSpec ω b ≤ (Finset.univ.filter (fun l : Fin (s' b) => l.val < H)).card :=
                        Finset.card_le_card (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.1⟩)
                    _ ≤ (Finset.range H).card :=
                        Finset.card_le_card_of_injOn (fun l => l.val)
                          (fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
                          (fun _ _ _ _ h => Fin.ext h)
                    _ = H := Finset.card_range H
                have hiso := packet_sum_bit_isolation (g := boxG smax) (h := boxh j smax)
                  (D := D) (len := hi - lo) rfl hD_lt_len (low_sum / 2 ^ lo) (kSpec ω b) u_spec_b
                  hcin_lt hkSpec_le_H (by dsimp only [u_spec_b]; split_ifs <;> omega)
                  ord_bits_b (fun r hr => by dsimp only [ord_bits_b]; rw [dif_neg (by omega)])
                  (fun r hr => by dsimp only [ord_bits_b]; rw [dif_neg (by omega)])
                -- Show `((p'.1 b).val % 2^hi + ∑ l, ...) = low_sum % 2^lo + 2^lo * S_pkt`
                have hmid_x : ((p'.1 b).val % 2 ^ hi) / 2 ^ lo = 0 := by
                  rw [(hnat_slice _ lo hi hlo_le_hi).2]
                  exact Finset.sum_eq_zero fun r hr => by
                    rw [hsucc'.1 (lo + r) (by omega) (by have := Finset.mem_range.mp hr; omega)]; simp
                have hmid_spec : ∀ l : Fin (s' b), l.val < H →
                    ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo = u_spec_b * 2 ^ (boxh j smax + 2) := by
                  intro l hl
                  rw [(hnat_slice _ lo hi hlo_le_hi).2]
                  have hr0_mem : boxh j smax + 2 ∈ Finset.range (hi - lo) := by
                    rw [Finset.mem_range]; unfold D boxD at hD_lt_len; omega
                  rw [Finset.sum_eq_single (boxh j smax + 2)]
                  · have hpos_eq : lo + (boxh j smax + 2) = start b + q * L - boxG smax := by
                      dsimp only [lo]; have hD_def : D = boxG smax + boxh j smax + 2 := rfl
                      have hD_le : D ≤ start b := by dsimp only [start]; have := hD_lt_L; omega
                      omega
                    rw [hpos_eq, (hsucc'.2.1 l hl).2]
                    dsimp only [u_spec_b]; split_ifs <;> simp
                  · intro r hr hne
                    have hpos_ne : lo + r ≠ start b + q * L - boxG smax := by
                      dsimp only [lo]; intro heq
                      have hD_def : D = boxG smax + boxh j smax + 2 := rfl
                      have hD_le : D ≤ start b := by dsimp only [start]; have := hD_lt_L; omega
                      omega
                    rw [(hsucc'.2.1 l hl).1 (lo + r) (by omega)
                      (by have := Finset.mem_range.mp hr; omega) hpos_ne]; simp
                  · intro hnot; exact absurd hr0_mem hnot
                have hsum_mid :
                    (∑ l : Fin (s' b), if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) =
                    (kSpec ω b * u_spec_b) * 2 ^ (boxh j smax + 2) +
                    ∑ r ∈ Finset.range (hi - lo), if ord_bits_b r then 2 ^ r else 0 := by
                  -- Split `Fin (s' b)` into `{l | l.val < H}` and `{l | H ≤ l.val}`
                  have hpart : (Finset.univ : Finset (Fin (s' b))) =
                      Finset.univ.filter (fun l : Fin (s' b) => l.val < H) ∪
                      Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val) := by
                    ext l; simp; omega
                  have hdisj : Disjoint (Finset.univ.filter (fun l : Fin (s' b) => l.val < H))
                      (Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val)) := by
                    rw [Finset.disjoint_left]; intro l h1 h2
                    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
                  rw [hpart, Finset.sum_union hdisj]
                  congr 1
                  · -- Special steps sum
                    have hrew : ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => l.val < H),
                          (if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) =
                        ∑ _l ∈ Finset.univ.filter (fun l : Fin (s' b) => l.val < H ∧ ω b l = true),
                          (u_spec_b * 2 ^ (boxh j smax + 2)) := by
                      rw [Finset.sum_filter, Finset.sum_filter]
                      refine Finset.sum_congr rfl fun l _ => ?_
                      by_cases hl : l.val < H
                      · by_cases hω : ω b l = true
                        · simp [hl, hω, hmid_spec l hl]
                        · simp [hl, hω]
                      · simp [hl]
                    rw [hrew, Finset.sum_const, smul_eq_mul, ← mul_assoc]
                  · -- Ordinary steps sum: rewrite via `hnat_slice` and swap sums
                    have hord_bij :
                        ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val),
                          (if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) =
                        ∑ idx : Fin ((T_b b).card - 1),
                          if ω b ⟨H + idx.val, by dsimp only [s']; omega⟩ then
                            ∑ r ∈ Finset.range (hi - lo),
                              if (p'.2 b ⟨H + idx.val, by dsimp only [s']; omega⟩).val.testBit (lo + r)
                              then 2 ^ r else 0
                          else 0 := by
                      symm
                      refine Finset.sum_bij (fun idx _ => (⟨H + idx.val, by dsimp only [s']; omega⟩ : Fin (s' b)))
                        (fun idx _ => by simp)
                        (fun i₁ _ i₂ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
                        (fun l hl => ⟨⟨l.val - H, by have := (Finset.mem_filter.mp hl).2; have := l.isLt; dsimp only [s'] at this; omega⟩,
                          Finset.mem_univ _, Fin.ext (by dsimp only; have := (Finset.mem_filter.mp hl).2; omega)⟩)
                        (fun idx _ => by split_ifs <;> simp [(hnat_slice _ lo hi hlo_le_hi).2])
                    rw [hord_bij]
                    have hite_sum : ∀ (p : Prop) [Decidable p] (s : Finset ℕ) (f : ℕ → ℕ),
                        (if p then ∑ r ∈ s, f r else 0) = ∑ r ∈ s, if p then f r else 0 :=
                      fun p _ s f => by split_ifs <;> simp
                    simp_rw [hite_sum]
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hr_lt : r < hi - lo := Finset.mem_range.mp hr
                    by_cases hD_r : D < r
                    · by_cases hord : ∃ idx : Fin ((T_b b).card - 1),
                          (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1
                      · set idx₀ := Classical.choose hord
                        have hidx₀ := Classical.choose_spec hord
                        rw [Finset.sum_eq_single idx₀]
                        · have hord_eval : ord_bits_b r =
                              (ω b ⟨H + idx₀.val, by dsimp only [s']; omega⟩ &&
                                (p'.2 b ⟨H + idx₀.val, by dsimp only [s']; omega⟩).val.testBit (lo + r)) := by
                            dsimp only [ord_bits_b]
                            rw [dif_pos (show D < r ∧ r < hi - lo from ⟨hD_r, hr_lt⟩), dif_pos hord]
                          rw [hord_eval]
                          by_cases hω : ω b ⟨H + idx₀.val, by dsimp only [s']; omega⟩ = true
                          · simp [hω]
                          · simp [hω]
                        · intro idx _ hne
                          have hres_ne : (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1 := by
                            intro heq
                            exact hne ((ordEquiv b).injective (Subtype.ext (hidx₀.symm.trans heq))).symm
                          have hfalse := hsucc'.2.2 idx (lo + r) (by omega) (by omega) (Or.inr hres_ne)
                          rw [hfalse]; simp
                        · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
                      · have hord_false : ord_bits_b r = false := by
                          dsimp only [ord_bits_b]
                          rw [dif_pos (show D < r ∧ r < hi - lo from ⟨hD_r, hr_lt⟩), dif_neg hord]
                        rw [hord_false, if_neg Bool.false_ne_true]
                        refine Finset.sum_eq_zero fun idx _ => ?_
                        have hres_ne : (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1 :=
                          fun heq => hord ⟨idx, heq⟩
                        have hfalse := hsucc'.2.2 idx (lo + r) (by omega) (by omega) (Or.inr hres_ne)
                        rw [hfalse]; simp
                    · have hord_false : ord_bits_b r = false := by
                        dsimp only [ord_bits_b]
                        rw [dif_neg (show ¬ (D < r ∧ r < hi - lo) by omega)]
                      rw [hord_false, if_neg Bool.false_ne_true]
                      refine Finset.sum_eq_zero fun idx _ => ?_
                      have hle_spec : lo + r ≤ start b + q * L := by
                        dsimp only [lo]; have hD_le : D ≤ start b := by dsimp only [start]; omega
                        omega
                      have hfalse := hsucc'.2.2 idx (lo + r) (by omega) (by omega) (Or.inl hle_spec)
                      rw [hfalse]; simp
                have htot_eq :
                    ((p'.1 b).val % 2 ^ hi +
                      ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ hi else 0) =
                    low_sum % 2 ^ lo + 2 ^ lo *
                      (low_sum / 2 ^ lo + (kSpec ω b * u_spec_b) * 2 ^ (boxh j smax + 2) +
                        ∑ r ∈ Finset.range (hi - lo), if ord_bits_b r then 2 ^ r else 0) := by
                  have h1 := (hnat_slice (p'.1 b).val lo hi hlo_le_hi).1
                  have h2 : ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ hi else 0) =
                      (∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ lo else 0) +
                      2 ^ lo * (∑ l : Fin (s' b), if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun l _ => ?_
                    split_ifs
                    · exact (hnat_slice (p'.2 b l).val lo hi hlo_le_hi).1
                    · simp
                  have hmod_div := Nat.mod_add_div low_sum (2 ^ lo)
                  rw [hmid_x, mul_zero, add_zero] at h1
                  rw [hsum_mid] at h2
                  dsimp only [low_sum] at hmod_div ⊢
                  linarith
                rw [htot_eq]
                have hpow_hi : 2 ^ hi = 2 ^ lo * 2 ^ (hi - lo) := by rw [← pow_add]; congr 1; omega
                rw [hpow_hi]
                have hmod_lt : low_sum % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (by positivity)
                have hS_lt := hiso.1
                have hmul := Nat.mul_le_mul_left (2 ^ lo) hS_lt
                rw [Nat.mul_succ] at hmul
                omega
              -- Both `xorSw p u` and `p` have carry `0` out of `hi`, and no bit in `[hi, cut_next)` is modified
              exact hcarry_step_same hi cut_next hhi_le hcut_le_m
                (by rw [hcarry_hi_zero (xorSw p u) (hxorSw_mem p hp u), hcarry_hi_zero p hp])
                hno_mod_tail
            · -- Unsuccessful packet `(b, q) ∉ R`: no bit in `[lo, cut_next)` is modified!
              have hlo_le_cut : lo ≤ cut_next := by
                have hlo_le_hi : lo ≤ hi := by
                  have hst_lt : start b + q * L < m b := by
                    dsimp only [numPkts] at hq_lt
                    split_ifs at hq_lt with hsm
                    · have hle : q ≤ (m b - start b - 1) / L := by omega
                      have := Nat.mul_le_mul_right L hle
                      have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                    · omega
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hq1 : (q + 1) * L = q * L + L := by ring
                  exact le_min (by omega) (by rw [hq1]; omega)
                exact le_trans hlo_le_hi hhi_le
              have hno_mod_lo : ∀ l : Fin (s' b), ∀ r, lo ≤ r → r < cut_next →
                  ((xorSw p u).2 b l).val.testBit r = (p.2 b l).val.testBit r := by
                intro l r hr_lo hr_hi
                by_cases hr_lt_hi : r < hi
                · have hr_lt : r < m b := lt_of_lt_of_le hr_lt_hi (min_le_left _ _)
                  dsimp only [xorSw, setSwWord]
                  rw [hbit_reconstruct (m b) _ r hr_lt, dif_pos hr_lt]
                  split_ifs with hl hex hact
                  · exfalso
                    set q' := Classical.choose hex
                    have hspec' := Classical.choose_spec hex
                    have hq'_lt := Classical.choose hspec'
                    have hq'_R := (Classical.choose_spec hspec').1
                    have hq'_pos := (Classical.choose_spec hspec').2
                    have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                    have hr_lt_sub : r < start b + (q + 1) * L - D := lt_of_lt_of_le hr_lt_hi (min_le_right _ _)
                    have hD_le : D ≤ start b := by dsimp only [start]; omega
                    have hq_eq : q' = q :=
                      nat_pkt_eq_of_sub hD_lt_L hg_lt_D hD_le hr_lo hr_lt_sub (le_of_eq hq'_pos.symm)
                        (le_trans (le_of_eq hq'_pos) (Nat.sub_le _ _))
                    have hv_eq : (⟨pktOffset b + Classical.choose hex,
                        by have := hpkt_lt_total b (Classical.choose hex) hq'_lt; omega⟩ : Fin (totalPkts + totalLen m)) = v_pkt := by
                      ext; dsimp only [v_pkt]; have hcq : Classical.choose hex = q := hq_eq; omega
                    exact hvR (hv_eq ▸ hq'_R)
                  · rfl
                  · exfalso
                    have h1 := hactive_blk b r _ hact.1 rfl hr_lt
                    have hr_lt_sub : r < start b + (q + 1) * L - D := lt_of_lt_of_le hr_lt_hi (min_le_right _ _)
                    have hlo_ge : start b + q * L ≤ r := by
                      by_contra hlt; push_neg at hlt
                      have hd1 : 1 ≤ start b + q * L - r := by omega
                      have hdD : start b + q * L - r ≤ D := by omega
                      have hgap := hr_gap b (start b + q * L - r) hd1 hdD
                      have hmemT : (b, ⟨r % L, Nat.mod_lt _ hL_pos⟩) ∈ T :=
                        hcol_blk b r _ (Finset.mem_filter.mp hact.1).2.2 rfl hr_lt
                      have hr_lt' := (r_spec b).isLt
                      have hmod_sp : (start b + q * L) % L = (r_spec b).val := by
                        dsimp only [start]
                        rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt']
                      have hmod : ((r_spec b).val + L - (start b + q * L - r)) % L = r % L := by
                        have hEq_mod : ((r_spec b).val + L - (start b + q * L - r)) % L =
                            (start b + q * L + L - (start b + q * L - r)) % L := by
                          rw [show (r_spec b).val + L - (start b + q * L - r) =
                                (r_spec b).val + (L - (start b + q * L - r)) by omega,
                              show start b + q * L + L - (start b + q * L - r) =
                                start b + q * L + (L - (start b + q * L - r)) by omega]
                          conv_lhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt']
                          conv_rhs => rw [Nat.add_mod, hmod_sp]
                        rw [hEq_mod, show start b + q * L + L - (start b + q * L - r) = r + L by omega,
                          Nat.add_mod_right]
                      have hpt_eq : (b, (⟨((r_spec b).val + boxL j smax - (start b + q * L - r)) % boxL j smax,
                          Nat.mod_lt _ (by dsimp only [L] at hL_pos; exact hL_pos)⟩ : Fin (boxL j smax))) =
                          (b, ⟨r % L, Nat.mod_lt _ hL_pos⟩) := Prod.ext rfl (Fin.ext hmod)
                      rw [hpt_eq] at hgap; exact hgap hmemT
                    have hq_eq : (r - start b) / L = q := by
                      have hq1 : (q + 1) * L = q * L + L := by ring
                      have hD_le : D ≤ start b := by dsimp only [start]; omega
                      rw [hq1] at hr_lt_sub
                      exact (Nat.div_eq_iff hL_pos).mpr ⟨by omega, by omega⟩
                    let i_r : Fin (totalLen m) := ⟨blockOffset m b + r, hpos_lt_total b r hr_lt⟩
                    have hblk_r : Classical.choose (exists_unique_block m i_r) = b :=
                      (exists_unique_block m i_r).unique
                        (Classical.choose_spec (exists_unique_block m i_r)).1
                        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hr_lt _⟩
                    have hu_eq : unitOf i_r = v_pkt := by
                      ext; simp only [unitOf, dif_pos hact.1, hblk_r, i_r, Nat.add_sub_cancel_left, hq_eq, v_pkt]
                    exact hvR (hu_eq ▸ hact.2.1)
                  · rfl
                · exact hno_mod_tail l r (by omega) hr_hi
              have hih := ih (by omega)
              simp only [hq_lt, ↓reduceIte] at hih
              exact hcarry_step_same lo cut_next hlo_le_cut hcut_le_m hih hno_mod_lo
        -- Now deduce the exact bit equation at `pos < m b`!
        -- Reduce to `S_u.testBit pos = xor (S_0.testBit pos) (A_lin ω u i == 1)`
        suffices hbit_eq : S_u.testBit pos = xor (S_0.testBit pos) (A_lin ω u i == 1) by
          rw [hbit_eq]
          have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
          cases S_0.testBit pos <;>
          · rcases hcases (A_lin ω u i) with hA | hA <;> rw [hA] <;> decide
        -- Helper: for any `c` with `pos < c`, `S.testBit pos = (sum % 2^c).testBit pos`
        have hS_mod : ∀ (f : Fin (s' b) → ℕ) (c : ℕ), pos < c →
            ((p.1 b).val + ∑ l : Fin (s' b), if ω b l then f l else 0).testBit pos =
            ((p.1 b).val % 2 ^ c + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c else 0).testBit pos := by
          intro f c hc
          have hmod_eq : ((p.1 b).val + ∑ l : Fin (s' b), if ω b l then f l else 0) % 2 ^ c =
              ((p.1 b).val % 2 ^ c + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c else 0) % 2 ^ c := by
            have hsum_mod : (∑ l : Fin (s' b), if ω b l then f l else 0) % 2 ^ c =
                (∑ l : Fin (s' b), if ω b l then f l % 2 ^ c else 0) % 2 ^ c := by
              rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
              congr 1; refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs <;> simp [Nat.mod_mod]
            conv_lhs => rw [Nat.add_mod, hsum_mod]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
          have h1 : (((p.1 b).val + ∑ l : Fin (s' b), if ω b l then f l else 0) % 2 ^ c).testBit pos =
              ((p.1 b).val + ∑ l : Fin (s' b), if ω b l then f l else 0).testBit pos := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hc, Bool.true_and]
          have h2 : (((p.1 b).val % 2 ^ c + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c else 0) % 2 ^ c).testBit pos =
              ((p.1 b).val % 2 ^ c + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c else 0).testBit pos := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hc, Bool.true_and]
          rw [← h1, hmod_eq, h2]
        -- Helper: if carry into `c₁` agrees and no bit in `[c₁, c₂)` is modified, `S_u.testBit pos = S_0.testBit pos` for `c₁ ≤ pos < c₂`
        have hbit_unchanged : ∀ (c₁ c₂ : ℕ), c₁ ≤ pos → pos < c₂ → c₂ ≤ m b →
            ((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val % 2 ^ c₁ else 0) / 2 ^ c₁ =
            ((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then (p.2 b l).val % 2 ^ c₁ else 0) / 2 ^ c₁ →
            (∀ l : Fin (s' b), ∀ r, c₁ ≤ r → r < c₂ →
              ((xorSw p u).2 b l).val.testBit r = (p.2 b l).val.testBit r) →
            S_u.testBit pos = S_0.testBit pos := by
          intro c₁ c₂ hlo_p hhi_p hc₂ hcarry1 hbits
          rw [hS_mod _ c₂ hhi_p, hS_mod _ c₂ hhi_p]
          -- Both sums equal `low % 2^c₁ + 2^c₁ * M` with the SAME `M`!
          have hnat_slice' : ∀ (a : ℕ), a % 2 ^ c₂ = a % 2 ^ c₁ + 2 ^ c₁ * ((a % 2 ^ c₂) / 2 ^ c₁) := fun a => by
            have hmod : (a % 2 ^ c₂) % 2 ^ c₁ = a % 2 ^ c₁ := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 (by omega))
            have hdiv := Nat.mod_add_div (a % 2 ^ c₂) (2 ^ c₁)
            rw [hmod] at hdiv; exact hdiv.symm
          have hmid_eq : ∀ l : Fin (s' b),
              (((xorSw p u).2 b l).val % 2 ^ c₂) / 2 ^ c₁ = ((p.2 b l).val % 2 ^ c₂) / 2 ^ c₁ := by
            intro l; apply Nat.eq_of_testBit_eq; intro r
            have hdiv_bit : ∀ x : ℕ, ((x % 2 ^ c₂) / 2 ^ c₁).testBit r = (x % 2 ^ c₂).testBit (c₁ + r) := fun x => by
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
            rw [hdiv_bit, hdiv_bit, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
            by_cases hr : c₁ + r < c₂
            · simp [hr, hbits l (c₁ + r) (by omega) hr]
            · simp [hr]
          have hbit_shift : ∀ (A B : ℕ), A < 2 ^ c₁ → (A + 2 ^ c₁ * B).testBit pos = B.testBit (pos - c₁) := by
            intro A B hA
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
            have hpow : 2 ^ pos = 2 ^ c₁ * 2 ^ (pos - c₁) := by rw [← pow_add]; congr 1; omega
            rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm (2 ^ c₁) B,
              Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add]
          have hdecomp : ∀ (f : Fin (s' b) → ℕ),
              ((p.1 b).val % 2 ^ c₂ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₂ else 0) =
              (((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) % 2 ^ c₁) +
              2 ^ c₁ * ((((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) / 2 ^ c₁) +
                (((p.1 b).val % 2 ^ c₂) / 2 ^ c₁ +
                  ∑ l : Fin (s' b), if ω b l then (f l % 2 ^ c₂) / 2 ^ c₁ else 0)) := by
            intro f
            have h1 := hnat_slice' (p.1 b).val
            have h2 : ∑ l : Fin (s' b), (if ω b l then f l % 2 ^ c₂ else 0) =
                (∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) +
                2 ^ c₁ * (∑ l : Fin (s' b), if ω b l then (f l % 2 ^ c₂) / 2 ^ c₁ else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun l _ => ?_
              split_ifs
              · exact hnat_slice' (f l)
              · simp
            have hmod_div := Nat.mod_add_div
              ((p.1 b).val % 2 ^ c₁ + ∑ l : Fin (s' b), if ω b l then f l % 2 ^ c₁ else 0) (2 ^ c₁)
            linarith
          rw [hdecomp (fun l => ((xorSw p u).2 b l).val), hdecomp (fun l => (p.2 b l).val),
              hbit_shift _ _ (Nat.mod_lt _ (by positivity)),
              hbit_shift _ _ (Nat.mod_lt _ (by positivity)), hcarry1]
          congr 2; congr 1
          exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [hmid_eq l]
        -- Case split on whether `pos` lies below `cut_0` or in some packet `q < numPkts b`!
        set cut0 := if 0 < numPkts b then start b - D else m b
        by_cases hpos_lt0 : pos < cut0
        · -- Below `cut0`: no bit `< cut0` is modified, and `A_lin ω u i = 0`
          have hA0 : A_lin ω u i = 0 := by
            simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk]
            by_cases hex : ∃ (q' : ℕ) (hq' : q' < numPkts b),
                (⟨pktOffset b + q', by have := hpkt_lt_total b q' hq'; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                start b + q' * L - boxG smax ≤ pos ∧ pos ≤ start b + q' * L
            · exfalso
              set q' := Classical.choose hex
              have hspec' := Classical.choose_spec hex
              have hq'_lt : q' < numPkts b := Classical.choose hspec'
              have hpos_ge : start b + q' * L - boxG smax ≤ pos := (Classical.choose_spec hspec').2.1
              have h0 : 0 < numPkts b := by omega
              dsimp only [cut0] at hpos_lt0; rw [if_pos h0] at hpos_lt0
              have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
              omega
            · rw [dif_neg hex]
              by_cases hi : i ∈ activeSet ∧ unitOf i ∈ R
              · rw [dif_pos hi]
                by_cases hord : ∃ idx : Fin ((T_b b).card - 1),
                    (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1
                · exfalso
                  have hge : start b ≤ pos := (hactive_in_pkt i hi.1).1
                  have hq_lt : (pos - start b) / L < numPkts b := (hactive_in_pkt i hi.1).2.2.1
                  have h0 : 0 < numPkts b := Nat.lt_of_le_of_lt (Nat.zero_le _) hq_lt
                  dsimp only [cut0] at hpos_lt0; rw [if_pos h0] at hpos_lt0; omega
                · rw [dif_neg hord]
              · rw [dif_neg hi]
          rw [hA0]
          simp only [show ((0 : ZMod 2) == 1) = false by rfl, Bool.xor_false]
          have hsame0 : ∀ l : Fin (s' b), ∀ r, 0 ≤ r → r < cut0 →
              ((xorSw p u).2 b l).val.testBit r = (p.2 b l).val.testBit r := by
            intro l r _ hr
            have hr_lt : r < m b := by
              dsimp only [cut0] at hr
              split_ifs at hr with h0
              · have hst : start b < m b := by dsimp only [numPkts] at h0; split_ifs at h0 <;> omega
                omega
              · exact hr
            dsimp only [xorSw, setSwWord]
            rw [hbit_reconstruct (m b) _ r hr_lt, dif_pos hr_lt]
            split_ifs with hl hex hact
            · exfalso
              set q' := Classical.choose hex
              have hspec' := Classical.choose_spec hex
              have hq'_lt : q' < numPkts b := Classical.choose hspec'
              have hq'_pos := (Classical.choose_spec hspec').2
              have h0 : 0 < numPkts b := by omega
              dsimp only [cut0] at hr; rw [if_pos h0] at hr
              have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
              omega
            · rfl
            · exfalso
              have hact_blk := hactive_blk b r _ hact.1 rfl hr_lt
              have hge : start b ≤ r := hact_blk.1
              have hq_lt : (r - start b) / L < numPkts b := hact_blk.2.2.1
              have h0 : 0 < numPkts b := Nat.lt_of_le_of_lt (Nat.zero_le _) hq_lt
              dsimp only [cut0] at hr; rw [if_pos h0] at hr; omega
            · rfl
          exact hbit_unchanged 0 cut0 (Nat.zero_le _) hpos_lt0 (by
            dsimp only [cut0]; split_ifs with h0
            · have hst : start b < m b := by dsimp only [numPkts] at h0; split_ifs at h0 <;> omega
              omega
            · exact le_rfl) (by simp [Nat.mod_one]) hsame0
        · -- `pos ≥ cut0`: so `0 < numPkts b` and `start b - D ≤ pos < m b`!
          have hnum_pos : 0 < numPkts b := by
            by_contra h0; push_neg at h0
            have h0' : numPkts b = 0 := by omega
            dsimp only [cut0] at hpos_lt0; rw [if_neg (by omega)] at hpos_lt0; omega
          have hpos_ge0 : start b - D ≤ pos := by
            dsimp only [cut0] at hpos_lt0; rw [if_pos hnum_pos] at hpos_lt0; omega
          set q := min (numPkts b - 1) ((pos + D - start b) / L)
          have hq_lt : q < numPkts b := by omega
          set lo := start b + q * L - D
          set hi := min (m b) (start b + (q + 1) * L - D)
          set cut_next := if q + 1 < numPkts b then start b + (q + 1) * L - D else m b
          have hlo_le_pos : lo ≤ pos := by
            have hq_le : q ≤ (pos + D - start b) / L := min_le_right _ _
            have h1 := Nat.mul_le_mul_right L hq_le
            have h2 := Nat.div_mul_le_self (pos + D - start b) L
            have hD_le : D ≤ start b := by dsimp only [start]; omega
            dsimp only [lo]; omega
          have hpos_lt_cut : pos < cut_next := by
            dsimp only [cut_next]
            split_ifs with hq1
            · have hq_eq : q = (pos + D - start b) / L := by omega
              have hdiv := Nat.lt_mul_div_succ (pos + D - start b) hL_pos
              have hD_le : D ≤ start b := by dsimp only [start]; omega
              have hq1_L : (q + 1) * L = q * L + L := by ring
              rw [← hq_eq, mul_comm L (q + 1), hq1_L] at hdiv
              omega
            · exact hpos_lt
          let v_pkt : Fin (totalPkts + totalLen m) :=
            ⟨pktOffset b + q, by have := hpkt_lt_total b q hq_lt; omega⟩
          by_cases hvR : v_pkt ∈ R
          · by_cases hpos_lt_hi : pos < hi
            · -- Inside successful packet `[lo, hi)`: apply `packet_sum_bit_isolation` to both `xorSw p u` and `p`!
              have hlo_le_hi : lo ≤ hi := le_trans hlo_le_pos (le_of_lt hpos_lt_hi)
              have hD_lt_len : D < hi - lo := by
                have hst_lt : start b + q * L < m b := by
                  dsimp only [numPkts] at hq_lt
                  split_ifs at hq_lt with hsm
                  · have hle : q ≤ (m b - start b - 1) / L := by omega
                    have := Nat.mul_le_mul_right L hle
                    have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                  · exact absurd hq_lt (Nat.not_lt_zero _)
                have hD_le : D ≤ start b := by dsimp only [start]; omega
                have hq1_L : (q + 1) * L = q * L + L := by ring
                have := hD_lt_L
                have : start b + q * L < hi := lt_min_iff.mpr ⟨hst_lt, by rw [hq1_L]; omega⟩
                omega
              have hkSpec_le_H : kSpec ω b ≤ H := by
                calc kSpec ω b ≤ (Finset.univ.filter (fun l : Fin (s' b) => l.val < H)).card :=
                      Finset.card_le_card (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.1⟩)
                  _ ≤ (Finset.range H).card :=
                      Finset.card_le_card_of_injOn (fun l => l.val)
                        (fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
                        (fun _ _ _ _ h => Fin.ext h)
                  _ = H := Finset.card_range H
              -- Bit formula for any `p' ∈ Fibre` at `pos ∈ [lo, hi)`
              have hpkt_bit : ∀ (p' : XH), p' ∈ Fibre →
                  let low_sum := (p'.1 b).val % 2 ^ lo +
                      ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ lo else 0
                  let u_spec_b : ℕ := if (p'.2 b ⟨0, lt_of_lt_of_le hH_pos (hs'_ge b)⟩).val.testBit
                      (start b + q * L - boxG smax) then 1 else 0
                  let ord_bits_b : ℕ → Bool := fun r =>
                    if hr : D < r ∧ r < hi - lo then
                      if hord : ∃ idx : Fin ((T_b b).card - 1),
                          (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 then
                        let idx := Classical.choose hord
                        ω b ⟨H + idx.val, by dsimp only [s']; omega⟩ &&
                          (p'.2 b ⟨H + idx.val, by dsimp only [s']; omega⟩).val.testBit (lo + r)
                      else false
                    else false
                  ((p'.1 b).val % 2 ^ hi +
                    ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ hi else 0).testBit pos =
                  if pos - lo < boxh j smax + 2 then
                    (low_sum / 2 ^ lo).testBit (pos - lo)
                  else if pos - lo ≤ D then
                    (kSpec ω b * u_spec_b).testBit (pos - lo - (boxh j smax + 2))
                  else
                    ord_bits_b (pos - lo) := by
                intro p' hp' low_sum u_spec_b ord_bits_b
                have hsucc' : isSucc b q (p'.1 b) (p'.2 b) := by
                  have hRp' : R_of p'.1 p'.2 = R := (Finset.mem_filter.mp hp').2
                  have hvmem : v_pkt ∈ R_of p'.1 p'.2 := hRp'.symm ▸ hvR
                  have hlt_tp : v_pkt.val < totalPkts := hpkt_lt_total b q hq_lt
                  have hv_val : v_pkt.val = pktOffset b + q := rfl
                  have hblk : Classical.choose (hex_pkt ⟨v_pkt.val, hlt_tp⟩) = b :=
                    (hex_pkt ⟨v_pkt.val, hlt_tp⟩).unique
                      (Classical.choose_spec (hex_pkt ⟨v_pkt.val, hlt_tp⟩)).1
                      ⟨by rw [hv_val]; exact Nat.le_add_right _ _,
                       by rw [hv_val]; exact Nat.add_lt_add_left hq_lt _⟩
                  have hq' : (⟨v_pkt.val, hlt_tp⟩ : Fin totalPkts).val - pktOffset b = q := by
                    change v_pkt.val - pktOffset b = q; rw [hv_val]; exact Nat.add_sub_cancel_left _ _
                  dsimp only [R_of] at hvmem
                  have hvmem' := (Finset.mem_filter.mp hvmem).2
                  rw [dif_pos hlt_tp] at hvmem'
                  generalize hb_eq : Classical.choose (hex_pkt ⟨v_pkt.val, hlt_tp⟩) = b₁ at hblk hvmem'
                  subst hblk
                  rw [hq'] at hvmem'
                  exact hvmem'
                have hcin_lt : low_sum / 2 ^ lo < 2 ^ boxh j smax := by
                  have hle_sum : low_sum < (s' b + 1) * 2 ^ lo := by
                    have h1 : (p'.1 b).val % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (by positivity)
                    have h2 : ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ lo else 0) ≤
                        s' b * (2 ^ lo - 1) := by
                      calc _ ≤ ∑ _l : Fin (s' b), (2 ^ lo - 1) := by
                            apply Finset.sum_le_sum; intro l _
                            split_ifs
                            · have := Nat.mod_lt (p'.2 b l).val (by positivity : 0 < 2 ^ lo); omega
                            · omega
                        _ = s' b * (2 ^ lo - 1) := by simp
                    have hpos1 : 1 ≤ 2 ^ lo := Nat.one_le_pow lo 2 (by norm_num)
                    calc low_sum ≤ (2 ^ lo - 1) + s' b * (2 ^ lo - 1) := by omega
                      _ = (s' b + 1) * (2 ^ lo - 1) := by ring
                      _ < (s' b + 1) * 2 ^ lo := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
                  have hdiv_le : low_sum / 2 ^ lo < s' b + 1 := Nat.div_lt_of_lt_mul (by linarith)
                  have hs_lt : s' b + 1 ≤ boxh j smax := by have := hs'_le b; unfold boxh; omega
                  exact lt_of_lt_of_le (lt_of_lt_of_le hdiv_le hs_lt) (le_of_lt Nat.lt_two_pow_self)
                have hiso := packet_sum_bit_isolation (g := boxG smax) (h := boxh j smax)
                  (D := D) (len := hi - lo) rfl hD_lt_len (low_sum / 2 ^ lo) (kSpec ω b) u_spec_b
                  hcin_lt hkSpec_le_H (by dsimp only [u_spec_b]; split_ifs <;> omega)
                  ord_bits_b (fun r hr => by dsimp only [ord_bits_b]; rw [dif_neg (by omega)])
                  (fun r hr => by dsimp only [ord_bits_b]; rw [dif_neg (by omega)])
                -- Same decomposition of `hi_sum = low_sum % 2^lo + 2^lo * S_pkt`
                have hnat_bit_sum' : ∀ (N : ℕ) (f : ℕ → Bool) (r : ℕ),
                    (∑ k ∈ Finset.range N, if f k then 2 ^ k else 0).testBit r =
                      if r < N then f r else false := nat_testBit_range_sum
                have hslice_eq : ∀ a : ℕ,
                    a % 2 ^ hi = a % 2 ^ lo + 2 ^ lo * ((a % 2 ^ hi) / 2 ^ lo) ∧
                    (a % 2 ^ hi) / 2 ^ lo =
                      ∑ r ∈ Finset.range (hi - lo), if a.testBit (lo + r) then 2 ^ r else 0 := by
                  intro a; constructor
                  · have hmod := Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 hlo_le_hi)
                    have hdiv := Nat.mod_add_div (a % 2 ^ hi) (2 ^ lo); rw [hmod] at hdiv; exact hdiv.symm
                  · apply Nat.eq_of_testBit_eq; intro r; rw [hnat_bit_sum']
                    have hdiv_bit : ((a % 2 ^ hi) / 2 ^ lo).testBit r = (a % 2 ^ hi).testBit (lo + r) := by
                      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
                    rw [hdiv_bit, Nat.testBit_mod_two_pow]
                    by_cases hr : r < hi - lo
                    · simp [hr, show lo + r < hi by omega]
                    · simp [hr, show ¬ (lo + r < hi) by omega]
                have hmid_x : ((p'.1 b).val % 2 ^ hi) / 2 ^ lo = 0 := by
                  rw [(hslice_eq _).2]
                  exact Finset.sum_eq_zero fun r hr => by
                    rw [hsucc'.1 (lo + r) (by omega) (by have := Finset.mem_range.mp hr; omega)]; simp
                have hmid_spec : ∀ l : Fin (s' b), l.val < H →
                    ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo = u_spec_b * 2 ^ (boxh j smax + 2) := by
                  intro l hl; rw [(hslice_eq _).2]
                  have hr0_mem : boxh j smax + 2 ∈ Finset.range (hi - lo) := by
                    rw [Finset.mem_range]; unfold D boxD at hD_lt_len; omega
                  rw [Finset.sum_eq_single (boxh j smax + 2)]
                  · have hpos_eq : lo + (boxh j smax + 2) = start b + q * L - boxG smax := by
                      dsimp only [lo, D, boxD]
                      have hD_le : boxG smax + boxh j smax + 2 ≤ start b := by
                        have hDL := hD_lt_L
                        dsimp only [D, boxD] at hDL; dsimp only [start]; omega
                      omega
                    rw [hpos_eq, (hsucc'.2.1 l hl).2]; dsimp only [u_spec_b]; split_ifs <;> simp
                  · intro r hr hne
                    have hpos_ne : lo + r ≠ start b + q * L - boxG smax := by
                      dsimp only [lo, D, boxD]; intro heq
                      have hD_le : boxG smax + boxh j smax + 2 ≤ start b := by
                        have hDL := hD_lt_L
                        dsimp only [D, boxD] at hDL; dsimp only [start]; omega
                      omega
                    rw [(hsucc'.2.1 l hl).1 (lo + r) (by omega)
                      (by have := Finset.mem_range.mp hr; omega) hpos_ne]; simp
                  · intro hnot; exact absurd hr0_mem hnot
                have hsum_mid :
                    (∑ l : Fin (s' b), if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) =
                    (kSpec ω b * u_spec_b) * 2 ^ (boxh j smax + 2) +
                    ∑ r ∈ Finset.range (hi - lo), if ord_bits_b r then 2 ^ r else 0 := by
                  have hpart : (Finset.univ : Finset (Fin (s' b))) =
                      Finset.univ.filter (fun l : Fin (s' b) => l.val < H) ∪
                      Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val) := by
                    ext l; simp; omega
                  have hdisj : Disjoint (Finset.univ.filter (fun l : Fin (s' b) => l.val < H))
                      (Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val)) := by
                    rw [Finset.disjoint_left]; intro l h1 h2
                    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
                  rw [hpart, Finset.sum_union hdisj]
                  congr 1
                  · have hrew : ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => l.val < H),
                          (if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) =
                        ∑ _l ∈ Finset.univ.filter (fun l : Fin (s' b) => l.val < H ∧ ω b l = true),
                          (u_spec_b * 2 ^ (boxh j smax + 2)) := by
                      rw [Finset.sum_filter, Finset.sum_filter]
                      refine Finset.sum_congr rfl fun l _ => ?_
                      by_cases hl : l.val < H
                      · by_cases hω : ω b l = true
                        · simp [hl, hω, hmid_spec l hl]
                        · simp [hl, hω]
                      · simp [hl]
                    rw [hrew, Finset.sum_const, smul_eq_mul, ← mul_assoc]
                  · have hord_bij :
                        ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val),
                          (if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) =
                        ∑ idx : Fin ((T_b b).card - 1),
                          if ω b ⟨H + idx.val, by dsimp only [s']; omega⟩ then
                            ∑ r ∈ Finset.range (hi - lo),
                              if (p'.2 b ⟨H + idx.val, by dsimp only [s']; omega⟩).val.testBit (lo + r)
                              then 2 ^ r else 0
                          else 0 := by
                      symm
                      refine Finset.sum_bij (fun idx _ => (⟨H + idx.val, by dsimp only [s']; omega⟩ : Fin (s' b)))
                        (fun idx _ => by simp)
                        (fun i₁ _ i₂ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
                        (fun l hl => ⟨⟨l.val - H, by have := (Finset.mem_filter.mp hl).2; have := l.isLt; dsimp only [s'] at this; omega⟩,
                          Finset.mem_univ _, Fin.ext (by dsimp only; have := (Finset.mem_filter.mp hl).2; omega)⟩)
                        (fun idx _ => by split_ifs <;> simp [(hslice_eq _).2])
                    rw [hord_bij]
                    have hite_sum : ∀ (p : Prop) [Decidable p] (s : Finset ℕ) (f : ℕ → ℕ),
                        (if p then ∑ r ∈ s, f r else 0) = ∑ r ∈ s, if p then f r else 0 :=
                      fun p _ s f => by split_ifs <;> simp
                    simp_rw [hite_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun r hr => ?_
                    have hr_lt : r < hi - lo := Finset.mem_range.mp hr
                    by_cases hD_r : D < r
                    · by_cases hord : ∃ idx : Fin ((T_b b).card - 1),
                          (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1
                      · set idx₀ := Classical.choose hord
                        have hidx₀ := Classical.choose_spec hord
                        rw [Finset.sum_eq_single idx₀]
                        · have hord_eval : ord_bits_b r =
                              (ω b ⟨H + idx₀.val, by dsimp only [s']; omega⟩ &&
                                (p'.2 b ⟨H + idx₀.val, by dsimp only [s']; omega⟩).val.testBit (lo + r)) := by
                            dsimp only [ord_bits_b]
                            rw [dif_pos (show D < r ∧ r < hi - lo from ⟨hD_r, hr_lt⟩), dif_pos hord]
                          rw [hord_eval]
                          by_cases hω : ω b ⟨H + idx₀.val, by dsimp only [s']; omega⟩ = true
                          · simp [hω]
                          · simp [hω]
                        · intro idx _ hne
                          have hres_ne : (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1 := by
                            intro heq; exact hne ((ordEquiv b).injective (Subtype.ext (hidx₀.symm.trans heq))).symm
                          have hfalse := hsucc'.2.2 idx (lo + r) (by omega) (by omega) (Or.inr hres_ne)
                          rw [hfalse]; simp
                        · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
                      · have hord_false : ord_bits_b r = false := by
                          dsimp only [ord_bits_b]
                          rw [dif_pos (show D < r ∧ r < hi - lo from ⟨hD_r, hr_lt⟩), dif_neg hord]
                        rw [hord_false, if_neg Bool.false_ne_true]
                        refine Finset.sum_eq_zero fun idx _ => ?_
                        have hres_ne : (⟨(lo + r) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1 :=
                          fun heq => hord ⟨idx, heq⟩
                        have hfalse := hsucc'.2.2 idx (lo + r) (by omega) (by omega) (Or.inr hres_ne)
                        rw [hfalse]; simp
                    · have hord_false : ord_bits_b r = false := by
                        dsimp only [ord_bits_b]
                        rw [dif_neg (show ¬ (D < r ∧ r < hi - lo) by omega)]
                      rw [hord_false, if_neg Bool.false_ne_true]
                      refine Finset.sum_eq_zero fun idx _ => ?_
                      have hle_spec : lo + r ≤ start b + q * L := by
                        dsimp only [lo]; have hD_le : D ≤ start b := by dsimp only [start]; omega
                        omega
                      have hfalse := hsucc'.2.2 idx (lo + r) (by omega) (by omega) (Or.inl hle_spec)
                      rw [hfalse]; simp
                have htot_eq :
                    ((p'.1 b).val % 2 ^ hi +
                      ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ hi else 0) =
                    low_sum % 2 ^ lo + 2 ^ lo *
                      (low_sum / 2 ^ lo + (kSpec ω b * u_spec_b) * 2 ^ (boxh j smax + 2) +
                        ∑ r ∈ Finset.range (hi - lo), if ord_bits_b r then 2 ^ r else 0) := by
                  have h1 := (hslice_eq (p'.1 b).val).1
                  have h2 : ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ hi else 0) =
                      (∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ lo else 0) +
                      2 ^ lo * (∑ l : Fin (s' b), if ω b l then ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo else 0) := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun l _ => ?_
                    split_ifs
                    · exact (hslice_eq (p'.2 b l).val).1
                    · simp
                  have hmod_div := Nat.mod_add_div low_sum (2 ^ lo)
                  rw [hmid_x, mul_zero, add_zero] at h1; rw [hsum_mid] at h2
                  dsimp only [low_sum] at hmod_div ⊢; linarith
                rw [htot_eq]
                have hbit_shift : ∀ (A B : ℕ), A < 2 ^ lo → (A + 2 ^ lo * B).testBit pos = B.testBit (pos - lo) := by
                  intro A B hA
                  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
                  have hpow : 2 ^ pos = 2 ^ lo * 2 ^ (pos - lo) := by rw [← pow_add]; congr 1; omega
                  rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm (2 ^ lo) B,
                    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add]
                rw [hbit_shift _ _ (Nat.mod_lt _ (by positivity))]
                split_ifs with h1 h2
                · exact hiso.2.1 (pos - lo) h1
                · exact hiso.2.2.1 (pos - lo) (by omega) h2
                · exact hiso.2.2.2 (pos - lo) (by omega) (by omega)
              -- Now apply `hpkt_bit` to `xorSw p u` and `p`!
              rw [hS_mod _ hi hpos_lt_hi, hS_mod _ hi hpos_lt_hi,
                  hpkt_bit (xorSw p u) (hxorSw_mem p hp u), hpkt_bit p hp]
              by_cases h1 : pos - lo < boxh j smax + 2
              · rw [if_pos h1, if_pos h1]
                -- `pos - lo < h + 2`: carry bits agree by `hcarry_agree q`, and `A_lin ω u i = 0`!
                have hcarry_q := hcarry_agree q (le_of_lt hq_lt)
                simp only [hq_lt, ↓reduceIte] at hcarry_q
                have hA0 : A_lin ω u i = 0 := by
                  simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk]
                  have hnot_hex : ¬ (∃ (q' : ℕ) (hq' : q' < numPkts b),
                      (⟨pktOffset b + q', by have := hpkt_lt_total b q' hq'; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                      start b + q' * L - boxG smax ≤ pos ∧ pos ≤ start b + q' * L) := by
                    rintro ⟨q', hq', _, hge', hle'⟩
                    have hD_le : D ≤ start b := by dsimp only [start]; omega
                    have hD_def : D = boxG smax + boxh j smax + 2 := rfl
                    have hpos_lt_sp : pos < start b + q * L - boxG smax := by dsimp only [lo] at h1; omega
                    have hq_eq : q' = q := by
                      have hpos_lt_sub : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hpos_lt_hi (min_le_right _ _)
                      exact nat_pkt_eq_of_sub hD_lt_L (by dsimp only [D]; unfold boxD boxh boxG; omega) hD_le
                        (by dsimp only [lo] at hlo_le_pos; omega) hpos_lt_sub hge' hle'
                    subst hq_eq; omega
                  rw [dif_neg hnot_hex]
                  by_cases hi' : i ∈ activeSet ∧ unitOf i ∈ R
                  · rw [dif_pos hi']
                    by_cases hord : ∃ idx : Fin ((T_b b).card - 1),
                        (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1
                    · rw [dif_pos hord]
                      exfalso
                      have hact := hactive_in_pkt i hi'.1
                      have hg_pos : 0 < boxG smax := by unfold boxG; positivity
                      have hD_le : D ≤ start b := le_trans (le_of_lt hD_lt_L) (by dsimp only [start]; omega)
                      have hD_def : D = boxG smax + boxh j smax + 2 := rfl
                      have hD_le_q : D ≤ start b + q * L := le_trans hD_le (Nat.le_add_right _ _)
                      have hpos_lt_sp : pos < start b + q * L := by
                        dsimp only [lo] at h1
                        have : pos - (start b + q * L - D) < boxh j smax + 2 := h1
                        omega
                      have hq_act : (pos - start b) / L = q := by
                        have hpos_ge : start b ≤ pos := hact.1
                        have hpos_lt_sub : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hpos_lt_hi (min_le_right _ _)
                        have hd1 : 1 ≤ start b + q * L - pos := by omega
                        have hdD : start b + q * L - pos ≤ D := by dsimp only [lo] at hlo_le_pos; omega
                        have hgap := hr_gap b (start b + q * L - pos) hd1 hdD
                        have hmemT : (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T := by
                          simpa [colOf, b, pos] using (Finset.mem_filter.mp hi'.1).2.2
                        have hr_lt' := (r_spec b).isLt
                        have hmod_sp : (start b + q * L) % L = (r_spec b).val := by
                          dsimp only [start]
                          rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt']
                        have hmod : ((r_spec b).val + L - (start b + q * L - pos)) % L = pos % L := by
                          have hEq_mod : ((r_spec b).val + L - (start b + q * L - pos)) % L =
                              (start b + q * L + L - (start b + q * L - pos)) % L := by
                            rw [show (r_spec b).val + L - (start b + q * L - pos) =
                                  (r_spec b).val + (L - (start b + q * L - pos)) by omega,
                                show start b + q * L + L - (start b + q * L - pos) =
                                  start b + q * L + (L - (start b + q * L - pos)) by omega]
                            conv_lhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt']
                            conv_rhs => rw [Nat.add_mod, hmod_sp]
                          rw [hEq_mod, show start b + q * L + L - (start b + q * L - pos) = pos + L by omega,
                            Nat.add_mod_right]
                        have hpt_eq : (b, (⟨((r_spec b).val + boxL j smax - (start b + q * L - pos)) % boxL j smax,
                            Nat.mod_lt _ (by dsimp only [L] at hL_pos; exact hL_pos)⟩ : Fin (boxL j smax))) =
                            (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) := Prod.ext rfl (Fin.ext hmod)
                        rw [hpt_eq] at hgap; exact absurd hmemT hgap
                      have hact_lo : start b + (pos - start b) / L * L ≤ pos := hact.2.2.2.1
                      rw [hq_act] at hact_lo; omega
                    · rw [dif_neg hord]
                  · rw [dif_neg hi']
                rw [hA0]
                have hcarry_q' : (((xorSw p u).1 b).val % 2 ^ lo +
                      ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val % 2 ^ lo else 0) / 2 ^ lo =
                    ((p.1 b).val % 2 ^ lo +
                      ∑ l : Fin (s' b), if ω b l then (p.2 b l).val % 2 ^ lo else 0) / 2 ^ lo := hcarry_q
                rw [hcarry_q']; simp [show ((0 : ZMod 2) == 1) = false by rfl]
              · by_cases h2 : pos - lo ≤ D
                · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]
                  -- `h + 2 ≤ pos - lo ≤ D`, i.e., `start b + q*L - g ≤ pos ≤ start b + q*L`: special lane!
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hD_def : D = boxG smax + boxh j smax + 2 := rfl
                  have hpos_in : start b + q * L - boxG smax ≤ pos ∧ pos ≤ start b + q * L := by
                    dsimp only [lo] at h1 h2; omega
                  have hex_sp : ∃ (q' : ℕ) (hq' : q' < numPkts b),
                      (⟨pktOffset b + q', by have := hpkt_lt_total b q' hq'; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                      start b + q' * L - boxG smax ≤ pos ∧ pos ≤ start b + q' * L :=
                    ⟨q, hq_lt, hvR, hpos_in.1, hpos_in.2⟩
                  -- Uniqueness of `q'` in `hex_sp`
                  have hq'_eq : Classical.choose hex_sp = q := by
                    have hspec := Classical.choose_spec hex_sp
                    have hbounds := (Classical.choose_spec hspec).2
                    have hg_lt_L : boxG smax < L := lt_trans (by dsimp only [D]; unfold boxD boxh boxG; omega) hD_lt_L
                    have hst_lt : start b + q * L < m b := by
                      dsimp only [numPkts] at hq_lt; split_ifs at hq_lt with hsm
                      · have hle : q ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle; have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · omega
                    have hD_le : D ≤ start b := by dsimp only [start]; omega
                    have hpos_lt' : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hpos_lt_hi (min_le_right _ _)
                    exact nat_pkt_eq_of_sub hD_lt_L (by dsimp only [D]; unfold boxD boxh boxG; omega) hD_le
                      (by dsimp only [lo] at h1; omega) hpos_lt' hbounds.1 hbounds.2
                  -- Evaluate `u_spec_b (xorSw p u)` vs `u_spec_b p`
                  set pos_sw := start b + q * L - boxG smax
                  have hpos_sw_lt : pos_sw < m b := by
                    have hst_lt : start b + q * L < m b := by
                      dsimp only [numPkts] at hq_lt
                      split_ifs at hq_lt with hsm
                      · have hle : q ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · omega
                    omega
                  have hu_xor : ((xorSw p u).2 b ⟨0, lt_of_lt_of_le hH_pos (hs'_ge b)⟩).val.testBit pos_sw =
                      xor ((p.2 b ⟨0, lt_of_lt_of_le hH_pos (hs'_ge b)⟩).val.testBit pos_sw)
                        (u (specBitOf b q hq_lt) == 1) := by
                    dsimp only [xorSw, setSwWord]
                    rw [hbit_reconstruct (m b) _ pos_sw hpos_sw_lt, dif_pos hpos_sw_lt, dif_pos hH_pos]
                    have hex0 : ∃ (q' : ℕ) (hq' : q' < numPkts b),
                        (⟨pktOffset b + q', by have := hpkt_lt_total b q' hq'; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                        pos_sw = start b + q' * L - boxG smax := ⟨q, hq_lt, hvR, rfl⟩
                    rw [dif_pos hex0]
                    have hq0 : Classical.choose hex0 = q := by
                      have h2' := (Classical.choose_spec (Classical.choose_spec hex0)).2
                      have hg_le : boxG smax ≤ start b := by dsimp only [start]; omega
                      by_contra hne
                      rcases lt_or_gt_of_ne hne with hlt | hgt
                      · have hm := Nat.mul_le_mul_right L (hlt : Classical.choose hex0 + 1 ≤ q)
                        have hq1 : (Classical.choose hex0 + 1) * L = Classical.choose hex0 * L + L := by ring
                        rw [hq1] at hm; omega
                      · have hm := Nat.mul_le_mul_right L (hgt : q + 1 ≤ Classical.choose hex0)
                        have hq1 : (q + 1) * L = q * L + L := by ring
                        rw [hq1] at hm; omega
                    have harg : u (specBitOf b (Classical.choose hex0) (Classical.choose (Classical.choose_spec hex0))) =
                        u (specBitOf b q hq_lt) :=
                      congrArg u (Fin.ext (by dsimp only [specBitOf]; rw [hq0]))
                    rw [harg]
                  -- 1-line XOR-bit identity for `k * (if xor b₀ b₁ then 1 else 0)`
                  have hxor_mul : ∀ (k r : ℕ) (b₀ b₁ : Bool),
                      (k * (if xor b₀ b₁ then 1 else 0)).testBit r =
                      xor ((k * (if b₀ then 1 else 0)).testBit r) (if k.testBit r then b₁ else false) := by
                    intro k r b₀ b₁; cases b₀ <;> cases b₁ <;> simp
                  rw [hu_xor, hxor_mul]
                  congr 1
                  have hr_eq : pos - lo - (boxh j smax + 2) = pos - (start b + q * L - boxG smax) := by
                    dsimp only [lo]; omega
                  dsimp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [dif_pos hex_sp]
                  have hspec_eq : specBitOf b (Classical.choose hex_sp) (Classical.choose (Classical.choose_spec hex_sp)) =
                      specBitOf b q hq_lt := Fin.ext (by dsimp only [specBitOf]; rw [hq'_eq])
                  rw [hspec_eq, hq'_eq, ← hr_eq]
                  change (if (kSpec ω b).testBit (pos - lo - (boxh j smax + 2)) = true then u (specBitOf b q hq_lt) == 1 else false) =
                    ((if (kSpec ω b).testBit (pos - lo - (boxh j smax + 2)) = true then u (specBitOf b q hq_lt) else 0) == 1)
                  by_cases hkb : (kSpec ω b).testBit (pos - lo - (boxh j smax + 2)) = true <;> simp [hkb]
                · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
                  -- `D < pos - lo < hi - lo`, i.e., `start b + q*L < pos < hi`: ordinary lane!
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hpos_gt_sp : start b + q * L < pos := by dsimp only [lo] at h2; omega
                  have hnot_hex : ¬ (∃ (q' : ℕ) (hq' : q' < numPkts b),
                      (⟨pktOffset b + q', by have := hpkt_lt_total b q' hq'; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                      start b + q' * L - boxG smax ≤ pos ∧ pos ≤ start b + q' * L) := by
                    rintro ⟨q', hq', _, hge', hle'⟩
                    have hpos_lt_sub : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hpos_lt_hi (min_le_right _ _)
                    have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                    exact absurd (nat_pkt_eq_of_sub hD_lt_L hg_lt_D hD_le (by dsimp only [lo] at hlo_le_pos; omega)
                      hpos_lt_sub hge' hle') (fun h => by subst h; omega)
                  simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [dif_neg hnot_hex]
                  have hlo_add : lo + (pos - lo) = pos := by omega
                  have hrg_lo : D < pos - lo ∧ pos - lo < hi - lo := by omega
                  rw [dif_pos hrg_lo, dif_pos hrg_lo]
                  simp_rw [hlo_add]
                  by_cases hord : ∃ idx : Fin ((T_b b).card - 1),
                      (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1
                  · rw [dif_pos hord, dif_pos hord]
                    set idx := Classical.choose hord
                    have hidx := Classical.choose_spec hord
                    have hidx_ch : ∀ h : ∃ idx : Fin ((T_b b).card - 1),
                        (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1, Classical.choose h = idx :=
                      fun h => (ordEquiv b).injective (Subtype.ext ((Classical.choose_spec h).symm.trans hidx))
                    -- Show `i ∈ activeSet ∧ unitOf i ∈ R`!
                    have hi_act : i ∈ activeSet := by
                      rw [Finset.mem_filter]
                      refine ⟨Finset.mem_univ _, ?_, ?_⟩
                      · simp only [S_pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
                        change start b ≤ pos; omega
                      · have hmemT : (b, (ordEquiv b idx).1) ∈ T :=
                          (Finset.mem_filter.mp (ordEquiv b idx).2.1).2
                        change (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T
                        rw [hidx]; exact hmemT
                    have hq_div : (pos - start b) / L = q := by
                      have hpos_lt_sub : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hpos_lt_hi (min_le_right _ _)
                      have hq1_L : (q + 1) * L = q * L + L := by ring
                      rw [hq1_L] at hpos_lt_sub
                      exact (Nat.div_eq_iff hL_pos).mpr ⟨by omega, by omega⟩
                    have hi_uR : unitOf i ∈ R := by
                      have hu_eq : unitOf i = v_pkt := by
                        ext; simp only [unitOf, dif_pos hi_act, b, pos, hq_div, v_pkt]
                      rwa [hu_eq]
                    rw [dif_pos ⟨hi_act, hi_uR⟩]; rw [dif_pos hord]
                    -- Evaluate `(xorSw p u).2 b (H + idx)` at `pos`
                    have hbit_ord : ((xorSw p u).2 b ⟨H + idx.val, by dsimp only [s']; omega⟩).val.testBit pos =
                        xor ((p.2 b ⟨H + idx.val, by dsimp only [s']; omega⟩).val.testBit pos) (u i == 1) := by
                      dsimp only [xorSw, setSwWord]
                      rw [hbit_reconstruct (m b) _ pos hpos_lt, dif_pos hpos_lt, dif_neg (by omega)]
                      have hi_glob_eq : (⟨blockOffset m b + pos, by
                        have hbm : blockOffset m b + m b ≤ totalLen m := by
                          unfold blockOffset totalLen
                          have hnot : b ∉ Finset.univ.filter (fun c : Fin t => c.val < b.val) := by simp
                          rw [add_comm, ← Finset.sum_insert hnot]
                          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                        omega⟩ : Fin (totalLen m)) = i := Fin.ext (by dsimp only [pos]; omega)
                      have hidx_eq : (⟨H + idx.val - H, by omega⟩ : Fin ((T_b b).card - 1)) = idx :=
                        Fin.ext (by dsimp only; omega)
                      rw [dif_pos ⟨by simpa [hi_glob_eq] using hi_act,
                                   by simpa [hi_glob_eq] using hi_uR,
                                   by simpa [hidx_eq] using hidx⟩, hi_glob_eq]
                    rw [hbit_ord]
                    have hidx_lhs : ∀ h : ∃ idx : Fin ((T_b b).card - 1),
                        (⟨(lo + (pos - lo)) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1, Classical.choose h = idx :=
                      fun h => (ordEquiv b).injective (Subtype.ext ((Classical.choose_spec h).symm.trans (by simpa [hlo_add] using hidx)))
                    simp_rw [hidx_ch]
                    cases ω b ⟨H + idx.val, by dsimp only [s']; omega⟩ <;> simp
                  · simp only [dif_neg hord]
                    split_ifs with hi'
                    · first | rfl | simp | simp [show ((0 : ZMod 2) == 1) = false by rfl]
                    · simp
            · -- `v_pkt ∈ R` and `hi ≤ pos < cut_next`: carry out of `hi` is 0 for both, no bit modified, `A_lin ω u i = 0`
              have hA0 : A_lin ω u i = 0 := by
                simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk]
                split_ifs with hex hi' hord
                · exfalso
                  set q' := Classical.choose hex
                  have hspec' := Classical.choose_spec hex
                  have hq'_lt : q' < numPkts b := Classical.choose hspec'
                  have hbounds := (Classical.choose_spec hspec').2
                  have hq1_not : ¬ (q + 1 < numPkts b) := by
                    intro hq1
                    have hst1 : start b + (q + 1) * L < m b := by
                      dsimp only [numPkts] at hq1; split_ifs at hq1 with hsm
                      · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · exact absurd hq1 (Nat.not_lt_zero _)
                    have hhi_cut : hi = start b + (q + 1) * L - D := min_eq_right (by omega)
                    dsimp only [cut_next] at hpos_lt_cut; rw [if_pos hq1] at hpos_lt_cut; omega
                  dsimp only [cut_next] at hpos_lt_cut; rw [if_neg hq1_not] at hpos_lt_cut
                  have hsub_le_pos : start b + (q + 1) * L - D ≤ pos := by
                    by_contra hlt; push_neg at hlt
                    have : hi = m b := min_eq_left (by omega)
                    omega
                  have hq'_le : q' ≤ q := by omega
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hm := Nat.mul_le_mul_right L hq'_le
                  have hq1 : (q + 1) * L = q * L + L := by ring
                  have hstep : start b + q' * L < start b + (q * L + L) - D :=
                    calc start b + q' * L ≤ start b + q * L := Nat.add_le_add_left hm _
                      _ < start b + q * L + (L - D) := Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hD_lt_L)
                      _ = start b + (q * L + L) - D := by
                          rw [← Nat.add_sub_assoc (le_of_lt hD_lt_L), add_assoc]
                  rw [hq1] at hsub_le_pos
                  exact absurd (le_trans hsub_le_pos hbounds.2) (not_le_of_gt hstep)
                · rfl
                · exfalso
                  have hi' : i ∈ activeSet ∧ unitOf i ∈ R := by assumption
                  have hact := hactive_in_pkt i hi'.1
                  have hq'_lt : (pos - start b) / L < numPkts b := hact.2.2.1
                  have hq1_not : ¬ (q + 1 < numPkts b) := by
                    intro hq1
                    have hst1 : start b + (q + 1) * L < m b := by
                      dsimp only [numPkts] at hq1; split_ifs at hq1 with hsm
                      · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · exact absurd hq1 (Nat.not_lt_zero _)
                    have hhi_cut : hi = start b + (q + 1) * L - D := min_eq_right (by omega)
                    dsimp only [cut_next] at hpos_lt_cut; rw [if_pos hq1] at hpos_lt_cut; omega
                  dsimp only [cut_next] at hpos_lt_cut; rw [if_neg hq1_not] at hpos_lt_cut
                  have hsub_le_pos : start b + (q + 1) * L - D ≤ pos := by
                    by_contra hlt; push_neg at hlt
                    have : hi = m b := min_eq_left (by omega)
                    omega
                  have hq'_le : (pos - start b) / L ≤ q := by omega
                  have hr_lt_sub : pos < start b + ((pos - start b) / L + 1) * L - D :=
                    lt_of_lt_of_le hact.2.2.2.2 (min_le_right _ _)
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hqm1 : ((pos - start b) / L + 1) * L = (pos - start b) / L * L + L := by ring
                  have hq1 : (q + 1) * L = q * L + L := by ring
                  have hm := Nat.mul_le_mul_right L hq'_le
                  rw [hqm1] at hr_lt_sub; rw [hq1] at hsub_le_pos
                  omega
                · rfl
                · rfl
                · rfl
              rw [hA0]; simp only [show ((0 : ZMod 2) == 1) = false by rfl, Bool.xor_false]
              -- Carry out of `hi` is 0 for both `xorSw p u` and `p` (via `hcarry_agree`? No: `q + 1 = numPkts b`,
              -- so use the same `hcarry_hi_zero`? Better: `hi_sum < 2^hi` follows directly from `hbit_unchanged`
              -- once we know carry out of `hi` agrees, which is 0 = 0!)
              have hcarry_hi_eq :
                  ((p.1 b).val % 2 ^ hi + ∑ l : Fin (s' b), if ω b l then ((xorSw p u).2 b l).val % 2 ^ hi else 0) / 2 ^ hi =
                  ((p.1 b).val % 2 ^ hi + ∑ l : Fin (s' b), if ω b l then (p.2 b l).val % 2 ^ hi else 0) / 2 ^ hi := by
                -- Both are 0! Proof: identical to `hcarry_hi_zero`? Actually `q + 1` satisfies `hcarry_agree (q+1)`,
                -- wait: we just need carry out of `hi` = 0 for any `p' ∈ Fibre`!
                have hzero_hi : ∀ p' : XH, p' ∈ Fibre →
                    ((p'.1 b).val % 2 ^ hi + ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ hi else 0) / 2 ^ hi = 0 := by
                  intro p' hp'
                  have hsucc' : isSucc b q (p'.1 b) (p'.2 b) := by
                    have hRp' : R_of p'.1 p'.2 = R := (Finset.mem_filter.mp hp').2
                    have hvmem : v_pkt ∈ R_of p'.1 p'.2 := hRp'.symm ▸ hvR
                    have hlt_tp : v_pkt.val < totalPkts := hpkt_lt_total b q hq_lt
                    have hv_val : v_pkt.val = pktOffset b + q := rfl
                    have hblk : Classical.choose (hex_pkt ⟨v_pkt.val, hlt_tp⟩) = b :=
                      (hex_pkt ⟨v_pkt.val, hlt_tp⟩).unique
                        (Classical.choose_spec (hex_pkt ⟨v_pkt.val, hlt_tp⟩)).1
                        ⟨by rw [hv_val]; exact Nat.le_add_right _ _,
                         by rw [hv_val]; exact Nat.add_lt_add_left hq_lt _⟩
                    have hq' : (⟨v_pkt.val, hlt_tp⟩ : Fin totalPkts).val - pktOffset b = q := by
                      change v_pkt.val - pktOffset b = q; rw [hv_val]; exact Nat.add_sub_cancel_left _ _
                    dsimp only [R_of] at hvmem
                    have hvmem' := (Finset.mem_filter.mp hvmem).2
                    rw [dif_pos hlt_tp] at hvmem'
                    generalize hb_eq : Classical.choose (hex_pkt ⟨v_pkt.val, hlt_tp⟩) = b₁ at hblk hvmem'
                    subst hblk
                    rw [hq'] at hvmem'
                    exact hvmem'
                  -- In `[lo, hi)`, `p'.1 b` is 0 and each `p'.2 b l` has `< 2^hi` with carry < 2^h;
                  -- even simpler: we don't even need `packet_sum_bit_isolation` for `< 2^hi`!
                  -- Wait: `(p'.1 b).val % 2^hi < 2^lo`, each special step `< 2^lo + 2^(spec-g)`,
                  -- each ordinary step `< 2^lo + 2^(hi - 1)` — no, multiple ordinary steps can add up to `< 2^hi`
                  -- because their bits in `(spec, hi)` are DISTINCT!
                  -- Actually, we can just check: `((p'.1 b).val % 2^hi + ∑ l, ...) < 2^hi` directly using `lo ≤ hi`
                  -- and the exact bound `low_sum < (s' b + 1) * 2^lo`, special `< 2^D * 2^lo`, ordinary `< 2^hi - 2^(lo + D + 1)`!
                  have hlo_le_hi : lo ≤ hi := by
                    have hD_le : D ≤ start b := by dsimp only [start]; omega
                    have hst_lt : start b + q * L < m b := by
                      dsimp only [numPkts] at hq_lt; split_ifs at hq_lt with hsm
                      · have hle : q ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · exact absurd hq_lt (Nat.not_lt_zero _)
                    have hq1 : (q + 1) * L = q * L + L := by ring
                    dsimp only [lo]
                    exact le_min (by omega) (by rw [hq1]; have := hD_lt_L; omega)
                  have hD_lt_len : D < hi - lo := by
                    have hD_le : D ≤ start b := by dsimp only [start]; omega
                    have hst_lt : start b + q * L < m b := by
                      dsimp only [numPkts] at hq_lt; split_ifs at hq_lt with hsm
                      · have hle : q ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · exact absurd hq_lt (Nat.not_lt_zero _)
                    have hq1 : (q + 1) * L = q * L + L := by ring
                    have hlt_sub : start b + q * L < start b + (q + 1) * L - D := by
                      rw [hq1]; have := hD_lt_L; omega
                    have : start b + q * L < hi := lt_min_iff.mpr ⟨hst_lt, hlt_sub⟩; omega
                  apply Nat.div_eq_of_lt
                  -- Bound each piece by powers of 2
                  have h1 : (p'.1 b).val % 2 ^ hi < 2 ^ lo := by
                    have heq : (p'.1 b).val % 2 ^ hi = (p'.1 b).val % 2 ^ lo := by
                      apply Nat.eq_of_testBit_eq; intro r
                      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
                      by_cases h1' : r < lo
                      · simp [h1', show r < hi by omega]
                      · by_cases h2' : r < hi
                        · simp [h1', h2', hsucc'.1 r (by omega) h2']
                        · simp [h1', h2']
                    rw [heq]; exact Nat.mod_lt _ (by positivity)
                  -- Sum of `(p'.2 b l).val % 2^hi` over `l`:
                  -- Split `a % 2^hi = a % 2^lo + 2^lo * ((a % 2^hi) / 2^lo)`
                  have hlow_lt : (p'.1 b).val % 2 ^ lo + ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ lo else 0) <
                      2 ^ (lo + boxh j smax) := by
                    have h1' : (p'.1 b).val % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (by positivity)
                    have h2' : ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ lo else 0) ≤ s' b * (2 ^ lo - 1) := by
                      calc _ ≤ ∑ _l : Fin (s' b), (2 ^ lo - 1) := Finset.sum_le_sum fun l _ => by
                              split_ifs
                              · have := Nat.mod_lt (p'.2 b l).val (by positivity : 0 < 2 ^ lo); omega
                              · omega
                        _ = s' b * (2 ^ lo - 1) := by simp
                    have hpos1 : 1 ≤ 2 ^ lo := Nat.one_le_pow lo 2 (by norm_num)
                    have hs_lt : s' b + 1 < 2 ^ boxh j smax :=
                      lt_of_le_of_lt (by have := hs'_le b; unfold boxh; omega) Nat.lt_two_pow_self
                    calc (p'.1 b).val % 2 ^ lo + ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ lo else 0)
                        ≤ (2 ^ lo - 1) + s' b * (2 ^ lo - 1) := by omega
                      _ = (s' b + 1) * (2 ^ lo - 1) := by ring
                      _ < (s' b + 1) * 2 ^ lo := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos (s' b))
                      _ ≤ 2 ^ boxh j smax * 2 ^ lo := Nat.mul_le_mul_right _ (le_of_lt hs_lt)
                      _ = 2 ^ (lo + boxh j smax) := by rw [pow_add, mul_comm]
                  -- Special mid sum `≤ H * 2^(lo + h + 2) = 2^(lo + D)`
                  have hspec_mid_le :
                      ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => l.val < H),
                        (if ω b l then 2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo) else 0) ≤
                      2 ^ (lo + D) := by
                    have hterm : ∀ l : Fin (s' b), l.val < H →
                        ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo ≤ 2 ^ (boxh j smax + 2) := by
                      intro l hl
                      have hle : ((p'.2 b l).val % 2 ^ hi) / 2 ^ lo =
                          if (p'.2 b l).val.testBit (start b + q * L - boxG smax) then 2 ^ (boxh j smax + 2) else 0 := by
                        apply Nat.eq_of_testBit_eq; intro r
                        have hdiv_bit : (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo).testBit r =
                            ((p'.2 b l).val % 2 ^ hi).testBit (lo + r) := by
                          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
                        rw [hdiv_bit, Nat.testBit_mod_two_pow]
                        by_cases hr : r = boxh j smax + 2
                        · subst hr
                          have hpos_eq : lo + (boxh j smax + 2) = start b + q * L - boxG smax := by
                            dsimp only [lo, D, boxD]
                            have : boxG smax + boxh j smax + 2 ≤ start b :=
                              le_trans (le_of_lt hD_lt_L) (by dsimp only [start]; omega)
                            omega
                          have hlt_hi : lo + (boxh j smax + 2) < hi := by unfold D boxD at hD_lt_len; omega
                          rw [decide_eq_true hlt_hi, Bool.true_and, hpos_eq]
                          cases (p'.2 b l).val.testBit (start b + q * L - boxG smax) <;> simp [Nat.testBit_two_pow_self]
                        · by_cases hlt_hi : lo + r < hi
                          · have hpos_ne : lo + r ≠ start b + q * L - boxG smax := by
                              dsimp only [lo, D, boxD]; intro heq
                              have : boxG smax + boxh j smax + 2 ≤ start b :=
                                le_trans (le_of_lt hD_lt_L) (by dsimp only [start]; omega)
                              omega
                            rw [decide_eq_true hlt_hi, Bool.true_and, (hsucc'.2.1 l hl).1 (lo + r) (by omega) hlt_hi hpos_ne]
                            split_ifs <;> simp [Nat.testBit_two_pow, Ne.symm hr]
                          · rw [decide_eq_false hlt_hi, Bool.false_and]
                            split_ifs <;> simp [Nat.testBit_two_pow, Ne.symm hr]
                      rw [hle]; split_ifs <;> simp
                    have hcard_H : (Finset.univ.filter (fun l : Fin (s' b) => l.val < H)).card ≤ H := by
                      calc _ ≤ (Finset.range H).card :=
                            Finset.card_le_card_of_injOn (fun l => l.val)
                              (fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
                              (fun _ _ _ _ h => Fin.ext h)
                        _ = H := Finset.card_range H
                    calc _ ≤ ∑ _l ∈ Finset.univ.filter (fun l : Fin (s' b) => l.val < H),
                              (2 ^ lo * 2 ^ (boxh j smax + 2)) :=
                            Finset.sum_le_sum fun l hl => by
                              split_ifs
                              · exact Nat.mul_le_mul_left _ (hterm l (Finset.mem_filter.mp hl).2)
                              · exact Nat.zero_le _
                      _ = (Finset.univ.filter (fun l : Fin (s' b) => l.val < H)).card * (2 ^ lo * 2 ^ (boxh j smax + 2)) := by
                            simp
                      _ ≤ H * (2 ^ lo * 2 ^ (boxh j smax + 2)) := Nat.mul_le_mul_right _ hcard_H
                      _ = 2 ^ (lo + D) := by
                            dsimp only [H, boxH, D, boxD]; simp only [pow_add]; ring
                  -- Ordinary mid sum `≤ 2^hi - 2^(lo + D + 1)` (at most one term per bit in `(lo + D, hi)`)
                  have hord_mid_le :
                      ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val),
                        (if ω b l then 2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo) else 0) ≤
                      2 ^ hi - 2 ^ (lo + D + 1) := by
                    -- Each ordinary step `l = H + idx` has at most ONE bit in `(lo + D, hi)` (since `hi - (lo + D) ≤ L - D < L`)
                    -- so its `2^lo * ((val % 2^hi) / 2^lo)` is either 0 or `2^r` for a UNIQUE `r ∈ (lo + D, hi)` with `r % L = ordEquiv b idx`,
                    -- hence distinct across `idx`! So sum `≤ ∑ r ∈ Ioo (lo + D) hi, 2^r = 2^hi - 2^(lo + D + 1)`!
                    have hgeom : ∑ r ∈ Finset.range hi, (if lo + D + 1 ≤ r then 2 ^ r else 0) =
                        2 ^ hi - 2 ^ (lo + D + 1) := by
                      have hsum_all : ∀ N : ℕ, ∑ r ∈ Finset.range N, 2 ^ r = 2 ^ N - 1 := by
                        intro N; induction N with
                        | zero => simp
                        | succ m ihm =>
                          rw [Finset.sum_range_succ, ihm, pow_succ]
                          have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num); omega
                      have hsplit : ∑ r ∈ Finset.range hi, 2 ^ r =
                          (∑ r ∈ Finset.range (lo + D + 1), 2 ^ r) +
                          ∑ r ∈ Finset.range hi, (if lo + D + 1 ≤ r then 2 ^ r else 0) := by
                        have hsub : Finset.range (lo + D + 1) ⊆ Finset.range hi :=
                          Finset.range_mono (by omega)
                        rw [← Finset.sum_filter, ← Finset.sum_union]
                        · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]; omega
                        · rw [Finset.disjoint_left]; intro r h1 h2
                          have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega
                      rw [hsum_all hi, hsum_all (lo + D + 1)] at hsplit
                      have h1' : 1 ≤ 2 ^ (lo + D + 1) := Nat.one_le_pow _ 2 (by norm_num)
                      have h2' : 2 ^ (lo + D + 1) ≤ 2 ^ hi := Nat.pow_le_pow_right (by norm_num) (by omega)
                      omega
                    rw [← hgeom]
                    -- Each `l ≥ H` has `2^lo * ((val % 2^hi) / 2^lo) = ∑ r < hi, if (lo + D + 1 ≤ r ∧ r % L = ordEquiv b idx ∧ testBit) then 2^r else 0`
                    have hl_le : ∀ (l : Fin (s' b)) (hlH : H ≤ l.val),
                        (if ω b l then 2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo) else 0) ≤
                        ∑ r ∈ Finset.range hi,
                          if lo + D + 1 ≤ r ∧
                             (⟨r % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
                             (ordEquiv b ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩).1
                          then 2 ^ r else 0 := by
                      intro l hlH
                      set idx : Fin ((T_b b).card - 1) := ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩
                      split_ifs
                      · have heq : 2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo) =
                            ∑ r ∈ Finset.range hi,
                              if lo ≤ r ∧ (p'.2 b l).val.testBit r then 2 ^ r else 0 := by
                          apply Nat.eq_of_testBit_eq; intro r
                          -- Direct check: LHS is `((val % 2^hi) / 2^lo) * 2^lo`, whose bit `r` is `lo ≤ r ∧ r < hi ∧ testBit r`
                          have hL : (2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo)).testBit r =
                              if lo ≤ r ∧ r < hi then (p'.2 b l).val.testBit r else false := by
                            by_cases hrlo : r < lo
                            · rw [if_neg (by omega)]
                              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
                              have hpow : 2 ^ lo = 2 ^ (lo - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
                              rw [hpow, mul_right_comm, Nat.mul_div_cancel _ (by positivity)]
                              obtain ⟨c, hc⟩ := dvd_pow_self 2 (show lo - r ≠ 0 by omega)
                              rw [hc, mul_assoc]; simp
                            · have hdiv_bit : (2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo)).testBit r =
                                  (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo).testBit (r - lo) := by
                                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
                                have hpow : 2 ^ r = 2 ^ lo * 2 ^ (r - lo) := by rw [← pow_add]; congr 1; omega
                                rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)]
                              rw [hdiv_bit]
                              have hdiv2 : (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo).testBit (r - lo) =
                                  ((p'.2 b l).val % 2 ^ hi).testBit r := by
                                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
                                  show lo + (r - lo) = r by omega]
                              rw [hdiv2, Nat.testBit_mod_two_pow]
                              by_cases hrhi : r < hi
                              · simp [show lo ≤ r by omega, hrhi]
                              · simp [hrhi]
                          -- RHS bit `r`:
                          have hR : (∑ k ∈ Finset.range hi, if lo ≤ k ∧ (p'.2 b l).val.testBit k then 2 ^ k else 0).testBit r =
                              if r < hi then (decide (lo ≤ r) && (p'.2 b l).val.testBit r) else false := by
                            have := nat_testBit_range_sum hi (fun k => decide (lo ≤ k) && (p'.2 b l).val.testBit k) r
                            simpa [Bool.and_eq_true] using this
                          rw [hL, hR]
                          by_cases hr1 : lo ≤ r <;> by_cases hr2 : r < hi <;> simp [hr1, hr2]
                        rw [heq]
                        refine Finset.sum_le_sum fun r hr => ?_
                        have hr_hi : r < hi := Finset.mem_range.mp hr
                        by_cases hcond : lo ≤ r ∧ (p'.2 b l).val.testBit r
                        · rw [if_pos hcond]
                          have hnot_cond : ¬ (r ≤ start b + q * L ∨
                              (⟨r % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1) := by
                            intro hbad
                            have hl_eq : l = ⟨H + idx.val, by dsimp only [s']; omega⟩ := Fin.ext (by dsimp only [idx]; omega)
                            have hfalse := hsucc'.2.2 idx r hcond.1 hr_hi hbad
                            rw [← hl_eq] at hfalse; rw [hfalse] at hcond; exact Bool.false_ne_true hcond.2
                          push_neg at hnot_cond
                          have hloD : lo + D + 1 ≤ r := by
                            have hD_le_q : D ≤ start b + q * L :=
                              le_trans (by dsimp only [start]; omega) (Nat.le_add_right _ _)
                            calc lo + D + 1 = start b + q * L - D + D + 1 := rfl
                              _ = start b + q * L + 1 := by rw [Nat.sub_add_cancel hD_le_q]
                              _ ≤ r := hnot_cond.1
                          rw [if_pos ⟨hloD, hnot_cond.2⟩]
                        · rw [if_neg hcond]; exact Nat.zero_le _
                      · exact Nat.zero_le _
                    calc _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val),
                              ∑ r ∈ Finset.range hi,
                                if hcond : lo + D + 1 ≤ r ∧
                                   ∃ (hlH : H ≤ l.val),
                                     (⟨r % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
                                     (ordEquiv b ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩).1
                                then 2 ^ r else 0 := by
                          refine Finset.sum_le_sum fun l hl => ?_
                          have hlH : H ≤ l.val := (Finset.mem_filter.mp hl).2
                          refine le_trans (hl_le l hlH) (Finset.sum_le_sum fun r _ => ?_)
                          split_ifs with h1 h2
                          · exact le_rfl
                          · exact absurd ⟨h1.1, hlH, h1.2⟩ h2
                          · exact Nat.zero_le _
                          · exact Nat.zero_le _
                      _ = ∑ r ∈ Finset.range hi,
                            ∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val),
                              if lo + D + 1 ≤ r ∧
                                 ∃ (hlH : H ≤ l.val),
                                   (⟨r % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
                                   (ordEquiv b ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩).1
                              then 2 ^ r else 0 := by
                            rw [Finset.sum_comm]
                            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => rfl
                      _ ≤ ∑ r ∈ Finset.range hi, if lo + D + 1 ≤ r then 2 ^ r else 0 := by
                            refine Finset.sum_le_sum fun r _ => ?_
                            by_cases hr : lo + D + 1 ≤ r
                            · rw [if_pos hr]
                              -- At most ONE `l ≥ H` matches `r % L` by injectivity of `ordEquiv b`!
                              by_cases hex : ∃ (l : Fin (s' b)) (hlH : H ≤ l.val),
                                  (⟨r % L, Nat.mod_lt _ hL_pos⟩ : Fin L) =
                                  (ordEquiv b ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩).1
                              · obtain ⟨l₀, hlH₀, hres₀⟩ := hex
                                have hl₀ : l₀ ∈ Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val) :=
                                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlH₀⟩
                                rw [Finset.sum_eq_single l₀]
                                · rw [if_pos ⟨hr, hlH₀, hres₀⟩]
                                · intro l hl hne
                                  rw [if_neg]; rintro ⟨_, hlH, hres⟩
                                  have hidx_eq := (ordEquiv b).injective (Subtype.ext (hres₀.symm.trans hres))
                                  have hval_eq : l₀.val - H = l.val - H := congrArg Fin.val hidx_eq
                                  exact hne (Fin.ext (by omega))
                                · intro hnot; exact absurd hl₀ hnot
                              · push_neg at hex
                                rw [Finset.sum_eq_zero fun l hl => by rw [if_neg]; rintro ⟨_, hlH, h⟩; exact hex l hlH h]
                                exact Nat.zero_le _
                            · rw [if_neg hr]
                              rw [Finset.sum_eq_zero fun l _ => by rw [if_neg]; rintro ⟨h, _⟩; exact hr h]
                  -- Combine `hlow_lt`, `hspec_mid_le`, `hord_mid_le`!
                  have hsplit_all :
                      (p'.1 b).val % 2 ^ hi + ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ hi else 0) =
                      ((p'.1 b).val % 2 ^ lo + ∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ lo else 0) +
                      (∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => l.val < H),
                        if ω b l then 2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo) else 0) +
                      (∑ l ∈ Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val),
                        if ω b l then 2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo) else 0) := by
                    have hx_eq : (p'.1 b).val % 2 ^ hi = (p'.1 b).val % 2 ^ lo := by
                      apply Nat.eq_of_testBit_eq; intro r
                      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
                      by_cases h1' : r < lo
                      · simp [h1', show r < hi by omega]
                      · by_cases h2' : r < hi
                        · simp [h1', h2', hsucc'.1 r (by omega) h2']
                        · simp [h1', h2']
                    have hpart : (Finset.univ : Finset (Fin (s' b))) =
                        Finset.univ.filter (fun l : Fin (s' b) => l.val < H) ∪
                        Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val) := by
                      ext l; simp; omega
                    have hdisj : Disjoint (Finset.univ.filter (fun l : Fin (s' b) => l.val < H))
                        (Finset.univ.filter (fun l : Fin (s' b) => H ≤ l.val)) := by
                      rw [Finset.disjoint_left]; intro l h1 h2
                      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
                    have hsum_split : ∑ l : Fin (s' b), (if ω b l then (p'.2 b l).val % 2 ^ hi else 0) =
                        (∑ l : Fin (s' b), if ω b l then (p'.2 b l).val % 2 ^ lo else 0) +
                        ∑ l : Fin (s' b), if ω b l then 2 ^ lo * (((p'.2 b l).val % 2 ^ hi) / 2 ^ lo) else 0 := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun l _ => ?_
                      split_ifs
                      · have hmod := Nat.mod_mod_of_dvd (p'.2 b l).val (Nat.pow_dvd_pow 2 hlo_le_hi)
                        have hdiv := Nat.mod_add_div ((p'.2 b l).val % 2 ^ hi) (2 ^ lo)
                        rw [hmod] at hdiv; exact hdiv.symm
                      · simp
                    rw [hx_eq, hsum_split]
                    symm; rw [add_assoc, ← Finset.sum_union hdisj, ← hpart, ← add_assoc]
                  rw [hsplit_all]
                  have hpow1 : 2 ^ (lo + boxh j smax) ≤ 2 ^ (lo + D) :=
                    Nat.pow_le_pow_right (by norm_num) (by unfold D boxD; omega)
                  have hpow2 : 2 ^ (lo + D) + 2 ^ (lo + D) = 2 ^ (lo + D + 1) := by rw [pow_succ]; ring
                  have hpow3 : 2 ^ (lo + D + 1) ≤ 2 ^ hi := Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                rw [hzero_hi (xorSw p u) (hxorSw_mem p hp u), hzero_hi p hp]
              have hno_mod_tail' : ∀ l : Fin (s' b), ∀ r, hi ≤ r → r < cut_next →
                  ((xorSw p u).2 b l).val.testBit r = (p.2 b l).val.testBit r := by
                intro l r hr_lo hr_hi
                have hr_lt : r < m b := by
                  dsimp only [cut_next] at hr_hi; split_ifs at hr_hi with hq1
                  · have hst1 : start b + (q + 1) * L < m b := by
                      dsimp only [numPkts] at hq1; split_ifs at hq1 with hsm
                      · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · omega
                    omega
                  · exact hr_hi
                dsimp only [xorSw, setSwWord]
                rw [hbit_reconstruct (m b) _ r hr_lt, dif_pos hr_lt]
                split_ifs with hl hex hact
                · exfalso
                  set q' := Classical.choose hex
                  have hspec' := Classical.choose_spec hex
                  have hq'_lt : q' < numPkts b := Classical.choose hspec'
                  have hq'_pos := (Classical.choose_spec hspec').2
                  have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                  have hhi_eq_sub : hi = start b + (q + 1) * L - D := by dsimp only [hi]; exact min_eq_right (by omega)
                  have hq1_not : ¬ (q + 1 < numPkts b) := by
                    intro hq1
                    have hst1 : start b + (q + 1) * L < m b := by
                      dsimp only [numPkts] at hq1; split_ifs at hq1 with hsm
                      · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · exact absurd hq1 (Nat.not_lt_zero _)
                    have hhi_cut : hi = start b + (q + 1) * L - D := min_eq_right (by omega)
                    dsimp only [cut_next] at hr_hi; rw [if_pos hq1] at hr_hi; omega
                  dsimp only [cut_next] at hr_hi; rw [if_neg hq1_not] at hr_hi
                  have hsub_le_r : start b + (q + 1) * L - D ≤ r := by
                    by_contra hlt; push_neg at hlt
                    have : hi = m b := min_eq_left (by omega)
                    omega
                  have hm := Nat.mul_le_mul_right L (show q' ≤ q by omega)
                  have hq1 : (q + 1) * L = q * L + L := by ring
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hstep : start b + q' * L < start b + (q * L + L) - D :=
                    calc start b + q' * L ≤ start b + q * L := Nat.add_le_add_left hm _
                      _ < start b + q * L + (L - D) := Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hD_lt_L)
                      _ = start b + (q * L + L) - D := by
                          rw [← Nat.add_sub_assoc (le_of_lt hD_lt_L), add_assoc]
                  rw [hq1] at hsub_le_r
                  exact absurd (le_trans hsub_le_r (le_trans (le_of_eq hq'_pos) (Nat.sub_le _ _))) (not_le_of_gt hstep)
                · rfl
                · exfalso
                  have hact_pkt := hactive_blk b r _ hact.1 rfl hr_lt
                  have hq'_lt : (r - start b) / L < numPkts b := hact_pkt.2.2.1
                  have hq1_not : ¬ (q + 1 < numPkts b) := by
                    intro hq1
                    have hst1 : start b + (q + 1) * L < m b := by
                      dsimp only [numPkts] at hq1; split_ifs at hq1 with hsm
                      · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                        have := Nat.mul_le_mul_right L hle
                        have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                      · exact absurd hq1 (Nat.not_lt_zero _)
                    have hhi_cut : hi = start b + (q + 1) * L - D := min_eq_right (by omega)
                    dsimp only [cut_next] at hr_hi; rw [if_pos hq1] at hr_hi; omega
                  dsimp only [cut_next] at hr_hi; rw [if_neg hq1_not] at hr_hi
                  have hsub_le_r : start b + (q + 1) * L - D ≤ r := by
                    by_contra hlt; push_neg at hlt
                    have : hi = m b := min_eq_left (by omega)
                    omega
                  have hr_lt_sub : r < start b + ((r - start b) / L + 1) * L - D :=
                    lt_of_lt_of_le hact_pkt.2.2.2.2 (min_le_right _ _)
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hqr_le : (r - start b) / L ≤ q := by omega
                  have hm := Nat.mul_le_mul_right L hqr_le
                  have hqm1 : ((r - start b) / L + 1) * L = (r - start b) / L * L + L := by ring
                  have hq1 : (q + 1) * L = q * L + L := by ring
                  rw [hqm1] at hr_lt_sub; rw [hq1] at hsub_le_r; omega
                · rfl
              have hcut_le_m : cut_next ≤ m b := by
                dsimp only [cut_next]; split_ifs with hq1
                · have hst1 : start b + (q + 1) * L < m b := by
                    dsimp only [numPkts] at hq1; split_ifs at hq1 with hsm
                    · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                      have := Nat.mul_le_mul_right L hle
                      have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                    · exact absurd hq1 (Nat.not_lt_zero _)
                  omega
                · exact le_rfl
              exact hbit_unchanged hi cut_next (by omega) hpos_lt_cut hcut_le_m hcarry_hi_eq hno_mod_tail'
          · -- Unsuccessful packet `(b, q) ∉ R`: no bit in `[lo, cut_next)` is modified, `A_lin ω u i = 0`!
            have hA0 : A_lin ω u i = 0 := by
              simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk]
              split_ifs with hex hi' hord
              · exfalso
                set q' := Classical.choose hex
                have hspec' := Classical.choose_spec hex
                have hq'_lt : q' < numPkts b := Classical.choose hspec'
                have hq'_R := (Classical.choose_spec hspec').1
                have hbounds := (Classical.choose_spec hspec').2
                have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                have hD_le : D ≤ start b := by dsimp only [start]; omega
                have hq_eq : q' = q := by
                  by_cases hq1 : q + 1 < numPkts b
                  · dsimp only [cut_next] at hpos_lt_cut; rw [if_pos hq1] at hpos_lt_cut
                    exact nat_pkt_eq_of_sub hD_lt_L hg_lt_D hD_le (by dsimp only [lo] at hlo_le_pos; omega)
                      hpos_lt_cut hbounds.1 hbounds.2
                  · have hq'_le : q' ≤ q := by omega
                    by_contra hne
                    have hm := Nat.mul_le_mul_right L (show q' + 1 ≤ q by omega)
                    have hq'1 : (q' + 1) * L = q' * L + L := by ring
                    have hbad : start b + q' * L < start b + q * L - D := by
                      have := hD_lt_L; omega
                    exact absurd (le_trans hlo_le_pos hbounds.2) (not_le_of_gt hbad)
                have hv_eq : (⟨pktOffset b + Classical.choose hex,
                    by have := hpkt_lt_total b (Classical.choose hex) hq'_lt; omega⟩ : Fin (totalPkts + totalLen m)) = v_pkt := by
                  ext; dsimp only [v_pkt]; have hcq : Classical.choose hex = q := hq_eq; omega
                exact hvR (hv_eq ▸ hq'_R)
              · rfl
              · exfalso
                have hi' : i ∈ activeSet ∧ unitOf i ∈ R := by assumption
                have hact := hactive_in_pkt i hi'.1
                have hq'_lt : (pos - start b) / L < numPkts b := hact.2.2.1
                have hq_eq : (pos - start b) / L = q := by
                  have hpos_ge_sp : start b + q * L ≤ pos := by
                    by_contra hlt; push_neg at hlt
                    have hd1 : 1 ≤ start b + q * L - pos := by omega
                    have hdD : start b + q * L - pos ≤ D := by dsimp only [lo] at hlo_le_pos; omega
                    have hgap := hr_gap b (start b + q * L - pos) hd1 hdD
                    have hmemT : (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T := by
                      simpa [colOf, b, pos] using (Finset.mem_filter.mp hi'.1).2.2
                    have hr_lt' := (r_spec b).isLt
                    have hmod_sp : (start b + q * L) % L = (r_spec b).val := by
                      dsimp only [start]
                      rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt']
                    have hmod : ((r_spec b).val + L - (start b + q * L - pos)) % L = pos % L := by
                      have hEq_mod : ((r_spec b).val + L - (start b + q * L - pos)) % L =
                          (start b + q * L + L - (start b + q * L - pos)) % L := by
                        rw [show (r_spec b).val + L - (start b + q * L - pos) =
                              (r_spec b).val + (L - (start b + q * L - pos)) by omega,
                            show start b + q * L + L - (start b + q * L - pos) =
                              start b + q * L + (L - (start b + q * L - pos)) by omega]
                        conv_lhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt']
                        conv_rhs => rw [Nat.add_mod, hmod_sp]
                      rw [hEq_mod, show start b + q * L + L - (start b + q * L - pos) = pos + L by omega,
                        Nat.add_mod_right]
                    have hpt_eq : (b, (⟨((r_spec b).val + boxL j smax - (start b + q * L - pos)) % boxL j smax,
                        Nat.mod_lt _ (by dsimp only [L] at hL_pos; exact hL_pos)⟩ : Fin (boxL j smax))) =
                        (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) := Prod.ext rfl (Fin.ext hmod)
                    rw [hpt_eq] at hgap; exact hgap hmemT
                  by_cases hq1 : q + 1 < numPkts b
                  · dsimp only [cut_next] at hpos_lt_cut; rw [if_pos hq1] at hpos_lt_cut
                    have hD_le : D ≤ start b := by dsimp only [start]; omega
                    have hq1_L : (q + 1) * L = q * L + L := by ring
                    rw [hq1_L] at hpos_lt_cut
                    exact (Nat.div_eq_iff hL_pos).mpr ⟨by omega, by omega⟩
                  · have hle : (pos - start b) / L ≤ q := by omega
                    have hge : q ≤ (pos - start b) / L := (Nat.le_div_iff_mul_le hL_pos).mpr (by omega)
                    omega
                have hu_eq : unitOf i = v_pkt := by
                  apply Fin.ext; dsimp only [unitOf, v_pkt]; rw [dif_pos hi'.1]
                  change pktOffset b + (pos - start b) / L = pktOffset b + q
                  rw [hq_eq]
                exact hvR (hu_eq ▸ hi'.2)
              · rfl
              · rfl
              · rfl
            rw [hA0]; simp only [show ((0 : ZMod 2) == 1) = false by rfl, Bool.xor_false]
            have hcarry_q := hcarry_agree q (le_of_lt hq_lt)
            simp only [hq_lt, ↓reduceIte] at hcarry_q
            have hcut_le_m : cut_next ≤ m b := by
              dsimp only [cut_next]; split_ifs with hq1
              · have hst1 : start b + (q + 1) * L < m b := by
                  dsimp only [numPkts] at hq1; split_ifs at hq1 with hsm
                  · have hle : q + 1 ≤ (m b - start b - 1) / L := by omega
                    have := Nat.mul_le_mul_right L hle
                    have := Nat.div_mul_le_self (m b - start b - 1) L; omega
                  · exact absurd hq1 (Nat.not_lt_zero _)
                omega
              · exact le_rfl
            have hno_mod_uns : ∀ l : Fin (s' b), ∀ r, lo ≤ r → r < cut_next →
                ((xorSw p u).2 b l).val.testBit r = (p.2 b l).val.testBit r := by
              intro l r hr_lo hr_hi
              have hr_lt : r < m b := lt_of_lt_of_le hr_hi hcut_le_m
              dsimp only [xorSw, setSwWord]
              rw [hbit_reconstruct (m b) _ r hr_lt, dif_pos hr_lt]
              split_ifs with hl hex hact
              · exfalso
                set q' := Classical.choose hex
                have hspec' := Classical.choose_spec hex
                have hq'_lt : q' < numPkts b := Classical.choose hspec'
                have hq'_R := (Classical.choose_spec hspec').1
                have hq'_pos := (Classical.choose_spec hspec').2
                have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                have hD_le : D ≤ start b := by dsimp only [start]; omega
                have hq_eq : q' = q := by
                  by_cases hq1 : q + 1 < numPkts b
                  · dsimp only [cut_next] at hr_hi; rw [if_pos hq1] at hr_hi
                    exact nat_pkt_eq_of_sub hD_lt_L hg_lt_D hD_le (by dsimp only [lo] at hr_lo; omega)
                      hr_hi (le_of_eq hq'_pos.symm) (le_trans (le_of_eq hq'_pos) (Nat.sub_le _ _))
                  · have hle : q' ≤ q := by omega
                    by_contra hne
                    have hm := Nat.mul_le_mul_right L (show q' + 1 ≤ q by omega)
                    have hq'1 : (q' + 1) * L = q' * L + L := by ring
                    have hbad : start b + q' * L < start b + q * L - D := by
                      have := hD_lt_L; omega
                    exact absurd (le_trans hr_lo (le_trans (le_of_eq hq'_pos) (Nat.sub_le _ _))) (not_le_of_gt hbad)
                have hv_eq : (⟨pktOffset b + Classical.choose hex,
                    by have := hpkt_lt_total b (Classical.choose hex) hq'_lt; omega⟩ : Fin (totalPkts + totalLen m)) = v_pkt := by
                  ext; dsimp only [v_pkt]; have hcq : Classical.choose hex = q := hq_eq; omega
                exact hvR (hv_eq ▸ hq'_R)
              · rfl
              · exfalso
                have hact_pkt := hactive_blk b r _ hact.1 rfl hr_lt
                have hq'_lt : (r - start b) / L < numPkts b := hact_pkt.2.2.1
                have hq_eq : (r - start b) / L = q := by
                  have hr_ge_sp : start b + q * L ≤ r := by
                    by_contra hlt; push_neg at hlt
                    have hd1 : 1 ≤ start b + q * L - r := by omega
                    have hdD : start b + q * L - r ≤ D := by dsimp only [lo] at hr_lo; omega
                    have hgap := hr_gap b (start b + q * L - r) hd1 hdD
                    have hmemT : (b, ⟨r % L, Nat.mod_lt _ hL_pos⟩) ∈ T :=
                      hcol_blk b r _ (Finset.mem_filter.mp hact.1).2.2 rfl hr_lt
                    have hr_lt' := (r_spec b).isLt
                    have hmod_sp : (start b + q * L) % L = (r_spec b).val := by
                      dsimp only [start]
                      rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt']
                    have hmod : ((r_spec b).val + L - (start b + q * L - r)) % L = r % L := by
                      have hEq_mod : ((r_spec b).val + L - (start b + q * L - r)) % L =
                          (start b + q * L + L - (start b + q * L - r)) % L := by
                        rw [show (r_spec b).val + L - (start b + q * L - r) =
                              (r_spec b).val + (L - (start b + q * L - r)) by omega,
                            show start b + q * L + L - (start b + q * L - r) =
                              start b + q * L + (L - (start b + q * L - r)) by omega]
                        conv_lhs => rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt']
                        conv_rhs => rw [Nat.add_mod, hmod_sp]
                      rw [hEq_mod, show start b + q * L + L - (start b + q * L - r) = r + L by omega,
                        Nat.add_mod_right]
                    have hpt_eq : (b, (⟨((r_spec b).val + boxL j smax - (start b + q * L - r)) % boxL j smax,
                        Nat.mod_lt _ (by dsimp only [L] at hL_pos; exact hL_pos)⟩ : Fin (boxL j smax))) =
                        (b, ⟨r % L, Nat.mod_lt _ hL_pos⟩) := Prod.ext rfl (Fin.ext hmod)
                    rw [hpt_eq] at hgap; exact hgap hmemT
                  by_cases hq1 : q + 1 < numPkts b
                  · dsimp only [cut_next] at hr_hi; rw [if_pos hq1] at hr_hi
                    have hq1_L : (q + 1) * L = q * L + L := by ring
                    rw [hq1_L] at hr_hi
                    exact (Nat.div_eq_iff hL_pos).mpr ⟨by omega, by omega⟩
                  · have hle : (r - start b) / L ≤ q := by omega
                    have hge : q ≤ (r - start b) / L := (Nat.le_div_iff_mul_le hL_pos).mpr (by omega)
                    omega
                let i_r : Fin (totalLen m) := ⟨blockOffset m b + r, hpos_lt_total b r hr_lt⟩
                have hblk_r : Classical.choose (exists_unique_block m i_r) = b :=
                  (exists_unique_block m i_r).unique
                    (Classical.choose_spec (exists_unique_block m i_r)).1
                    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hr_lt _⟩
                have hu_eq : unitOf i_r = v_pkt := by
                  ext; simp only [unitOf, dif_pos hact.1, hblk_r, i_r, Nat.add_sub_cancel_left, hq_eq, v_pkt]
                exact hvR (hu_eq ▸ hact.2.1)
              · rfl
            exact hbit_unchanged lo cut_next hlo_le_pos hpos_lt_cut hcut_le_m hcarry_q hno_mod_uns
      -- Now rewrite `cubeTerm (xorSw p u)` as `phaseVal Φ_total u` and show
      -- `degreeLE (j - 1) (fun u => Φ_total u - restrictUnits unitOf R Q' u)`!
      let pop : Ω → ℕ := fun ω =>
        ∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s' b) => ω b l = true)).card
      let Φ_total : Phase (totalLen m) := fun u =>
        ∑ ω : Ω, (((-1 : ℤ) ^ (pop ω) : ℤ) • P₀ (A_lin ω u + c_off ω))
      have hcube_eq : ∀ u : Word (totalLen m), cubeTerm (xorSw p u) = phaseVal Φ_total u := by
        intro u
        dsimp only [cubeTerm, Φ_total, phaseVal]
        have hconj_val : ∀ (k : ℕ) (a : AddCircle (1 : ℝ)),
            conjBy k (AddCircle.toCircle a : ℂ) = (AddCircle.toCircle (((-1 : ℤ) ^ k : ℤ) • a) : ℂ) := by
          intro k a; unfold conjBy
          by_cases hk : k % 2 = 0
          · rw [if_pos hk]
            have heven : Even k := Nat.even_iff.mpr hk
            rw [heven.neg_one_pow, one_zsmul]
          · rw [if_neg hk]
            have hodd : Odd k := Nat.odd_iff.mpr (by omega)
            rw [hodd.neg_one_pow, neg_one_zsmul, D40cMass.toCircle_neg_eq_conj]
        have hprod_toCircle : ∀ (S : Finset Ω) (f : Ω → AddCircle (1 : ℝ)),
            (∏ ω ∈ S, (AddCircle.toCircle (f ω) : ℂ)) = (AddCircle.toCircle (∑ ω ∈ S, f ω) : ℂ) := by
          intro S f
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, AddCircle.toCircle_add, Circle.coe_mul, ih]
        rw [← hprod_toCircle]
        refine Finset.prod_congr rfl fun ω _ => ?_
        rw [hvertex_affine ω u, hconj_val]
      have havg_rew : (∑ u : Word (totalLen m), cubeTerm (xorSw p u)) / (2 : ℂ) ^ totalLen m =
          phaseAvg Φ_total := by
        unfold phaseAvg; congr 1; exact Finset.sum_congr rfl fun u _ => hcube_eq u
      rw [havg_rew]
      -- Helper: any even `ℤ`-multiple of a `degreeLE j` phase has `degreeLE (j - 1)`
      have hdeg_even_zsmul : ∀ (F : Phase (totalLen m)), degreeLE j F → ∀ c : ℤ, 2 ∣ c →
          degreeLE (j - 1) (fun u => c • F u) := by
        intro F hF c hc
        obtain ⟨k, rfl⟩ := hc
        have hrew : (fun u => (2 * k) • F u) = (fun u => k • ((2 : ℕ) • F u)) := by
          funext u
          calc (2 * k) • F u = (k * 2) • F u := by rw [mul_comm]
            _ = k • ((2 : ℤ) • F u) := by rw [mul_zsmul]
            _ = k • ((2 : ℕ) • F u) := congrArg (k • ·) (natCast_zsmul (F u) 2)
        rw [hrew]
        exact D40dRestriction.degreeLE_zsmul k (degreeLE_two_nsmul (by omega) hF)
      -- Helper: `2 ∣ ((-1 : ℤ) ^ k - 1)` for all `k : ℕ`
      have heven_sign : ∀ k : ℕ, (2 : ℤ) ∣ ((-1 : ℤ) ^ k - 1) := by
        intro k
        rcases Nat.even_or_odd k with hk | hk
        · rw [hk.neg_one_pow]; simp
        · rw [hk.neg_one_pow]; exact ⟨-1, by norm_num⟩
      -- Show `Φ_total = restrictUnits unitOf R Q' + E` with `degreeLE (j - 1) E`!
      have hdeg_diff : degreeLE (j - 1) (fun u => Φ_total u - restrictUnits unitOf R Q' u) := by
        -- Step 1: `Φ_total u - ∑ ω : Ω, P₀ (A_lin ω u)` has `degreeLE (j - 1)`
        have hstep1 : degreeLE (j - 1) (fun u => Φ_total u - ∑ ω : Ω, P₀ (A_lin ω u)) := by
          have hrew : (fun u => Φ_total u - ∑ ω : Ω, P₀ (A_lin ω u)) =
              (fun u => ∑ ω : Ω,
                ((((-1 : ℤ) ^ (pop ω) : ℤ) • (P₀ (A_lin ω u + c_off ω) - P₀ (A_lin ω u))) +
                 (((-1 : ℤ) ^ (pop ω) - 1 : ℤ) • P₀ (A_lin ω u)))) := by
            funext u; dsimp only [Φ_total]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [smul_sub, sub_zsmul, one_zsmul]; abel
          rw [hrew]
          apply D40dRestriction.degreeLE_sum; intro ω _
          apply D40cMass.degreeLE_add
          · apply D40dRestriction.degreeLE_zsmul
            have hdiff_P₀ : degreeLE (j - 1) (fun w => P₀ (w + c_off ω) - P₀ w) := by
              have hP' : degreeLE ((j - 1) + 1) P₀ := by rwa [show (j - 1) + 1 = j by omega]
              exact hP' (c_off ω)
            have hcomp : (fun u => P₀ (A_lin ω u + c_off ω) - P₀ (A_lin ω u)) =
                (fun u => (fun w => P₀ (w + c_off ω) - P₀ w) (A_lin ω u + 0)) := by
              funext u; simp
            rw [hcomp]
            exact D40dRestriction.degreeLE_affine (A_lin ω) 0 hdiff_P₀
          · apply hdeg_even_zsmul _ _ _ (heven_sign (pop ω))
            have hcomp : (fun u => P₀ (A_lin ω u)) = (fun u => P₀ (A_lin ω u + 0)) := by funext u; simp
            rw [hcomp]
            exact D40dRestriction.degreeLE_affine (A_lin ω) 0 hP₀
        -- Step 2: `(∑ ω : Ω, P₀ (A_lin ω u)) - (∑ V ∈ T.powerset, P₀ (A_V u))` has `degreeLE (j - 1)`
        -- Define the key `(kSpec ω, ordAct ω)` on `Ω`!
        let Key := (Fin t → Fin (H + 1)) × (∀ b : Fin t, Fin ((T_b b).card - 1) → Bool)
        let keyOf : Ω → Key := fun ω =>
          (fun b => ⟨kSpec ω b, by
            have hk : kSpec ω b ≤ H := by
              calc kSpec ω b ≤ (Finset.univ.filter (fun l : Fin (s' b) => l.val < H)).card :=
                    Finset.card_le_card (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.1⟩)
                _ ≤ (Finset.range H).card :=
                    Finset.card_le_card_of_injOn (fun l => l.val)
                      (fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
                      (fun _ _ _ _ h => Fin.ext h)
                _ = H := Finset.card_range H
            omega⟩,
           fun b idx => ω b ⟨H + idx.val, by dsimp only [s']; omega⟩)
        let A_key : Key → Word (totalLen m) →ₗ[ZMod 2] Word (totalLen m) := fun K =>
          { toFun := fun u i =>
              let b := Classical.choose (exists_unique_block m i)
              let pos := i.val - blockOffset m b
              if hex : ∃ (q : ℕ) (hq : q < numPkts b),
                  (⟨pktOffset b + q, by have := hpkt_lt_total b q hq; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                  start b + q * L - boxG smax ≤ pos ∧ pos ≤ start b + q * L then
                let q := Classical.choose hex
                let hq := Classical.choose (Classical.choose_spec hex)
                if (K.1 b).val.testBit (pos - (start b + q * L - boxG smax)) then
                  u (specBitOf b q hq)
                else 0
              else if hi : i ∈ activeSet ∧ unitOf i ∈ R then
                if hord : ∃ idx : Fin ((T_b b).card - 1),
                    (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 then
                  let idx := Classical.choose hord
                  if K.2 b idx then u i else 0
                else 0
              else 0
            map_add' := fun u₁ u₂ => by
              funext i; simp only [Pi.add_apply]; split_ifs <;> simp [Pi.add_apply]
            map_smul' := fun a u => by
              funext i; simp only [Pi.smul_apply]; split_ifs <;> simp [Pi.smul_apply, smul_zero] }
        have hA_eq : ∀ ω : Ω, A_lin ω = A_key (keyOf ω) := fun ω => by
          ext u i; rfl
        -- Fibre cardinality of `keyOf`: `#{ω | keyOf ω = K} = ∏ b, Nat.choose H (K.1 b).val`
        have hkey_card : ∀ K : Key,
            (Finset.univ.filter (fun ω : Ω => keyOf ω = K)).card =
              ∏ b : Fin t, Nat.choose H (K.1 b).val := by
          intro K
          -- Split `Ω ≃ ∀ b : Fin t, (Fin H → Bool) × (Fin ((T_b b).card - 1) → Bool)`
          let eΩ : Ω ≃ ∀ b : Fin t, (Fin H → Bool) × (Fin ((T_b b).card - 1) → Bool) :=
            { toFun := fun ω b =>
                (fun l => ω b ⟨l.val, lt_of_lt_of_le l.isLt (hs'_ge b)⟩,
                 fun idx => ω b ⟨H + idx.val, by dsimp only [s']; omega⟩)
              invFun := fun f b l =>
                if hl : l.val < H then (f b).1 ⟨l.val, hl⟩
                else (f b).2 ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩
              left_inv := fun ω => by
                funext b l; by_cases hl : l.val < H
                · simp [hl]
                · simp [hl]; congr 1; exact Fin.ext (by dsimp only; omega)
              right_inv := fun f => by
                funext b; ext l
                · simp [l.isLt]
                · simp [show ¬ (H + l.val < H) by omega] }
          have hcard_eq : (Finset.univ.filter (fun ω : Ω => keyOf ω = K)).card =
              Fintype.card (∀ b : Fin t, {g : Fin H → Bool // (Finset.univ.filter (fun l => g l = true)).card = (K.1 b).val}) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij (fun ω hω b => ⟨(eΩ ω b).1, by
                have hK := (Finset.mem_filter.mp hω).2
                have hKb : (keyOf ω).1 b = K.1 b := congrArg (fun p => p.1 b) hK
                have hval : kSpec ω b = (K.1 b).val := congrArg Fin.val hKb
                rw [← hval]
                refine Finset.card_bij (fun l _ => (⟨l.val, lt_of_lt_of_le l.isLt (hs'_ge b)⟩ : Fin (s' b)))
                  (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt,
                    by simpa [eΩ] using (Finset.mem_filter.mp hl).2⟩)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (s' b) → ℕ) h))
                  (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2.1⟩, by simp [eΩ, (Finset.mem_filter.mp hl).2.2], Fin.ext rfl⟩)⟩) ?_ ?_ ?_
            · intro ω hω; exact Finset.mem_univ _
            · intro ω₁ hω₁ ω₂ hω₂ heq
              have hK1 := (Finset.mem_filter.mp hω₁).2
              have hK2 := (Finset.mem_filter.mp hω₂).2
              apply eΩ.injective; funext b; ext l
              · exact congrFun (congrArg Subtype.val (congrFun heq b)) l
              · have h1 : (eΩ ω₁ b).2 l = K.2 b l := congrFun (congrFun (congrArg Prod.snd hK1) b) l
                have h2 : (eΩ ω₂ b).2 l = K.2 b l := congrFun (congrFun (congrArg Prod.snd hK2) b) l
                exact h1.trans h2.symm
            · intro f _
              let ω : Ω := eΩ.symm (fun b => ((f b).1, K.2 b))
              refine ⟨ω, ?_, ?_⟩
              · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                ext b l
                · dsimp only [keyOf, kSpec]
                  have hcard_b : (Finset.univ.filter (fun l : Fin (s' b) => l.val < H ∧ ω b l = true)).card =
                      (Finset.univ.filter (fun l : Fin H => (f b).1 l = true)).card := by
                    symm
                    refine Finset.card_bij (fun l _ => (⟨l.val, lt_of_lt_of_le l.isLt (hs'_ge b)⟩ : Fin (s' b)))
                      (fun l hl => by simp [ω, eΩ, l.isLt, (Finset.mem_filter.mp hl).2])
                      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (s' b) → ℕ) h))
                      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2.1⟩,
                        by have h2 := (Finset.mem_filter.mp hl).2
                           have h21 := h2.1
                           have h22 := h2.2
                           simp only [ω, eΩ, Equiv.coe_fn_symm_mk, dif_pos h21] at h22
                           exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h22⟩,
                        Fin.ext rfl⟩)
                  rw [hcard_b, (f b).2]
                · simp [keyOf, ω, eΩ]
              · funext b; apply Subtype.ext; simp [ω, eΩ]
          rw [hcard_eq, Fintype.card_pi]
          refine Finset.prod_congr rfl fun b _ => ?_
          -- `#{g : Fin H → Bool | card {l | g l = true} = k} = Nat.choose H k`
          have hbij : Fintype.card {g : Fin H → Bool // (Finset.univ.filter (fun l => g l = true)).card = (K.1 b).val} =
              (Finset.powersetCard (K.1 b).val (Finset.univ : Finset (Fin H))).card := by
            rw [Fintype.card_subtype]
            refine Finset.card_bij (fun g _ => Finset.univ.filter (fun l => g l = true))
              (fun g hg => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩)
              (fun g₁ _ g₂ _ h => by
                funext l
                have hiff : l ∈ Finset.univ.filter (fun l => g₁ l = true) ↔
                    l ∈ Finset.univ.filter (fun l => g₂ l = true) := by rw [h]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
                cases hg1 : g₁ l <;> cases hg2 : g₂ l
                · rfl
                · exfalso; rw [hg1, hg2] at hiff; exact Bool.false_ne_true (hiff.mpr rfl)
                · exfalso; rw [hg1, hg2] at hiff; exact Bool.false_ne_true (hiff.mp rfl)
                · rfl)
              (fun S hS => ⟨fun l => decide (l ∈ S),
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
                     Finset.filter_mem_eq_inter, Finset.univ_inter, (Finset.mem_powersetCard.mp hS).2],
                by ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]⟩)
          rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        -- Partition `Key` into `ExtKey` (`∀ b, (K.1 b).val = 0 ∨ (K.1 b).val = H`) and `MidKey`
        let ExtKey : Finset Key := Finset.univ.filter (fun K : Key => ∀ b, (K.1 b).val = 0 ∨ (K.1 b).val = H)
        let MidKey : Finset Key := Finset.univ.filter (fun K : Key => ¬ (∀ b, (K.1 b).val = 0 ∨ (K.1 b).val = H))
        have hstep2_mid : degreeLE (j - 1) (fun u => (∑ ω : Ω, P₀ (A_lin ω u)) - ∑ K ∈ ExtKey, P₀ (A_key K u)) := by
          have hgrp : ∀ u, (∑ ω : Ω, P₀ (A_lin ω u)) =
              ∑ K : Key, (∏ b : Fin t, Nat.choose H (K.1 b).val) • P₀ (A_key K u) := by
            intro u
            rw [← Finset.sum_fiberwise_of_maps_to (g := keyOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun K _ => ?_
            have hcongr : ∑ ω ∈ Finset.univ.filter (fun ω : Ω => keyOf ω = K), P₀ (A_lin ω u) =
                ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => keyOf ω = K), P₀ (A_key K u) :=
              Finset.sum_congr rfl fun ω hω => by rw [hA_eq ω, (Finset.mem_filter.mp hω).2]
            rw [hcongr, Finset.sum_const, hkey_card K]
          have hrew : (fun u => (∑ ω : Ω, P₀ (A_lin ω u)) - ∑ K ∈ ExtKey, P₀ (A_key K u)) =
              (fun u => ∑ K ∈ MidKey, (∏ b : Fin t, Nat.choose H (K.1 b).val) • P₀ (A_key K u)) := by
            funext u; rw [hgrp u]
            have hunion : (Finset.univ : Finset Key) = ExtKey ∪ MidKey := by
              ext K; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ExtKey, MidKey]
              first | exact iff_of_true trivial (Classical.em _) | exact iff_of_true trivial (Classical.em _).symm | tauto
            have hdisj : Disjoint ExtKey MidKey := by
              rw [Finset.disjoint_left]; intro K h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            rw [hunion, Finset.sum_union hdisj]
            have hext_one : ∑ K ∈ ExtKey, (∏ b : Fin t, Nat.choose H (K.1 b).val) • P₀ (A_key K u) =
                ∑ K ∈ ExtKey, P₀ (A_key K u) := by
              refine Finset.sum_congr rfl fun K hK => ?_
              have hprod1 : ∏ b : Fin t, Nat.choose H (K.1 b).val = 1 :=
                Finset.prod_eq_one fun b _ => by
                  rcases (Finset.mem_filter.mp hK).2 b with h0 | hH
                  · rw [h0, Nat.choose_zero_right]
                  · rw [hH, Nat.choose_self]
              rw [hprod1, one_nsmul]
            rw [hext_one]; abel
          rw [hrew]
          apply D40dRestriction.degreeLE_sum; intro K hK
          have hnot := (Finset.mem_filter.mp hK).2
          push_neg at hnot
          obtain ⟨b₀, hb₀_ne0, hb₀_neH⟩ := hnot
          have hdvd_b0 : 2 ∣ Nat.choose H (K.1 b₀).val :=
            two_dvd_choose_two_pow (by omega)
              (by
                have hlt := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (K.1 b₀).isLt) hb₀_neH
                dsimp only [H] at hlt; unfold boxH at hlt; exact hlt)
          have hdvd_prod : 2 ∣ ∏ b : Fin t, Nat.choose H (K.1 b).val :=
            dvd_trans hdvd_b0 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b₀))
          apply degreeLE_even_nsmul (by omega) _ hdvd_prod
          have hcomp : (fun u => P₀ (A_key K u)) = (fun u => P₀ (A_key K u + 0)) := by funext u; simp
          rw [hcomp]
          exact D40dRestriction.degreeLE_affine (A_key K) 0 hP₀
        -- Step 3: `∑ K ∈ ExtKey, P₀ (A_key K u) = ∑ V ∈ T.powerset, P₀ (zeroBits ... u)`
        have hstep3_eq : ∀ u : Word (totalLen m),
            (∑ K ∈ ExtKey, P₀ (A_key K u)) =
            ∑ V ∈ T.powerset,
              zeroBits (Finset.univ.filter (fun i => unitOf i ∉ R))
                (zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀) u := by
          intro u
          symm
          refine Finset.sum_bij
            (fun V _ =>
              ((fun b => if (b, r_spec b) ∈ V then ⟨H, by omega⟩ else ⟨0, by omega⟩),
               (fun b idx => decide ((b, (ordEquiv b idx).1) ∈ V))))
            (fun V _ => by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun b => ?_⟩
              by_cases hmem : (b, r_spec b) ∈ V <;> simp [hmem])
            (fun V₁ hV₁ V₂ hV₂ heq => by
              ext ⟨b, r⟩
              have h1 := Finset.mem_powerset.mp hV₁
              have h2 := Finset.mem_powerset.mp hV₂
              by_cases hr_T : (b, r) ∈ T
              · by_cases hr_sp : r = r_spec b
                · subst hr_sp
                  have hkb := congrArg (fun p => (p.1 b).val) heq
                  dsimp only at hkb
                  have hH_ne : H ≠ 0 := Nat.ne_of_gt hH_pos
                  split_ifs at hkb with hm1 hm2 hm2
                  · simp [hm1, hm2]
                  · exact absurd hkb hH_ne
                  · exact absurd hkb.symm hH_ne
                  · simp [hm1, hm2]
                · set idx := (ordEquiv b).symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_T⟩, hr_sp⟩
                  have hord_b := congrArg (fun p => p.2 b idx) heq
                  dsimp only at hord_b
                  have hval : (ordEquiv b idx).1 = r := congrArg Subtype.val ((ordEquiv b).apply_symm_apply _)
                  rw [hval] at hord_b
                  simpa using hord_b
              · exact iff_of_false (fun h => hr_T (h1 h)) (fun h => hr_T (h2 h)))
            (fun K hK => by
              let V : Finset (Fin t × Fin L) :=
                T.filter (fun p =>
                  if p.2 = r_spec p.1 then (K.1 p.1).val = H
                  else ∃ idx : Fin ((T_b p.1).card - 1), p.2 = (ordEquiv p.1 idx).1 ∧ K.2 p.1 idx = true)
              refine ⟨V, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
              ext b l
              · dsimp only
                rcases (Finset.mem_filter.mp hK).2 b with h0 | hH
                · have hnot : (b, r_spec b) ∉ V := by
                    dsimp only [V]
                    simp only [Finset.mem_filter, ite_true, h0, not_and]
                    exact fun _ heq => (Nat.ne_of_gt hH_pos).symm heq
                  rw [if_neg hnot]; exact h0.symm
                · have hmem : (b, r_spec b) ∈ V := by
                    dsimp only [V]
                    exact Finset.mem_filter.mpr ⟨hr_mem b, by simp [hH]⟩
                  rw [if_pos hmem]; exact hH.symm
              · dsimp only [V]
                have hmemT : (b, (ordEquiv b l).1) ∈ T := (Finset.mem_filter.mp (ordEquiv b l).2.1).2
                have hne : (ordEquiv b l).1 ≠ r_spec b := (ordEquiv b l).2.2
                have hiff : (b, (ordEquiv b l).1) ∈ V ↔ K.2 b l = true := by
                  simp only [V, Finset.mem_filter, hmemT, true_and, if_neg hne]
                  constructor
                  · rintro ⟨idx, heq, htrue⟩
                    have := (ordEquiv b).injective (Subtype.ext heq)
                    rwa [this]
                  · intro htrue; exact ⟨l, rfl, htrue⟩
                exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hiff))
            (fun V hV => by
              -- Match the input word to `P₀` coordinate by coordinate!
              unfold zeroBits; congr 1; funext i
              have hV_sub : V ⊆ T := Finset.mem_powerset.mp hV
              dsimp only [zeroBits, A_key, LinearMap.coe_mk, AddHom.coe_mk]
              set b := Classical.choose (exists_unique_block m i)
              have hb_int : blockOffset m b ≤ i.val ∧ i.val < blockOffset m b + m b :=
                (Classical.choose_spec (exists_unique_block m i)).1
              set pos := i.val - blockOffset m b
              have hpos_def : pos = i.val - blockOffset m b := rfl
              have hGL : boxG smax ≤ L := boxG_le_boxL j smax
              have hGD : boxG smax ≤ D := boxG_le_boxD j smax
              -- LHS keeps `u i` iff `i ∉ S_pre ∧ colOf i ∈ V ∧ unitOf i ∈ R`
              have hLHS :
                  (if i ∈ S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V) then (0 : ZMod 2)
                   else if i ∈ Finset.univ.filter (fun i => unitOf i ∉ R) then 0 else u i) =
                  if i ∈ activeSet ∧ unitOf i ∈ R ∧ colOf i ∈ V then u i else 0 := by
                by_cases hpre : i ∈ S_pre <;> by_cases hcol : colOf i ∈ V <;> by_cases huR : unitOf i ∈ R
                · simp [activeSet, hpre, hcol, huR]
                · simp [activeSet, hpre, hcol, huR]
                · simp [activeSet, hpre, hcol, huR]
                · simp [activeSet, hpre, hcol, huR]
                · have hact : i ∈ activeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre, hV_sub hcol⟩
                  simp [hpre, hcol, huR, hact]
                · simp [hpre, hcol, huR]
                · simp [hpre, hcol, huR]
                · simp [hpre, hcol, huR]
              rw [hLHS]
              try dsimp only [A_key, LinearMap.coe_mk, AddHom.coe_mk]
              have hb_i : Classical.choose (exists_unique_block m i) = b := rfl
              have hpos_i : i.val - blockOffset m (Classical.choose (exists_unique_block m i)) = pos := rfl
              try simp_rw [hb_i, hpos_i]
              -- Now evaluate RHS (`A_key K_V u i`)!
              by_cases hex : ∃ (q : ℕ) (hq : q < numPkts b),
                  (⟨pktOffset b + q, by have := hpkt_lt_total b q hq; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R ∧
                  start b + q * L - boxG smax ≤ pos ∧ pos ≤ start b + q * L
              · rw [dif_pos hex]; try simp only [apply_ite Fin.val]
                by_cases hkb : (if (b, r_spec b) ∈ V then H else 0).testBit
                    (pos - (start b + Classical.choose hex * L - boxG smax)) = true
                · try rw [if_pos hkb]
                  -- since `k ∈ {0, H}` and `H = 2 ^ boxG smax`, `k.testBit r = true` iff `k = H` AND `r = boxG smax`,
                  -- i.e. `(b, r_spec b) ∈ V` AND `pos = start b + q * L`!
                  set q := Classical.choose hex
                  have hspec := Classical.choose_spec hex
                  have hq_lt := Classical.choose hspec
                  have hq_R := (Classical.choose_spec hspec).1
                  have hbounds := (Classical.choose_spec hspec).2
                  have hbd : start b + q * L - boxG smax ≤ pos ∧ pos ≤ start b + q * L := hbounds
                  have hVsp : (b, r_spec b) ∈ V := by
                    by_contra hnot; rw [if_neg hnot] at hkb; simp at hkb
                  rw [if_pos hVsp] at hkb
                  have hpos_eq : pos = start b + q * L := by
                    have hk2 : (2 ^ boxG smax).testBit (pos - (start b + q * L - boxG smax)) = true := hkb
                    rw [Nat.testBit_two_pow] at hk2
                    have heq : boxG smax = pos - (start b + q * L - boxG smax) := by simpa using hk2
                    have hg_le : boxG smax ≤ start b := by
                      show boxG smax ≤ 2 * L + (r_spec b).val; omega
                    omega
                  have hi_eq : i = specBitOf b q hq_lt := Fin.ext (by
                    show i.val = blockOffset m b + (start b + q * L); omega)
                  have hcol_eq : colOf i = (b, r_spec b) := by
                    have hmod : pos % L = (r_spec b).val := by
                      rw [hpos_eq]; dsimp only [start]
                      rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (r_spec b).isLt]
                    exact Prod.ext rfl (Fin.ext hmod)
                  have hi_act : i ∈ activeSet := by
                    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, hcol_eq ▸ hV_sub hVsp⟩
                    simp only [S_pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
                    change start b ≤ pos; omega
                  have hi_uR : unitOf i ∈ R := by
                    have hq_div : (pos - start b) / L = q := by
                      rw [hpos_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hL_pos]
                    have hu_eq : unitOf i = ⟨pktOffset b + q, by have := hpkt_lt_total b q hq_lt; omega⟩ := by
                      ext; simp only [unitOf, dif_pos hi_act, b, pos, hq_div]
                    rwa [hu_eq]
                  rw [if_pos ⟨hi_act, hi_uR, hcol_eq ▸ hVsp⟩]
                  have hVsp' : (Classical.choose (exists_unique_block m i),
                      r_spec (Classical.choose (exists_unique_block m i))) ∈ V := hVsp
                  exact congrArg u hi_eq
                · rw [if_neg]
                  · first
                      | (rw [if_neg hkb])
                      | (rw [if_neg]; intro hc; apply hkb; simpa only [apply_ite Fin.val, Fin.val_mk] using hc)
                  rintro ⟨hact, huR, hcolV⟩
                  set q := Classical.choose hex
                  have hspec := Classical.choose_spec hex
                  have hq_lt := Classical.choose hspec
                  have hbounds := (Classical.choose_spec hspec).2
                  have hbd : start b + q * L - boxG smax ≤ pos ∧ pos ≤ start b + q * L := hbounds
                  have hpos_ge : start b ≤ pos := (hactive_in_pkt i hact).1
                  have hpos_eq : pos = start b + q * L := by
                    by_contra hne
                    have hlt : pos < start b + q * L := by omega
                    have hd1 : 1 ≤ start b + q * L - pos := by omega
                    have hdD : start b + q * L - pos ≤ D := by omega
                    have hgap := hr_gap b (start b + q * L - pos) hd1 hdD
                    have hmemT : (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T := by
                      simpa [colOf, b, pos] using (Finset.mem_filter.mp hact).2.2
                    have hr_lt' := (r_spec b).isLt
                    have hmod_sp : (start b + q * L) % L = (r_spec b).val := by
                      dsimp only [start]
                      rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt']
                    have hmod : ((r_spec b).val + L - (start b + q * L - pos)) % L = pos % L := by
                      have hEq_mod : ((r_spec b).val + L - (start b + q * L - pos)) % L =
                          (start b + q * L + L - (start b + q * L - pos)) % L := by
                        rw [show (r_spec b).val + L - (start b + q * L - pos) =
                              (r_spec b).val + (L - (start b + q * L - pos)) by omega,
                            show start b + q * L + L - (start b + q * L - pos) =
                              start b + q * L + (L - (start b + q * L - pos)) by omega,
                            Nat.add_mod (r_spec b).val, Nat.add_mod (start b + q * L), hmod_sp,
                            Nat.mod_eq_of_lt hr_lt']
                      rw [hEq_mod, show start b + q * L + L - (start b + q * L - pos) = pos + L by omega,
                        Nat.add_mod_right]
                    exact hgap (by
                      first
                        | (convert hmemT using 3)
                        | (convert hmemT using 3; exact hmod)
                        | (convert hmemT using 4; exact hmod)
                        | simpa [Fin.ext_iff, hmod] using hmemT)
                  have hcol_eq : colOf i = (b, r_spec b) := by
                    have hmod : pos % L = (r_spec b).val := by
                      rw [hpos_eq]; dsimp only [start]
                      rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (r_spec b).isLt]
                    exact Prod.ext rfl (Fin.ext hmod)
                  have hVsp : (b, r_spec b) ∈ V := hcol_eq ▸ hcolV
                  rw [if_pos hVsp] at hkb
                  have hdiff : pos - (start b + q * L - boxG smax) = boxG smax := by
                    have hg_le : boxG smax ≤ start b := by
                      show boxG smax ≤ 2 * L + (r_spec b).val; omega
                    omega
                  rw [hdiff] at hkb
                  exact hkb (by dsimp only [H, boxH]; exact Nat.testBit_two_pow_self)
              · rw [dif_neg hex]
                by_cases hi' : i ∈ activeSet ∧ unitOf i ∈ R
                · rw [dif_pos hi']
                  by_cases hord : ∃ idx : Fin ((T_b b).card - 1),
                      (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1
                  · rw [dif_pos hord]
                    set idx := Classical.choose hord
                    have hidx := Classical.choose_spec hord
                    by_cases hordV : decide ((b, (ordEquiv b idx).1) ∈ V) = true
                    · rw [if_pos hordV]
                      have hmemV : (b, (ordEquiv b idx).1) ∈ V := by simpa using hordV
                      have hcolV : colOf i ∈ V := by
                        rw [show colOf i = (b, (ordEquiv b idx).1) from Prod.ext rfl hidx]; exact hmemV
                      rw [if_pos ⟨hi'.1, hi'.2, hcolV⟩]
                    · rw [if_neg hordV]
                      have hnotV : (b, (ordEquiv b idx).1) ∉ V := by simpa using hordV
                      have hcol_notV : colOf i ∉ V := by
                        rw [show colOf i = (b, (ordEquiv b idx).1) from Prod.ext rfl hidx]; exact hnotV
                      rw [if_neg (fun h => hcol_notV h.2.2)]
                  · rw [dif_neg hord, if_neg]; rintro ⟨hact, huR, _⟩
                    have hmemT : (b, ⟨pos % L, Nat.mod_lt _ hL_pos⟩) ∈ T := by
                      simpa [colOf, b, pos] using (Finset.mem_filter.mp hact).2.2
                    have hsp : (⟨pos % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = r_spec b := by
                      by_contra hne
                      set idx := (ordEquiv b).symm ⟨⟨pos % L, Nat.mod_lt _ hL_pos⟩,
                        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemT⟩, hne⟩
                      exact hord ⟨idx, by rw [show (ordEquiv b) idx = _ from (ordEquiv b).apply_symm_apply _]⟩
                    have hact_pkt := hactive_in_pkt i hact
                    set q := (pos - start b) / L
                    have hq_lt : q < numPkts b := hact_pkt.2.2.1
                    have hq_R : (⟨pktOffset b + q, by have := hpkt_lt_total b q hq_lt; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R := by
                      have hu_eq : unitOf i = ⟨pktOffset b + q, by have := hpkt_lt_total b q hq_lt; omega⟩ := by
                        ext; simp only [unitOf, dif_pos hact, b, pos, q]
                      rwa [← hu_eq]
                    have hpos_eq : pos = start b + q * L := by
                      have h1 : start b + q * L ≤ pos := hact_pkt.2.2.2.1
                      have h2 : pos < start b + (q + 1) * L - D := lt_of_lt_of_le hact_pkt.2.2.2.2 (min_le_right _ _)
                      have hmod : pos % L = (r_spec b).val := congrArg Fin.val hsp
                      have hmod2 : (start b + q * L) % L = (r_spec b).val := by
                        dsimp only [start]
                        rw [show 2 * L + (r_spec b).val + q * L = (r_spec b).val + (2 + q) * L by ring,
                          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (r_spec b).isLt]
                      have hsub_mod : (pos - (start b + q * L)) % L = 0 := by
                        have hadd : (start b + q * L + (pos - (start b + q * L))) % L = (r_spec b).val := by
                          rw [Nat.add_sub_cancel' h1, hmod]
                        rw [Nat.add_mod, hmod2] at hadd
                        have hlt1 : (pos - (start b + q * L)) % L < L := Nat.mod_lt _ hL_pos
                        have hlt2 := (r_spec b).isLt
                        by_cases hsum : (r_spec b).val + (pos - (start b + q * L)) % L < L
                        · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
                        · rw [show (r_spec b).val + (pos - (start b + q * L)) % L =
                              ((r_spec b).val + (pos - (start b + q * L)) % L - L) + L by omega,
                            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hadd; omega
                      have hsub_lt : pos - (start b + q * L) < L := by
                        have e : (q + 1) * L = q * L + L := Nat.succ_mul q L
                        omega
                      rw [Nat.mod_eq_of_lt hsub_lt] at hsub_mod; omega
                    exact hex ⟨q, hq_lt, hq_R, by omega, by omega⟩
                · rw [dif_neg hi', if_neg (fun h => hi' ⟨h.1, h.2.1⟩)])
        -- Step 4: `(∑ V ∈ T.powerset, zeroBits ... u) - restrictUnits unitOf R Q' u` has `degreeLE (j - 1)`
        have hstep4 : degreeLE (j - 1) (fun u =>
            (∑ V ∈ T.powerset,
              zeroBits (Finset.univ.filter (fun i => unitOf i ∉ R))
                (zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀) u) -
            restrictUnits unitOf R Q' u) := by
          have hrew : (fun u =>
              (∑ V ∈ T.powerset,
                zeroBits (Finset.univ.filter (fun i => unitOf i ∉ R))
                  (zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀) u) -
              restrictUnits unitOf R Q' u) =
              (fun u => ∑ V ∈ T.powerset,
                ((1 - (-1 : ℤ) ^ (T.card - V.card) : ℤ) •
                  zeroBits (Finset.univ.filter (fun i => unitOf i ∉ R))
                    (zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀) u)) := by
            funext u
            have hrQ : restrictUnits unitOf R Q' u =
                ∑ V ∈ T.powerset, (((-1 : ℤ) ^ (T.card - V.card) : ℤ) •
                  zeroBits (Finset.univ.filter (fun i => unitOf i ∉ R))
                    (zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀) u) := by
              unfold restrictUnits Q' zeroBits
              refine Finset.sum_congr rfl fun V _ => congrArg (((-1 : ℤ) ^ (T.card - V.card) : ℤ) • ·) ?_
              first | rfl | (unfold zeroBits; congr 1; funext i; by_cases h : unitOf i ∈ R <;> simp [h]) | (congr 1; funext i; by_cases h : unitOf i ∈ R <;> simp [h])
            rw [hrQ, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun V _ => ?_
            rw [sub_zsmul, one_zsmul]; try exact sub_eq_add_neg _ _
          rw [hrew]
          apply D40dRestriction.degreeLE_sum; intro V _
          have heven' : (2 : ℤ) ∣ (1 - (-1 : ℤ) ^ (T.card - V.card)) := by
            obtain ⟨c, hc⟩ := heven_sign (T.card - V.card); exact ⟨-c, by linarith⟩
          apply hdeg_even_zsmul _ _ _ heven'
          exact D40dRestriction.degreeLE_zeroBits _ (D40dRestriction.degreeLE_zeroBits _ hP₀)
        -- Combine Steps 1, 2, 3, 4!
        have hcomb : (fun u => Φ_total u - restrictUnits unitOf R Q' u) =
            (fun u =>
              (Φ_total u - ∑ ω : Ω, P₀ (A_lin ω u)) +
              ((∑ ω : Ω, P₀ (A_lin ω u)) - ∑ K ∈ ExtKey, P₀ (A_key K u)) +
              ((∑ V ∈ T.powerset,
                zeroBits (Finset.univ.filter (fun i => unitOf i ∉ R))
                  (zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀) u) -
                restrictUnits unitOf R Q' u)) := by
          funext u; rw [← hstep3_eq u]; abel
        rw [hcomb]
        exact D40cMass.degreeLE_add (D40cMass.degreeLE_add hstep1 hstep2_mid) hstep4
      have hrew_tot : Φ_total = fun u => restrictUnits unitOf R Q' u + (Φ_total u - restrictUnits unitOf R Q' u) := by
        funext u; abel
      rw [hrew_tot]
      exact phaseAvg_add_lower_le_exp_neg_Lcost hj (restrictUnits unitOf R Q') _ hdeg_diff
    -- (d) Exact fibre cardinality: `(Fibre.card : ℝ) / 2^(∑ b, m b * (s' b + 1)) = prodProb (totalPkts + totalLen m) q_ext R`
    have hfibre_card :
        (Fibre.card : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, m b * (s' b + 1)) =
          prodProb (totalPkts + totalLen m) q_ext R := by
      -- Factor `Fibre` across blocks `b : Fin t`
      let XHb (b : Fin t) := ZMod (2 ^ m b) × (Fin (s' b) → ZMod (2 ^ m b))
      let Fibre_b (b : Fin t) : Finset (XHb b) :=
        Finset.univ.filter (fun pb : XHb b =>
          ∀ q : Fin (numPkts b),
            isSucc b q.val pb.1 pb.2 ↔
              (⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩ : Fin (totalPkts + totalLen m)) ∈ R)
      have hFibre_prod : Fibre.card = ∏ b : Fin t, (Fibre_b b).card := by
        let eXH : XH ≃ ∀ b : Fin t, XHb b :=
          { toFun := fun p b => (p.1 b, p.2 b)
            invFun := fun f => (fun b => (f b).1, fun b => (f b).2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hcard_pi : Fintype.card (∀ b : Fin t, {pb : XHb b // pb ∈ Fibre_b b}) =
            ∏ b : Fin t, (Fibre_b b).card := by
          rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun b _ => Fintype.card_coe _
        rw [← hcard_pi, ← Finset.card_univ]
        refine Finset.card_bij (fun p hp b => ⟨eXH p b, ?_⟩) ?_ ?_ ?_
        · have hRp : R_of p.1 p.2 = R := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun q => ?_⟩
          let v : Fin (totalPkts + totalLen m) :=
            ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
          have hv_lt : v.val < totalPkts := hpkt_lt_total b q.val q.isLt
          have hblk : Classical.choose (hex_pkt ⟨v.val, hv_lt⟩) = b :=
            (hex_pkt ⟨v.val, hv_lt⟩).unique
              (Classical.choose_spec (hex_pkt ⟨v.val, hv_lt⟩)).1
              ⟨by dsimp only [v]; omega, by dsimp only [v]; omega⟩
          have hq' : v.val - pktOffset b = q.val := by dsimp only [v]; omega
          rw [← hRp]
          dsimp only [R_of, eXH]
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, dif_pos hv_lt]
          rw [dif_pos (show pktOffset b + q.val < totalPkts from hv_lt)]
          have key : ∀ b' : Fin t, b' = b →
              (isSucc b q.val (p.1 b) (p.2 b) ↔
                isSucc b' (pktOffset b + q.val - pktOffset b') (p.1 b') (p.2 b')) := by
            rintro b' rfl
            first | rw [Nat.add_sub_cancel_left] | simp only [Nat.add_sub_cancel_left] | simp [Nat.add_sub_cancel_left] | exact Iff.rfl
          exact key _ hblk
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ heq
          apply eXH.injective; funext b; exact congrArg Subtype.val (congrFun heq b)
        · intro f _
          refine ⟨eXH.symm (fun b => (f b).1), ?_, ?_⟩
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            ext v
            simp only [R_of, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hv
            · set v' : Fin totalPkts := ⟨v.val, hv⟩
              set b := Classical.choose (hex_pkt v')
              have hb_int := (Classical.choose_spec (hex_pkt v')).1
              set q : Fin (numPkts b) := ⟨v.val - pktOffset b, Nat.sub_lt_left_of_lt_add hb_int.1 hb_int.2⟩
              have hv_eq : (⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩ : Fin (totalPkts + totalLen m)) = v :=
                Fin.ext (by dsimp only [q]; exact Nat.add_sub_of_le hb_int.1)
              have hfb := (Finset.mem_filter.mp (f b).2).2 q
              simpa [eXH, hv_eq] using hfb
            · exact iff_of_true trivial (hR_sing v (by omega))
          · funext b; apply Subtype.ext; rfl
      -- Compute `((Fibre_b b).card : ℝ) / (2 : ℝ) ^ (m b * (s' b + 1))` for each block `b`!
      have hblock_prob : ∀ b : Fin t,
          ((Fibre_b b).card : ℝ) / (2 : ℝ) ^ (m b * (s' b + 1)) =
            ∏ q : Fin (numPkts b),
              let v : Fin (totalPkts + totalLen m) :=
                ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
              if v ∈ R then q_ext v else 1 - q_ext v := by
        intro b
        -- Bit-vector equivalence `XHb b ≃ (Fin (m b) → Bool × (Fin (s' b) → Bool))`
        let Cell := Bool × (Fin (s' b) → Bool)
        let Bits := Fin (m b) → Cell
        have hsum_fin_eq_range : ∀ (g : ℕ → Bool),
            (∑ pos : Fin (m b), if g pos.val then 2 ^ pos.val else 0) =
            ∑ r ∈ Finset.range (m b), if g r then 2 ^ r else 0 := fun g =>
          Fin.sum_univ_eq_sum_range (fun r => if g r then 2 ^ r else 0) (m b)
        let mkZMod : (Fin (m b) → Bool) → ZMod (2 ^ m b) := fun g =>
          ((∑ pos : Fin (m b), if g pos then 2 ^ pos.val else 0 : ℕ) : ZMod (2 ^ m b))
        have hmkZMod_bit : ∀ (g : Fin (m b) → Bool) (pos : Fin (m b)),
            (mkZMod g).val.testBit pos.val = g pos := by
          intro g pos
          dsimp only [mkZMod]
          let g' : ℕ → Bool := fun r => if hr : r < m b then g ⟨r, hr⟩ else false
          have hsum : (∑ p : Fin (m b), if g p then 2 ^ p.val else 0) =
              ∑ r ∈ Finset.range (m b), if g' r then 2 ^ r else 0 := by
            rw [← hsum_fin_eq_range g']
            refine Finset.sum_congr rfl fun p _ => by simp [g', p.isLt]
          rw [hsum, hbit_reconstruct (m b) g' pos.val pos.isLt]
          simp [g', pos.isLt]
        have hval_ext : ∀ a c : ZMod (2 ^ m b),
            (∀ pos : Fin (m b), a.val.testBit pos.val = c.val.testBit pos.val) → a = c := by
          intro a c hbits
          apply ZMod.val_injective (2 ^ m b)
          apply Nat.eq_of_testBit_eq; intro r
          by_cases hr : r < m b
          · exact hbits ⟨r, hr⟩
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (ZMod.val_lt a) (Nat.pow_le_pow_right (by norm_num) (by omega))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (ZMod.val_lt c) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        let eBits : XHb b ≃ Bits :=
          { toFun := fun pb pos => (pb.1.val.testBit pos.val, fun l => (pb.2 l).val.testBit pos.val)
            invFun := fun f => (mkZMod (fun pos => (f pos).1), fun l => mkZMod (fun pos => (f pos).2 l))
            left_inv := fun pb => Prod.ext
              (hval_ext _ _ fun pos => hmkZMod_bit _ pos)
              (funext fun l => hval_ext _ _ fun pos => hmkZMod_bit _ pos)
            right_inv := fun f => funext fun pos => Prod.ext
              (hmkZMod_bit _ pos)
              (funext fun l => hmkZMod_bit _ pos) }
        -- Partition `Fin (m b)` into disjoint packet intervals `I_q q` (`q : Fin (numPkts b)`) and `Rest`
        let I_q : Fin (numPkts b) → Finset (Fin (m b)) := fun q =>
          Finset.univ.filter (fun pos : Fin (m b) =>
            start b + q.val * L - D ≤ pos.val ∧ pos.val < min (m b) (start b + (q.val + 1) * L - D))
        let Rest : Finset (Fin (m b)) :=
          Finset.univ.filter (fun pos : Fin (m b) => ∀ q : Fin (numPkts b), pos ∉ I_q q)
        have hI_disj : ∀ q₁ q₂ : Fin (numPkts b), q₁ ≠ q₂ → Disjoint (I_q q₁) (I_q q₂) := by
          intro q₁ q₂ hne
          rw [Finset.disjoint_left]; intro pos h1 h2
          have hb1 := (Finset.mem_filter.mp h1).2
          have hb2 := (Finset.mem_filter.mp h2).2
          have h1r : pos.val < start b + (q₁.val + 1) * L - D := lt_of_lt_of_le hb1.2 (min_le_right _ _)
          have h2r : pos.val < start b + (q₂.val + 1) * L - D := lt_of_lt_of_le hb2.2 (min_le_right _ _)
          have hD_le : D ≤ start b := by dsimp only [start]; omega
          rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h1 := Nat.mul_le_mul_right L (hlt : q₁.val + 1 ≤ q₂.val)
            have hq1 : (q₁.val + 1) * L = q₁.val * L + L := by ring
            have hle : start b + (q₁.val + 1) * L - D ≤ start b + q₂.val * L - D :=
              Nat.sub_le_sub_right (Nat.add_le_add_left h1 _) D
            omega
          · have h1 := Nat.mul_le_mul_right L (hgt : q₂.val + 1 ≤ q₁.val)
            have hq1 : (q₂.val + 1) * L = q₂.val * L + L := by ring
            have hle : start b + (q₂.val + 1) * L - D ≤ start b + q₁.val * L - D :=
              Nat.sub_le_sub_right (Nat.add_le_add_left h1 _) D
            omega
        have hI_card : ∀ q : Fin (numPkts b), (I_q q).card = pktLen b q.val := by
          intro q
          dsimp only [I_q, pktLen]
          set lo := start b + q.val * L - D
          set hi := min (m b) (start b + (q.val + 1) * L - D)
          have hlo_le_hi : lo ≤ hi := by
            have hst_lt : start b + q.val * L < m b := by
              have hq := q.isLt; dsimp only [numPkts] at hq; split_ifs at hq with hsm
              · have hle : q.val ≤ (m b - start b - 1) / L := by omega
                have := Nat.mul_le_mul_right L hle
                have := Nat.div_mul_le_self (m b - start b - 1) L; omega
              · omega
            have hD_le : D ≤ start b := by dsimp only [start]; omega
            have hq1 : (q.val + 1) * L = q.val * L + L := by ring
            exact le_min (by omega) (by rw [hq1]; omega)
          have hhi_le_m : hi ≤ m b := min_le_left _ _
          have hbij : (Finset.univ.filter (fun pos : Fin (m b) => lo ≤ pos.val ∧ pos.val < hi)).card =
              (Finset.range (hi - lo)).card := by
            refine Finset.card_bij (fun pos _ => pos.val - lo)
              (fun pos hpos => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hpos).2; omega))
              (fun p₁ h1 p₂ h2 heq => Fin.ext (by
                have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
              (fun r hr =>
                have hr' := Finset.mem_range.mp hr
                ⟨⟨lo + r, lt_of_lt_of_le (Nat.add_lt_of_lt_sub' hr') hhi_le_m⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                   by dsimp only; exact Nat.le_add_right _ _,
                   by dsimp only; exact Nat.add_lt_of_lt_sub' hr'⟩,
                 by dsimp only; exact Nat.add_sub_cancel_left _ _⟩)
          rw [hbij, Finset.card_range]
        have hpart_card : Rest.card + ∑ q : Fin (numPkts b), pktLen b q.val = m b := by
          have hunion : (Finset.univ : Finset (Fin (m b))) =
              Rest ∪ Finset.univ.biUnion I_q := by
            ext pos; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion,
              Rest, Finset.mem_filter, true_and, true_iff]
            by_cases h : ∀ q : Fin (numPkts b), pos ∉ I_q q
            · left; exact h
            · push_neg at h; right; exact h
          have hdisj_R : Disjoint Rest (Finset.univ.biUnion I_q) := by
            rw [Finset.disjoint_left]; intro pos h1 h2
            rcases Finset.mem_biUnion.mp h2 with ⟨q, _, hq⟩
            exact (Finset.mem_filter.mp h1).2 q hq
          have hcard_u : (Finset.univ : Finset (Fin (m b))).card =
              Rest.card + (Finset.univ.biUnion I_q).card := by
            rw [hunion, Finset.card_union_of_disjoint hdisj_R]
          rw [Finset.card_univ, Fintype.card_fin,
              Finset.card_biUnion (fun q₁ _ q₂ _ hne => hI_disj q₁ q₂ hne)] at hcard_u
          calc Rest.card + ∑ q : Fin (numPkts b), pktLen b q.val
              = Rest.card + ∑ q : Fin (numPkts b), (I_q q).card :=
                congrArg (Rest.card + ·) (Finset.sum_congr rfl fun q _ => (hI_card q).symm)
            _ = m b := hcard_u.symm
        -- Split `Bits ≃ (Rest → Cell) × (∀ q : Fin (numPkts b), I_q q → Cell)`
        let eSplit : Bits ≃ (({pos : Fin (m b) // pos ∈ Rest} → Cell) ×
            (∀ q : Fin (numPkts b), {pos : Fin (m b) // pos ∈ I_q q} → Cell)) :=
          { toFun := fun f => (fun pos => f pos.1, fun q pos => f pos.1)
            invFun := fun p pos =>
              if hR : pos ∈ Rest then p.1 ⟨pos, hR⟩
              else
                have hex : ∃ q : Fin (numPkts b), pos ∈ I_q q := by
                  by_contra hall; push_neg at hall
                  exact hR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
                let q := Classical.choose hex
                p.2 q ⟨pos, Classical.choose_spec hex⟩
            left_inv := fun f => by
              funext pos; by_cases hR : pos ∈ Rest
              · simp [hR]
              · simp [hR]
            right_inv := fun ⟨fR, fQ⟩ => Prod.ext
              (funext fun pos => by simp [pos.2])
              (funext fun q => funext fun pos => by
                have hnotR : pos.1 ∉ Rest := fun hR => (Finset.mem_filter.mp hR).2 q pos.2
                simp only [dif_neg hnotR]
                have hex : ∃ q' : Fin (numPkts b), pos.1 ∈ I_q q' := ⟨q, pos.2⟩
                have hq_eq : Classical.choose hex = q := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hI_disj _ _ hne) (Classical.choose_spec hex) pos.2
                have hfn : ∀ (q' : Fin (numPkts b)) (h : pos.1 ∈ I_q q'),
                    q' = q → fQ q' ⟨pos.1, h⟩ = fQ q pos := by
                  rintro q' h rfl; rfl
                exact hfn _ _ hq_eq) }
        -- Local `isSucc` predicate on `g : {pos : Fin (m b) // pos ∈ I_q q} → Cell`
        let isSuccLoc : ∀ q : Fin (numPkts b), ({pos : Fin (m b) // pos ∈ I_q q} → Cell) → Prop :=
          fun q g =>
            let spec := start b + q.val * L
            (∀ pos : {pos : Fin (m b) // pos ∈ I_q q}, (g pos).1 = false) ∧
            (∀ l : Fin (s' b), l.val < H →
              (∀ pos : {pos : Fin (m b) // pos ∈ I_q q}, pos.1.val ≠ spec - boxG smax → (g pos).2 l = false) ∧
              (∀ pos : {pos : Fin (m b) // pos ∈ I_q q}, pos.1.val = spec - boxG smax →
                (g pos).2 l = (g pos).2 ⟨0, lt_of_lt_of_le hH_pos (hs'_ge b)⟩)) ∧
            (∀ idx : Fin ((T_b b).card - 1),
              let l : Fin (s' b) := ⟨H + idx.val, by dsimp only [s']; omega⟩
              ∀ pos : {pos : Fin (m b) // pos ∈ I_q q},
                (pos.1.val ≤ spec ∨ (⟨pos.1.val % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1) →
                  (g pos).2 l = false)
        -- `isSucc b q.val pb.1 pb.2 ↔ isSuccLoc q ((eSplit (eBits pb)).2 q)`
        have hisSucc_iff : ∀ (pb : XHb b) (q : Fin (numPkts b)),
            isSucc b q.val pb.1 pb.2 ↔ isSuccLoc q ((eSplit (eBits pb)).2 q) := by
          intro pb q
          have hst_lt : start b + q.val * L < m b := by
            have hq := q.isLt; dsimp only [numPkts] at hq; split_ifs at hq with hsm
            · have hle : q.val ≤ (m b - start b - 1) / L := by omega
              have := Nat.mul_le_mul_right L hle
              have := Nat.div_mul_le_self (m b - start b - 1) L; omega
            · omega
          have hsp_in : start b + q.val * L - boxG smax < m b := by omega
          have hsp_mem : (⟨start b + q.val * L - boxG smax, hsp_in⟩ : Fin (m b)) ∈ I_q q := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
              dsimp only; exact Nat.sub_le_sub_left (le_of_lt hg_lt_D) _
            · have hD_le : D ≤ start b := by dsimp only [start]; omega
              have hq1 : (q.val + 1) * L = q.val * L + L := by ring
              have hlt_sub : start b + q.val * L - boxG smax < start b + (q.val + 1) * L - D :=
                lt_of_le_of_lt (Nat.sub_le _ _) (by rw [hq1]; have := hD_lt_L; omega)
              exact lt_min_iff.mpr ⟨lt_of_le_of_lt (Nat.sub_le _ _) hst_lt, hlt_sub⟩
          constructor
          · intro h
            refine ⟨fun pos => h.1 pos.1.val (Finset.mem_filter.mp pos.2).2.1 (Finset.mem_filter.mp pos.2).2.2,
              fun l hl => ⟨fun pos hne => (h.2.1 l hl).1 pos.1.val (Finset.mem_filter.mp pos.2).2.1 (Finset.mem_filter.mp pos.2).2.2 hne,
                fun pos heq => by dsimp only [eSplit, eBits]; first | (rw [heq]; exact (h.2.1 l hl).2) | (simp only [heq]; exact (h.2.1 l hl).2) | simpa [heq] using (h.2.1 l hl).2⟩,
              fun idx pos hcond => h.2.2 idx pos.1.val (Finset.mem_filter.mp pos.2).2.1 (Finset.mem_filter.mp pos.2).2.2 hcond⟩
          · intro h
            refine ⟨fun p hlo hhi => h.1 ⟨⟨p, lt_of_lt_of_le hhi (min_le_left _ _)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩⟩,
              fun l hl => ⟨fun p hlo hhi hne => (h.2.1 l hl).1 ⟨⟨p, lt_of_lt_of_le hhi (min_le_left _ _)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩⟩ hne,
                (h.2.1 l hl).2 ⟨⟨start b + q.val * L - boxG smax, hsp_in⟩, hsp_mem⟩ rfl⟩,
              fun idx p hlo hhi hcond => h.2.2 idx ⟨⟨p, lt_of_lt_of_le hhi (min_le_left _ _)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩⟩ hcond⟩
        -- Count valid assignments `Good_q q` on `I_q q`: exactly `2 ^ (pktSw b q.val)`!
        let Good_q (q : Fin (numPkts b)) : Finset ({pos : Fin (m b) // pos ∈ I_q q} → Cell) :=
          Finset.univ.filter (fun g => isSuccLoc q g)
        have hGood_card : ∀ q : Fin (numPkts b), (Good_q q).card = 2 ^ (pktSw b q.val) := by
          intro q
          let ActiveOrd := Finset.univ.filter (fun idx : Fin ((T_b b).card - 1) =>
            ∃ p, start b + q.val * L < p ∧ p < min (m b) (start b + (q.val + 1) * L - D) ∧
              (⟨p % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1)
          have hst_lt : start b + q.val * L < m b := by
            have hq := q.isLt; dsimp only [numPkts] at hq; split_ifs at hq with hsm
            · have hle : q.val ≤ (m b - start b - 1) / L := by omega
              have := Nat.mul_le_mul_right L hle
              have := Nat.div_mul_le_self (m b - start b - 1) L; omega
            · omega
          have hsp_in : start b + q.val * L - boxG smax < m b := by omega
          let pos_sp : {pos : Fin (m b) // pos ∈ I_q q} :=
            ⟨⟨start b + q.val * L - boxG smax, hsp_in⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by have hg_lt_D : boxG smax < D := by dsimp only [D]; unfold boxD boxh boxG; omega
                   dsimp only; exact Nat.sub_le_sub_left (le_of_lt hg_lt_D) _,
                by
                  have hD_le : D ≤ start b := by dsimp only [start]; omega
                  have hq1 : (q.val + 1) * L = q.val * L + L := by ring
                  have hlt_sub : start b + q.val * L - boxG smax < start b + (q.val + 1) * L - D :=
                    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [hq1]; have := hD_lt_L; omega)
                  exact lt_min_iff.mpr ⟨lt_of_le_of_lt (Nat.sub_le _ _) hst_lt, hlt_sub⟩⟩⟩
          -- For each `idx ∈ ActiveOrd`, there is a UNIQUE position `p ∈ (spec, hi)` with `p % L = ordEquiv b idx`
          have huniq_ord : ∀ idx : Fin ((T_b b).card - 1), ∀ p₁ p₂ : ℕ,
              start b + q.val * L < p₁ → p₁ < min (m b) (start b + (q.val + 1) * L - D) →
              (⟨p₁ % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 →
              start b + q.val * L < p₂ → p₂ < min (m b) (start b + (q.val + 1) * L - D) →
              (⟨p₂ % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 →
              p₁ = p₂ := by
            intro idx p₁ p₂ h1l h1r h1m h2l h2r h2m
            have hq1 : (q.val + 1) * L = q.val * L + L := by ring
            have hD_le : D ≤ start b := by dsimp only [start]; omega
            have h1r' : p₁ < start b + (q.val * L + L) - D := by
              have := lt_of_lt_of_le h1r (min_le_right _ _); rw [hq1] at this; exact this
            have h2r' : p₂ < start b + (q.val * L + L) - D := by
              have := lt_of_lt_of_le h2r (min_le_right _ _); rw [hq1] at this; exact this
            have hmod : p₁ % L = p₂ % L := congrArg Fin.val (h1m.trans h2m.symm)
            have hdiff_lt : p₁ - p₂ < L ∧ p₂ - p₁ < L := ⟨by omega, by omega⟩
            have hdiv1 := Nat.div_add_mod p₁ L
            have hdiv2 := Nat.div_add_mod p₂ L
            generalize hk1 : p₁ / L = k₁ at hdiv1
            generalize hk2 : p₂ / L = k₂ at hdiv2
            have hq_eq : k₁ = k₂ := by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have hm := Nat.mul_le_mul_left L (hlt : k₁ + 1 ≤ k₂); simp only [Nat.mul_succ] at hm; omega
              · have hm := Nat.mul_le_mul_left L (hgt : k₂ + 1 ≤ k₁); simp only [Nat.mul_succ] at hm; omega
            subst hq_eq; omega
          -- Bijection between `Good_q q` and `Bool × ({idx // idx ∈ ActiveOrd} → Bool)`
          have hcard_bij : (Good_q q).card =
              Fintype.card (Bool × ({idx : Fin ((T_b b).card - 1) // idx ∈ ActiveOrd} → Bool)) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij
              (fun g _ =>
                ((g pos_sp).2 ⟨0, lt_of_lt_of_le hH_pos (hs'_ge b)⟩,
                 fun idx =>
                   let hex := (Finset.mem_filter.mp idx.2).2
                   let p := Classical.choose hex
                   let hp := Classical.choose_spec hex
                   (g ⟨⟨p, lt_of_lt_of_le hp.2.1 (min_le_left _ _)⟩,
                     Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p]; have hp1 := hp.1; omega, hp.2.1⟩⟩).2
                     ⟨H + idx.1.val, by dsimp only [s']; omega⟩))
              (fun _ _ => Finset.mem_univ _)
              (fun g₁ hg₁ g₂ hg₂ heq => by
                have h1 := (Finset.mem_filter.mp hg₁).2
                have h2 := (Finset.mem_filter.mp hg₂).2
                have hsp_eq := congrArg Prod.fst heq
                have hord_eq := congrArg Prod.snd heq
                funext pos; exact Prod.ext (by rw [h1.1 pos, h2.1 pos]) (funext fun l => by
                  by_cases hl : l.val < H
                  · by_cases hpos_sp : pos.1.val = start b + q.val * L - boxG smax
                    · have hpeq : pos = pos_sp := Subtype.ext (Fin.ext hpos_sp)
                      rw [hpeq, (h1.2.1 l hl).2 pos_sp rfl, (h2.2.1 l hl).2 pos_sp rfl]
                      dsimp only at hsp_eq; exact hsp_eq
                    · rw [(h1.2.1 l hl).1 pos hpos_sp, (h2.2.1 l hl).1 pos hpos_sp]
                  · set idx : Fin ((T_b b).card - 1) := ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩
                    have hl_eq : l = ⟨H + idx.val, by dsimp only [s']; omega⟩ := Fin.ext (by dsimp only [idx]; omega)
                    rw [hl_eq]
                    by_cases hcond : pos.1.val ≤ start b + q.val * L ∨
                        (⟨pos.1.val % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ≠ (ordEquiv b idx).1
                    · rw [h1.2.2 idx pos hcond, h2.2.2 idx pos hcond]
                    · push_neg at hcond
                      have hmem_act : idx ∈ ActiveOrd := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                        ⟨pos.1.val, hcond.1, (Finset.mem_filter.mp pos.2).2.2, hcond.2⟩⟩
                      have hpeq := congrFun hord_eq ⟨idx, hmem_act⟩
                      have hp_uniq : Classical.choose (Finset.mem_filter.mp hmem_act).2 = pos.1.val := by
                        have hspec := Classical.choose_spec (Finset.mem_filter.mp hmem_act).2
                        exact huniq_ord idx _ pos.1.val hspec.1 hspec.2.1 hspec.2.2
                          hcond.1 (Finset.mem_filter.mp pos.2).2.2 hcond.2
                      have hsub_eq : (⟨⟨Classical.choose (Finset.mem_filter.mp hmem_act).2,
                          lt_of_lt_of_le (Classical.choose_spec (Finset.mem_filter.mp hmem_act).2).2.1 (min_le_left _ _)⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                            Nat.le_trans (Nat.sub_le _ _) (le_of_lt (Classical.choose_spec (Finset.mem_filter.mp hmem_act).2).1),
                            (Classical.choose_spec (Finset.mem_filter.mp hmem_act).2).2.1⟩⟩ :
                          {pos : Fin (m b) // pos ∈ I_q q}) = pos :=
                        Subtype.ext (Fin.ext hp_uniq)
                      dsimp only at hpeq; rw [hsub_eq] at hpeq; exact hpeq))
              (fun ⟨bsp, bord⟩ _ => by
                let g : {pos : Fin (m b) // pos ∈ I_q q} → Cell := fun pos =>
                  (false, fun l =>
                    if hl : l.val < H then
                      if pos.1.val = start b + q.val * L - boxG smax then bsp else false
                    else
                      let idx : Fin ((T_b b).card - 1) := ⟨l.val - H, by have := l.isLt; dsimp only [s'] at this; omega⟩
                      if hcond : start b + q.val * L < pos.1.val ∧
                          (⟨pos.1.val % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1 then
                        bord ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                          ⟨pos.1.val, hcond.1, (Finset.mem_filter.mp pos.2).2.2, hcond.2⟩⟩⟩
                      else false)
                refine ⟨g, ?_, ?_⟩
                · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
                  refine ⟨fun _ => rfl, fun l hl => ⟨fun pos hne => by simp [g, hl, hne],
                    fun pos heq => by simp [g, hl, heq, hH_pos]⟩,
                    fun idx pos hcond => by
                      have hnot : ¬ (H + idx.val < H) := by omega
                      have hlt := idx.isLt
                      have hidx_eq : (⟨H + idx.val - H, by omega⟩ : Fin ((T_b b).card - 1)) = idx :=
                        Fin.ext (by dsimp only; omega)
                      have hnotc : ¬ (start b + q.val * L < pos.1.val ∧
                          (⟨pos.1.val % L, Nat.mod_lt _ hL_pos⟩ : Fin L) = (ordEquiv b idx).1) := by
                        rcases hcond with hle | hne <;> [intro h; intro h]
                        · omega
                        · exact hne h.2
                      simp [g, hnot, hidx_eq, hnotc]⟩
                · refine Prod.ext (by simp [g, pos_sp, hH_pos]) (funext fun idx => ?_)
                  have hspec := Classical.choose_spec (Finset.mem_filter.mp idx.2).2
                  have hnot : ¬ (H + idx.1.val < H) := by omega
                  have hlt := idx.1.isLt
                  have hidx_eq : (⟨H + idx.1.val - H, by omega⟩ : Fin ((T_b b).card - 1)) = idx.1 :=
                    Fin.ext (by dsimp only; omega)
                  simp only [g, dif_neg hnot]
                  rw [dif_pos ⟨hspec.1, by simpa [hidx_eq] using hspec.2.2⟩]
                  congr 1; exact Subtype.ext hidx_eq)
          rw [hcard_bij, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_coe]
          dsimp only [pktSw, ActiveOrd]; rw [pow_add, pow_one, mul_comm]
        -- Now compute `(Fibre_b b).card` via `eSplit ∘ eBits`!
        have hCell_card : Fintype.card Cell = 2 ^ (s' b + 1) := by
          simp [Cell, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, pow_succ']
        have hFibre_b_card : (Fibre_b b).card =
            2 ^ ((s' b + 1) * Rest.card) *
            ∏ q : Fin (numPkts b),
              let v : Fin (totalPkts + totalLen m) :=
                ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
              if v ∈ R then 2 ^ (pktSw b q.val)
              else (2 ^ ((s' b + 1) * pktLen b q.val) - 2 ^ (pktSw b q.val)) := by
          let Choice_q (q : Fin (numPkts b)) : Finset ({pos : Fin (m b) // pos ∈ I_q q} → Cell) :=
            let v : Fin (totalPkts + totalLen m) :=
              ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
            if v ∈ R then Good_q q else Finset.univ \ Good_q q
          have hChoice_card : ∀ q : Fin (numPkts b),
              (Choice_q q).card =
                let v : Fin (totalPkts + totalLen m) :=
                  ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
                if v ∈ R then 2 ^ (pktSw b q.val)
                else (2 ^ ((s' b + 1) * pktLen b q.val) - 2 ^ (pktSw b q.val)) := by
            intro q
            dsimp only [Choice_q]
            split_ifs
            · exact hGood_card q
            · have hsub : Good_q q ⊆ Finset.univ := Finset.subset_univ _
              have hadd := Finset.card_sdiff_add_card_eq_card hsub
              have huniv_card : (Finset.univ : Finset ({pos : Fin (m b) // pos ∈ I_q q} → Cell)).card =
                  2 ^ ((s' b + 1) * pktLen b q.val) := by
                rw [Finset.card_univ, Fintype.card_fun, hCell_card, Fintype.card_coe, hI_card q, ← pow_mul]
              rw [hGood_card q, huniv_card] at hadd; omega
          have hRest_card : Fintype.card ({pos : Fin (m b) // pos ∈ Rest} → Cell) =
              2 ^ ((s' b + 1) * Rest.card) := by
            rw [Fintype.card_fun, hCell_card, Fintype.card_coe, ← pow_mul]
          have hprod_card : Fintype.card (({pos : Fin (m b) // pos ∈ Rest} → Cell) ×
              (∀ q : Fin (numPkts b), {g : {pos : Fin (m b) // pos ∈ I_q q} → Cell // g ∈ Choice_q q})) =
              2 ^ ((s' b + 1) * Rest.card) * ∏ q : Fin (numPkts b), (Choice_q q).card := by
            rw [Fintype.card_prod, hRest_card, Fintype.card_pi]
            congr 1; exact Finset.prod_congr rfl fun q _ => Fintype.card_coe _
          have hpc : (∏ q : Fin (numPkts b), (Choice_q q).card) =
              ∏ q : Fin (numPkts b),
                let v : Fin (totalPkts + totalLen m) :=
                  ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
                if v ∈ R then 2 ^ (pktSw b q.val)
                else (2 ^ ((s' b + 1) * pktLen b q.val) - 2 ^ (pktSw b q.val)) :=
            Finset.prod_congr rfl fun q _ => hChoice_card q
          rw [← hpc, ← hprod_card, ← Finset.card_univ]
          refine Finset.card_bij
            (fun pb hpb =>
              ((eSplit (eBits pb)).1,
               fun q => ⟨(eSplit (eBits pb)).2 q, by
                 have hmem := (Finset.mem_filter.mp hpb).2 q
                 rw [hisSucc_iff pb q] at hmem
                 dsimp only [Choice_q]
                 split_ifs with hvR
                 · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.mpr hvR⟩
                 · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hg => hvR (hmem.mp (Finset.mem_filter.mp hg).2)⟩⟩))
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ _ p₂ _ heq => by
              apply eBits.injective; apply eSplit.injective
              refine Prod.ext (funext fun pos => congrFun (congrArg Prod.fst heq) pos)
                (funext fun q => funext fun pos =>
                  congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd heq) q)) pos))
            (fun ⟨fR, fQ⟩ _ => by
              let pb := eBits.symm (eSplit.symm (fR, fun q => (fQ q).1))
              refine ⟨pb, ?_, ?_⟩
              · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun q => ?_⟩
                rw [hisSucc_iff pb q]
                have h2 : (eSplit (eBits pb)).2 q = (fQ q).1 := by simp [pb]
                rw [h2]
                have hfq := (fQ q).2
                dsimp only [Choice_q] at hfq
                split_ifs at hfq with hvR
                · exact iff_of_true (Finset.mem_filter.mp hfq).2 hvR
                · exact iff_of_false (fun h => (Finset.mem_sdiff.mp hfq).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) hvR
              · refine Prod.ext (funext fun pos => by simp [pb])
                  (funext fun q => Subtype.ext (funext fun pos => by simp [pb])))
        -- Divide by `(2 : ℝ) ^ (m b * (s' b + 1))` and match `q_ext`!
        rw [hFibre_b_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
        have hden_split : (2 : ℝ) ^ (m b * (s' b + 1)) =
            (2 : ℝ) ^ ((s' b + 1) * Rest.card) *
            ∏ q : Fin (numPkts b), (2 : ℝ) ^ ((s' b + 1) * pktLen b q.val) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← Finset.mul_sum, ← mul_add, hpart_card, mul_comm]
        rw [hden_split, mul_div_mul_left _ _ (by positivity), ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        let v : Fin (totalPkts + totalLen m) :=
          ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
        have hv_lt : v.val < totalPkts := hpkt_lt_total b q.val q.isLt
        have hblk : Classical.choose (hex_pkt ⟨v.val, hv_lt⟩) = b :=
          (hex_pkt ⟨v.val, hv_lt⟩).unique
            (Classical.choose_spec (hex_pkt ⟨v.val, hv_lt⟩)).1
            ⟨by dsimp only [v]; omega, by dsimp only [v]; omega⟩
        have hq_val : v.val - pktOffset b = q.val := by dsimp only [v]; omega
        have hqext_eq : q_ext v = (2 : ℝ) ^ (pktSw b q.val) / (2 : ℝ) ^ ((s' b + 1) * pktLen b q.val) := by
          dsimp only [q_ext]; rw [dif_pos hv_lt]; simp only [hblk, hq_val]
        dsimp only; rw [hqext_eq]
        have hsw_le : 2 ^ (pktSw b q.val) ≤ 2 ^ ((s' b + 1) * pktLen b q.val) := by
          have hq1 := (hq_ext_bounds v).2
          rw [hqext_eq, div_le_one (by positivity)] at hq1
          exact_mod_cast hq1
        split_ifs
        · push_cast; rfl
        · rw [Nat.cast_sub hsw_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_div,
            div_self (by positivity)]
      -- Combine across `b : Fin t` and match `prodProb`!
      have hprod_split :
          prodProb (totalPkts + totalLen m) q_ext R =
            ∏ b : Fin t, ∏ q : Fin (numPkts b),
              let v : Fin (totalPkts + totalLen m) :=
                ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
              if v ∈ R then q_ext v else 1 - q_ext v := by
        unfold prodProb
        -- Rewrite `∏ u ∈ R, q_ext u * ∏ u ∈ univ \ R, (1 - q_ext u)` as `∏ u : Fin (totalPkts + totalLen m), if u ∈ R then q_ext u else 1 - q_ext u`
        have hite_prod : (∏ u ∈ R, q_ext u) * (∏ u ∈ Finset.univ \ R, (1 - q_ext u)) =
            ∏ u : Fin (totalPkts + totalLen m), if u ∈ R then q_ext u else 1 - q_ext u := by
          have hunion : (Finset.univ : Finset (Fin (totalPkts + totalLen m))) = R ∪ (Finset.univ \ R) := by
            ext u; simp [em]
          have hdisj : Disjoint R (Finset.univ \ R) := Finset.disjoint_sdiff
          conv_rhs => rw [hunion, Finset.prod_union hdisj]
          congr 1
          · exact Finset.prod_congr rfl fun u hu => by rw [if_pos hu]
          · exact Finset.prod_congr rfl fun u hu => by rw [if_neg (Finset.mem_sdiff.mp hu).2]
        rw [hite_prod]
        -- Factors with `u.val ≥ totalPkts` are `q_ext u = 1` (since `u ∈ R` by `hR_sing`)
        have hdrop_sing :
            (∏ u : Fin (totalPkts + totalLen m), if u ∈ R then q_ext u else 1 - q_ext u) =
            ∏ u : Fin totalPkts,
              let v : Fin (totalPkts + totalLen m) := ⟨u.val, by omega⟩
              if v ∈ R then q_ext v else 1 - q_ext v := by
          have hpart : (Finset.univ : Finset (Fin (totalPkts + totalLen m))) =
              Finset.univ.filter (fun u => u.val < totalPkts) ∪
              Finset.univ.filter (fun u => totalPkts ≤ u.val) := by
            ext u; simp; omega
          have hdisj : Disjoint (Finset.univ.filter (fun u : Fin (totalPkts + totalLen m) => u.val < totalPkts))
              (Finset.univ.filter (fun u : Fin (totalPkts + totalLen m) => totalPkts ≤ u.val)) := by
            rw [Finset.disjoint_left]; intro u h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          rw [hpart, Finset.prod_union hdisj]
          have htail1 : ∏ u ∈ Finset.univ.filter (fun u : Fin (totalPkts + totalLen m) => totalPkts ≤ u.val),
              (if u ∈ R then q_ext u else 1 - q_ext u) = 1 :=
            Finset.prod_eq_one fun u hu => by
              have hge := (Finset.mem_filter.mp hu).2
              rw [if_pos (hR_sing u hge)]; simp [q_ext, show ¬ (u.val < totalPkts) by omega]
          rw [htail1, mul_one]
          symm
          refine Finset.prod_bij (fun u _ => (⟨u.val, by omega⟩ : Fin (totalPkts + totalLen m)))
            (fun u _ => by simp [u.isLt])
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun u hu => ⟨⟨u.val, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hdrop_sing]
        -- Group `Fin totalPkts` by block `b : Fin t` and `q : Fin (numPkts b)`
        symm
        rw [show (∏ b : Fin t, ∏ q : Fin (numPkts b),
            let v : Fin (totalPkts + totalLen m) :=
              ⟨pktOffset b + q.val, by have := hpkt_lt_total b q.val q.isLt; omega⟩
            if v ∈ R then q_ext v else 1 - q_ext v) =
          ∏ p : Σ b : Fin t, Fin (numPkts b),
            let v : Fin (totalPkts + totalLen m) :=
              ⟨pktOffset p.1 + p.2.val, by have := hpkt_lt_total p.1 p.2.val p.2.isLt; omega⟩
            if v ∈ R then q_ext v else 1 - q_ext v
          from (Fintype.prod_sigma (fun p : Σ b : Fin t, Fin (numPkts b) =>
            let v : Fin (totalPkts + totalLen m) :=
              ⟨pktOffset p.1 + p.2.val, by have := hpkt_lt_total p.1 p.2.val p.2.isLt; omega⟩
            if v ∈ R then q_ext v else 1 - q_ext v)).symm]
        refine Finset.prod_bij
          (fun p _ => (⟨pktOffset p.1 + p.2.val, hpkt_lt_total p.1 p.2.val p.2.isLt⟩ : Fin totalPkts))
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ _ p₂ _ heq => by
            have hval : pktOffset p₁.1 + p₁.2.val = pktOffset p₂.1 + p₂.2.val := congrArg Fin.val heq
            have hpk : ∀ b, pktOffset b = blockOffset numPkts b := fun b => rfl
            have hval' := hval; simp only [hpk] at hval'
            have hval2 : pktOffset p₁.1 + p₁.2.val = pktOffset p₂.1 + p₂.2.val := hval
            have hb : p₁.1 = p₂.1 := by
              have hlt := hpkt_lt_total p₁.1 p₁.2.val p₁.2.isLt
              refine (hex_pkt ⟨pktOffset p₁.1 + p₁.2.val, hlt⟩).unique
                ⟨Nat.le_add_right _ _, by have := p₁.2.isLt; show pktOffset p₁.1 + p₁.2.val < pktOffset p₁.1 + numPkts p₁.1; omega⟩ ⟨?_, ?_⟩
              · show pktOffset p₂.1 ≤ pktOffset p₁.1 + p₁.2.val; omega
              · have := p₂.2.isLt; show pktOffset p₁.1 + p₁.2.val < pktOffset p₂.1 + numPkts p₂.1; omega
            cases p₁ with | mk b₁ q₁ =>
            cases p₂ with | mk b₂ q₂ =>
            dsimp only at hb hval; subst hb
            congr 1; exact Fin.ext (by omega))
          (fun u _ => by
            set b := Classical.choose (hex_pkt u)
            have hb_int : pktOffset b ≤ u.val ∧ u.val < pktOffset b + numPkts b :=
              (Classical.choose_spec (hex_pkt u)).1
            have hpk : ∀ b, pktOffset b = blockOffset numPkts b := fun b => rfl
            simp only [hpk] at hb_int ⊢
            exact ⟨⟨b, ⟨u.val - blockOffset numPkts b, by omega⟩⟩, Finset.mem_univ _,
              Fin.ext (by show blockOffset numPkts b + (u.val - blockOffset numPkts b) = u.val; omega)⟩)
          (fun _ _ => rfl)
      rw [hFibre_prod, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib, hprod_split]
      exact Finset.prod_congr rfl fun b _ => hblock_prob b
    -- Combine `horbit`, `hper_p`, and `hfibre_card`!
    calc ‖∑ p ∈ Fibre, cubeTerm p‖ / (2 : ℝ) ^ (∑ b : Fin t, m b * (s' b + 1))
        = ‖∑ p ∈ Fibre, ((∑ u : Word (totalLen m), cubeTerm (xorSw p u)) / (2 : ℂ) ^ totalLen m)‖ /
            (2 : ℝ) ^ (∑ b : Fin t, m b * (s' b + 1)) := by rw [horbit]
      _ ≤ (∑ p ∈ Fibre, ‖(∑ u : Word (totalLen m), cubeTerm (xorSw p u)) / (2 : ℂ) ^ totalLen m‖) /
            (2 : ℝ) ^ (∑ b : Fin t, m b * (s' b + 1)) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ ≤ (∑ _p ∈ Fibre, Real.exp (-Lcost j (restrictUnits unitOf R Q'))) /
            (2 : ℝ) ^ (∑ b : Fin t, m b * (s' b + 1)) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => hper_p p hp) (by positivity)
      _ = ((Fibre.card : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, m b * (s' b + 1))) *
            Real.exp (-Lcost j (restrictUnits unitOf R Q')) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
      _ = prodProb (totalPkts + totalLen m) q_ext R *
            Real.exp (-Lcost j (restrictUnits unitOf R Q')) := by
          rw [hfibre_card]
  · -- Case 1: `R` misses some `u ≥ totalPkts`, so `Fibre = ∅`
    push_neg at hR_sing
    obtain ⟨u₀, hu₀_ge, hu₀_not⟩ := hR_sing
    have hemp : Finset.univ.filter (fun p : XH => R_of p.1 p.2 = R) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hEq
      have hmem : u₀ ∈ R_of p.1 p.2 := by
        simp [R_of, show ¬ (u₀.val < totalPkts) by omega]
      rw [hEq] at hmem
      exact hu₀_not hmem
    rw [hemp, Finset.sum_empty, norm_zero, zero_div]
    apply mul_nonneg
    · unfold prodProb
      exact mul_nonneg
        (Finset.prod_nonneg fun u _ => le_trans (by positivity) (hq_ext_bounds u).1)
        (Finset.prod_nonneg fun u _ => by linarith [(hq_ext_bounds u).2])
    · exact le_of_lt (Real.exp_pos _)

end

/-- Main theorem: unconditional proof of `DigitSums.H1A.InternalSpecs.prop_box` with explicit primitive-recursive
scale function `boxK`. -/
theorem prop_box_proved : DigitSums.H1A.InternalSpecs.prop_box := by
  refine ⟨boxK, computable_boxK, ?_⟩
  intro j t smax hj ht htj hsmax M m s hm hs P hP
  set H : ℕ := boxH smax
  set D : ℕ := boxD j smax
  set L : ℕ := boxL j smax
  set N_int : ℕ := 2 ^ (t * L)
  set E_pkt : ℕ := (H + j) * L
  set R_den : ℕ := restrDenom j j E_pkt
  set C_loss : ℕ := 2 * L * t + j * t * N_int
  set C_exp : ℕ := 2 * N_int * 2 ^ (t * (H + j)) * R_den
  have hboxK_eq : boxK (Nat.pair j (Nat.pair t smax)) = 2 * C_loss + C_exp + 10 := by
    simp [boxK, Nat.unpair_pair, H, D, L, N_int, E_pkt, R_den, C_loss, C_exp]
  have hM_eq : M = ((2 * C_loss + C_exp + 10 : ℕ) : ℝ) + 1 := by
    dsimp only [M]; rw [hboxK_eq]
  have hM_ge11 : (11 : ℝ) ≤ M := by
    rw [hM_eq]; push_cast
    have h1 : (0 : ℝ) ≤ (C_loss : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (C_exp : ℝ) := Nat.cast_nonneg _
    linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hM_ge_loss : 2 * (C_loss : ℝ) + 1 ≤ M := by
    rw [hM_eq]; push_cast
    have h2 : (0 : ℝ) ≤ (C_exp : ℝ) := Nat.cast_nonneg _
    linarith
  have hM_ge_exp : (C_exp : ℝ) ≤ M := by
    rw [hM_eq]; push_cast
    have h1 : (0 : ℝ) ≤ (C_loss : ℝ) := Nat.cast_nonneg _
    linarith
  set P₀ : Phase (totalLen m) := anchoredPhase m P
  have hP₀ : degreeLE j P₀ := degreeLE_anchoredPhase m hP
  have hL₀_nn : 0 ≤ Lcost j P₀ := D40dRestriction.Lcost_nonneg hj D40cMass.lem_mass_proved hP₀
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- Case split on whether `Lcost j P₀` is small (`≤ 2 * C_loss + 1`) or large
  by_cases hsmall : Lcost j P₀ ≤ 2 * (C_loss : ℝ) + 1
  · -- Small cost: trivial bound `cartesianBoxNorm ≤ 1 ≤ M * exp(-L₀ / M)`
    have hnorm_le1 : cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤ 1 :=
      cartesianBoxNorm_le_one m s _ (fun x => le_of_eq (phaseVal_norm P _))
    have hdiv_le1 : Lcost j P₀ / M ≤ 1 := (div_le_one hM_pos).mpr (le_trans hsmall hM_ge_loss)
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(Lcost j P₀ / M)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp1_le_M : Real.exp 1 ≤ M := by linarith [Real.exp_one_lt_d9]
    have h1_le : (1 : ℝ) ≤ M * Real.exp (-(Lcost j P₀ / M)) := by
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ M * Real.exp (-1) := mul_le_mul_of_nonneg_right hexp1_le_M (le_of_lt (Real.exp_pos _))
        _ ≤ M * Real.exp (-(Lcost j P₀ / M)) := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hM_pos)
    exact le_trans hnorm_le1 h1_le
  · -- Large cost: `2 * C_loss + 1 < Lcost j P₀`
    push_neg at hsmall
    have hL_pos : 0 < L := by dsimp only [L]; unfold boxL boxD boxh boxH boxG; positivity
    -- Step 1: Zero the first `2 * L` bits of every block
    let S_low : Finset (Fin (totalLen m)) := Finset.univ.filter (fun i =>
      let b := Classical.choose (exists_unique_block m i)
      i.val - blockOffset m b < 2 * L)
    have hS_low_card : S_low.card ≤ 2 * L * t := by
      have hinj : S_low.card ≤ (Finset.univ : Finset (Fin t × Fin (2 * L))).card := by
        refine Finset.card_le_card_of_injOn
          (fun i =>
            let b := Classical.choose (exists_unique_block m i)
            if hlt : i.val - blockOffset m b < 2 * L then (b, ⟨i.val - blockOffset m b, hlt⟩)
            else (b, ⟨0, by omega⟩))
          (fun _ _ => Finset.mem_univ _) ?_
        intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁.val - blockOffset m (Classical.choose (exists_unique_block m i₁)) < 2 * L :=
          (Finset.mem_filter.mp hi₁).2
        have h2 : i₂.val - blockOffset m (Classical.choose (exists_unique_block m i₂)) < 2 * L :=
          (Finset.mem_filter.mp hi₂).2
        dsimp only at heq
        rw [dif_pos h1, dif_pos h2] at heq
        simp only [Prod.mk.injEq] at heq
        have hb1 := (Classical.choose_spec (exists_unique_block m i₁)).1
        have hb2 := (Classical.choose_spec (exists_unique_block m i₂)).1
        have hb1_b2 : blockOffset m (Classical.choose (exists_unique_block m i₂)) ≤ i₁.val ∧
            i₁.val < blockOffset m (Classical.choose (exists_unique_block m i₂)) +
              m (Classical.choose (exists_unique_block m i₂)) := by
          rw [← heq.1]; exact hb1
        have hpos_eq : i₁.val - blockOffset m (Classical.choose (exists_unique_block m i₂)) =
            i₂.val - blockOffset m (Classical.choose (exists_unique_block m i₂)) := by
          have heq2 : i₁.val - blockOffset m (Classical.choose (exists_unique_block m i₁)) =
              i₂.val - blockOffset m (Classical.choose (exists_unique_block m i₂)) :=
            Fin.ext_iff.mp heq.2
          rw [heq.1] at heq2
          exact heq2
        have h1_bo := hb1_b2.1
        have h2_bo := hb2.1
        exact Fin.ext (by omega)
      simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hinj
    set P₁ : Phase (totalLen m) := zeroBits S_low P₀
    have hP₁ : degreeLE j P₁ := D40dRestriction.degreeLE_zeroBits S_low hP₀
    have hL₁_ge : Lcost j P₀ - ((2 * L * t : ℕ) : ℝ) ≤ Lcost j P₁ := by
      have hz := (D40cMass.lem_mass_proved.2 (totalLen m) j hj).2.2.2.2 P₀ S_low hP₀
      have hcardR : (S_low.card : ℝ) * Real.log 2 ≤ ((2 * L * t : ℕ) : ℝ) := by
        calc (S_low.card : ℝ) * Real.log 2
            ≤ (S_low.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
          _ = (S_low.card : ℝ) := mul_one _
          _ ≤ ((2 * L * t : ℕ) : ℝ) := by exact_mod_cast hS_low_card
      linarith
    have hL₁_pos : 0 < Lcost j P₁ := by
      have hle : (2 * L * t : ℝ) ≤ (C_loss : ℝ) := by
        dsimp only [C_loss]; push_cast
        linarith [show (0 : ℝ) ≤ (j * t * N_int : ℝ) by positivity]
      push_cast at hL₁_ge
      linarith
    -- Deduce `2 * L < m b` for every block `b : Fin t`
    have hm_gt : ∀ b : Fin t, 2 * L < m b := by
      intro b₀
      by_contra hle; push_neg at hle
      have hP₁_zero : P₁ = (0 : Phase (totalLen m)) := by
        funext w
        dsimp only [P₁, P₀, zeroBits]
        apply anchoredPhase_eq_zero_of_block_zero m P b₀
        intro i hi1 hi2
        have hblk : Classical.choose (exists_unique_block m i) = b₀ :=
          (exists_unique_block m i).unique (Classical.choose_spec (exists_unique_block m i)).1 ⟨hi1, hi2⟩
        have hi_mem : i ∈ S_low := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [hblk]; omega
        simp [hi_mem]
      rw [hP₁_zero, D40dRestriction.Lcost_zero_eq_zero hj D40cMass.lem_mass_proved] at hL₁_pos
      linarith
    -- Step 2: Periodic coloring `Fin (totalLen m) → Fin (t * L)` and maximizing Möbius component `T`
    let colOf : Fin (totalLen m) → Fin t × Fin L := fun i =>
      let b := Classical.choose (exists_unique_block m i)
      (b, ⟨(i.val - blockOffset m b) % L, Nat.mod_lt _ hL_pos⟩)
    let colFin : Fin (totalLen m) → Fin (t * L) := fun i => finProdFinEquiv (colOf i)
    let S_deg : Finset (Finset (Fin (t * L))) := Finset.univ.filter (fun V => V.card ≤ j)
    have hP₁_decomp : P₁ = fun x => ∑ V ∈ S_deg, colorComp id colFin V P₁ x := by
      funext x
      rw [← D40dRestriction.colorComp_sum id colFin P₁ x]
      symm
      rw [Finset.sum_subset (Finset.filter_subset _ _)]
      intro V _ hnot
      simp only [S_deg, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact D40dRestriction.colorComp_vanish_of_gt_deg id colFin V P₁ hP₁ hnot x
    have hcomp_deg : ∀ V : Finset (Fin (t * L)), degreeLE j (colorComp id colFin V P₁) := by
      intro V; unfold colorComp
      apply D40dRestriction.degreeLE_sum; intro W _
      apply D40dRestriction.degreeLE_zsmul
      have hrew : (fun x => P₁ (keepColorSet id colFin W x)) =
          restrictUnits id (Finset.univ.filter (fun i => colFin i ∈ W)) P₁ := by
        funext x; exact (D40dRestriction.restrictUnits_preimage_eq id colFin W P₁ x).symm
      rw [hrew]; exact D40dRestriction.degreeLE_restrictUnits _ _ hP₁
    have hL₁_sum : Lcost j P₁ ≤ ∑ V ∈ S_deg, Lcost j (colorComp id colFin V P₁) := by
      calc Lcost j P₁
          = Lcost j (fun x => ∑ V ∈ S_deg, colorComp id colFin V P₁ x) := by rw [← hP₁_decomp]
        _ ≤ ∑ V ∈ S_deg, Lcost j (colorComp id colFin V P₁) :=
            D40dRestriction.Lcost_sum_le hj D40cMass.lem_mass_proved S_deg _ (fun V _ => hcomp_deg V)
    have hS_deg_ne : S_deg.Nonempty := ⟨∅, by simp [S_deg]⟩
    obtain ⟨T_fin, hT_fin_mem, hT_fin_max⟩ :=
      Finset.exists_max_image S_deg (fun V => Lcost j (colorComp id colFin V P₁)) hS_deg_ne
    have hT_fin_card : T_fin.card ≤ j := (Finset.mem_filter.mp hT_fin_mem).2
    have hS_deg_card : S_deg.card ≤ N_int := by
      calc S_deg.card ≤ (Finset.univ : Finset (Finset (Fin (t * L)))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (t * L) := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hcomp_nn : 0 ≤ Lcost j (colorComp id colFin T_fin P₁) :=
      D40dRestriction.Lcost_nonneg hj D40cMass.lem_mass_proved (hcomp_deg T_fin)
    have hL₁_le_max : Lcost j P₁ ≤ (N_int : ℝ) * Lcost j (colorComp id colFin T_fin P₁) := by
      calc Lcost j P₁
          ≤ ∑ V ∈ S_deg, Lcost j (colorComp id colFin V P₁) := hL₁_sum
        _ ≤ ∑ _V ∈ S_deg, Lcost j (colorComp id colFin T_fin P₁) :=
            Finset.sum_le_sum fun V hV => hT_fin_max V hV
        _ = (S_deg.card : ℝ) * Lcost j (colorComp id colFin T_fin P₁) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N_int : ℝ) * Lcost j (colorComp id colFin T_fin P₁) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS_deg_card) hcomp_nn
    have hcomp_pos : 0 < Lcost j (colorComp id colFin T_fin P₁) := by
      have hN_pos : (0 : ℝ) < (N_int : ℝ) := by unfold N_int; positivity
      nlinarith
    -- Map `T_fin` back to `T : Finset (Fin t × Fin L)`
    let T : Finset (Fin t × Fin L) := T_fin.image finProdFinEquiv.symm
    have hT_card : T.card ≤ j := by
      rw [Finset.card_image_of_injective _ finProdFinEquiv.symm.injective]
      exact hT_fin_card
    let T_b : Fin t → Finset (Fin L) := fun b =>
      (Finset.univ : Finset (Fin L)).filter (fun r => (b, r) ∈ T)
    -- Every block `b` meets `T` (otherwise `colorComp id colFin T_fin P₁ = 0` by anchoring)
    have hT_b_ne : ∀ b : Fin t, (T_b b).Nonempty := by
      intro b₀
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcomp_zero : colorComp id colFin T_fin P₁ = (0 : Phase (totalLen m)) := by
        funext w
        unfold colorComp
        refine Finset.sum_eq_zero fun W hW => ?_
        have hWT : W ⊆ T_fin := Finset.mem_powerset.mp hW
        have hzero_term : P₁ (keepColorSet id colFin W w) = 0 := by
          dsimp only [P₁, P₀, zeroBits]
          apply anchoredPhase_eq_zero_of_block_zero m P b₀
          intro i hi1 hi2
          have hblk : Classical.choose (exists_unique_block m i) = b₀ :=
            (exists_unique_block m i).unique (Classical.choose_spec (exists_unique_block m i)).1 ⟨hi1, hi2⟩
          have hnotW : colFin i ∉ W := by
            intro hmemW
            have hmemT : colOf i ∈ T := by
              dsimp only [T]
              exact Finset.mem_image.mpr ⟨colFin i, hWT hmemW, finProdFinEquiv.symm_apply_apply _⟩
            have hr_mem : (colOf i).2 ∈ T_b b₀ := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              have hf : (colOf i).1 = b₀ := by dsimp only [colOf]; exact hblk
              rwa [← hf]
            rw [hne] at hr_mem; exact Finset.notMem_empty _ hr_mem
          split_ifs
          · rfl
          · simp [keepColorSet, hnotW]
        rw [hzero_term, smul_zero]
      rw [hcomp_zero, D40dRestriction.Lcost_zero_eq_zero hj D40cMass.lem_mass_proved] at hcomp_pos
      linarith
    -- Step 3: Cyclic gap in every block `b`
    have hgap_ineq : (D + 2) * j ≤ L := by
      dsimp only [L, boxL, D]
      have hD_ge2 : 2 ≤ boxD j smax := by
        unfold boxD boxh boxH boxG
        nlinarith [Nat.one_le_pow smax 2 (by norm_num)]
      nlinarith
    have hex_gap : ∀ b : Fin t, ∃ r ∈ T_b b, ∀ d : ℕ, 1 ≤ d → d ≤ D →
        (⟨(r.val + L - d) % L, Nat.mod_lt _ hL_pos⟩ : Fin L) ∉ T_b b := fun b =>
      exists_cyclic_gap hL_pos (by omega) hgap_ineq (T_b b) (hT_b_ne b)
        (le_trans (Finset.card_le_card_of_injOn (fun r => (b, r))
          (fun r hr => (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)) hT_card)
    let r_spec : Fin t → Fin L := fun b => Classical.choose (hex_gap b)
    have hr_mem : ∀ b : Fin t, (b, r_spec b) ∈ T := fun b =>
      (Finset.mem_filter.mp (Classical.choose_spec (hex_gap b)).1).2
    have hr_gap : ∀ b : Fin t, ∀ d : ℕ, 1 ≤ d → d ≤ D →
        (b, (⟨((r_spec b).val + L - d) % L, Nat.mod_lt _ hL_pos⟩ : Fin L)) ∉ T := by
      intro b d hd1 hdD hmemT
      exact (Classical.choose_spec (hex_gap b)).2 d hd1 hdD
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemT⟩)
    -- Step 4: Zero the prefix `[2 * L, start b)` inside `T` (`≤ |T| ≤ j` bits) to get `Q'`
    let start : Fin t → ℕ := fun b => 2 * L + (r_spec b).val
    let S_pre : Finset (Fin (totalLen m)) := Finset.univ.filter (fun i =>
      let b := Classical.choose (exists_unique_block m i)
      i.val - blockOffset m b < start b)
    let Q' : Phase (totalLen m) :=
      fun w => ∑ V ∈ T.powerset,
        (((-1 : ℤ) ^ (T.card - V.card) : ℤ) •
          zeroBits (S_pre ∪ Finset.univ.filter (fun i => colOf i ∉ V)) P₀ w)
    let S_mid : Finset (Fin (totalLen m)) := Finset.univ.filter (fun i =>
      let b := Classical.choose (exists_unique_block m i)
      2 * L ≤ i.val - blockOffset m b ∧ i.val - blockOffset m b < start b ∧ colOf i ∈ T)
    have hS_mid_card : S_mid.card ≤ j := by
      refine le_trans ?_ hT_card
      refine Finset.card_le_card_of_injOn colOf (fun i hi => (Finset.mem_filter.mp hi).2.2.2) ?_
      intro i₁ hi₁ i₂ hi₂ hcol_eq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      set b₁ := Classical.choose (exists_unique_block m i₁)
      set b₂ := Classical.choose (exists_unique_block m i₂)
      have hb_eq : b₁ = b₂ := by
        have := congrArg Prod.fst hcol_eq; simpa [colOf, b₁, b₂] using this
      have hmod_eq : (i₁.val - blockOffset m b₁) % L = (i₂.val - blockOffset m b₂) % L := by
        have := congrArg (fun p => p.2.val) hcol_eq; simpa [colOf, b₁, b₂] using this
      have h1_ge : 2 * L ≤ i₁.val - blockOffset m b₁ := h1.1
      have h1_lt : i₁.val - blockOffset m b₁ < start b₁ := h1.2.1
      have h2_ge : 2 * L ≤ i₂.val - blockOffset m b₂ := h2.1
      have h2_lt : i₂.val - blockOffset m b₂ < start b₂ := h2.2.1
      have hb1_int := (Classical.choose_spec (exists_unique_block m i₁)).1
      have hb2_int := (Classical.choose_spec (exists_unique_block m i₂)).1
      have hr_lt := (r_spec b₂).isLt
      have hb1_b2 : blockOffset m b₂ ≤ i₁.val ∧ i₁.val < blockOffset m b₂ + m b₂ := by
        rw [← hb_eq]; exact hb1_int
      have h1_ge' : 2 * L ≤ i₁.val - blockOffset m b₂ := by
        rw [← hb_eq]; exact h1_ge
      have h1_lt' : i₁.val - blockOffset m b₂ < start b₂ := by
        rw [← hb_eq]; exact h1_lt
      have hmod_eq' : (i₁.val - blockOffset m b₂) % L = (i₂.val - blockOffset m b₂) % L := calc
        (i₁.val - blockOffset m b₂) % L = (i₁.val - blockOffset m b₁) % L := by rw [hb_eq]
        _ = (i₂.val - blockOffset m b₂) % L := hmod_eq
      have hpos1_eq : i₁.val - blockOffset m b₂ = 2 * L + (i₁.val - blockOffset m b₂) % L := by
        have hlt : i₁.val - blockOffset m b₂ - 2 * L < L := by dsimp only [start] at h1_lt'; omega
        have hm1 : (i₁.val - blockOffset m b₂) % L = i₁.val - blockOffset m b₂ - 2 * L := by
          conv_lhs =>
            rw [show i₁.val - blockOffset m b₂ = (i₁.val - blockOffset m b₂ - 2 * L) + 2 * L by omega]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        omega
      have hpos2_eq : i₂.val - blockOffset m b₂ = 2 * L + (i₂.val - blockOffset m b₂) % L := by
        have hlt : i₂.val - blockOffset m b₂ - 2 * L < L := by dsimp only [start] at h2_lt; omega
        have hm2 : (i₂.val - blockOffset m b₂) % L = i₂.val - blockOffset m b₂ - 2 * L := by
          conv_lhs =>
            rw [show i₂.val - blockOffset m b₂ = (i₂.val - blockOffset m b₂ - 2 * L) + 2 * L by omega]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
        omega
      have h1_bo := hb1_b2.1
      have h2_bo := hb2_int.1
      exact Fin.ext (by omega)
    have hQ'_eq : Q' = zeroBits S_mid (colorComp id colFin T_fin P₁) := by
      funext w
      dsimp only [Q', zeroBits, colorComp, P₁]
      symm
      refine Finset.sum_bij (fun W _ => W.image finProdFinEquiv.symm) ?_ ?_ ?_ ?_
      · intro W hW
        rw [Finset.mem_powerset] at hW ⊢
        exact Finset.image_subset_image hW
      · intro W₁ _ W₂ _ heq
        ext c
        have hiff := Finset.ext_iff.mp heq (finProdFinEquiv.symm c)
        simp only [Finset.mem_image] at hiff
        constructor
        · intro hc
          rcases hiff.mp ⟨c, hc, rfl⟩ with ⟨c', hc', hcc'⟩
          rwa [finProdFinEquiv.symm.injective hcc'] at hc'
        · intro hc
          rcases hiff.mpr ⟨c, hc, rfl⟩ with ⟨c', hc', hcc'⟩
          rwa [finProdFinEquiv.symm.injective hcc'] at hc'
      · intro V hV
        refine ⟨V.image finProdFinEquiv, ?_, ?_⟩
        · rw [Finset.mem_powerset] at hV ⊢
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
          have hpT := hV hp
          dsimp only [T] at hpT
          rcases Finset.mem_image.mp hpT with ⟨c', hc', hcc'⟩
          have : finProdFinEquiv p = c' := by rw [← hcc', Equiv.apply_symm_apply]
          rwa [this]
        · ext p; simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨p', hp', rfl⟩, hEq⟩
            have : p' = p := by simpa using hEq
            rwa [← this]
          · intro hp; exact ⟨finProdFinEquiv p, ⟨p, hp, rfl⟩, finProdFinEquiv.symm_apply_apply p⟩
      · intro W hW
        have hWT : W ⊆ T_fin := Finset.mem_powerset.mp hW
        have hcardT : T.card = T_fin.card :=
          Finset.card_image_of_injective _ finProdFinEquiv.symm.injective
        have hcardW : (W.image finProdFinEquiv.symm).card = W.card :=
          Finset.card_image_of_injective _ finProdFinEquiv.symm.injective
        rw [hcardT, hcardW]
        congr 1; congr 1; funext i
        have hmem_iff : colFin i ∈ W ↔ colOf i ∈ W.image finProdFinEquiv.symm := by
          simp only [Finset.mem_image, colFin]
          constructor
          · intro h; exact ⟨finProdFinEquiv (colOf i), h, finProdFinEquiv.symm_apply_apply _⟩
          · rintro ⟨c, hc, heq⟩
            have : c = finProdFinEquiv (colOf i) := by rw [← heq, Equiv.apply_symm_apply]
            rwa [← this]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, keepColorSet, id_eq]
        by_cases h1 : i ∈ S_pre ∨ colOf i ∉ W.image finProdFinEquiv.symm
        · rw [if_pos h1]
          by_cases hlow : i ∈ S_low
          · rw [if_pos hlow]
          · rw [if_neg hlow]
            by_cases hW_i : colFin i ∈ W
            · rw [if_pos hW_i]
              have hcol_in : colOf i ∈ W.image finProdFinEquiv.symm := hmem_iff.mp hW_i
              have hpre : i ∈ S_pre := h1.resolve_right (not_not.mpr hcol_in)
              have hcol_T : colOf i ∈ T := Finset.image_subset_image hWT hcol_in
              have hmid : i ∈ S_mid := by
                rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hpre).2, hcol_T⟩
                simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hlow
                exact hlow
              rw [if_pos hmid]
            · rw [if_neg hW_i]
        · rw [if_neg h1]
          push_neg at h1
          have hnot_low : i ∉ S_low := by
            intro hlow
            have h1' : i.val - blockOffset m (Classical.choose (exists_unique_block m i)) < 2 * L :=
              (Finset.mem_filter.mp hlow).2
            have hpre : i ∈ S_pre := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              dsimp only [start]; omega
            exact h1.1 hpre
          have hnot_mid : i ∉ S_mid := by
            intro hmid
            have hpre : i ∈ S_pre := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmid).2.2.1⟩
            exact h1.1 hpre
          rw [if_neg hnot_low, if_pos (hmem_iff.mpr h1.2), if_neg hnot_mid]
    have hLQ'_ge : Lcost j P₀ / (2 * (N_int : ℝ)) ≤ Lcost j Q' := by
      have hz := (D40cMass.lem_mass_proved.2 (totalLen m) j hj).2.2.2.2
        (colorComp id colFin T_fin P₁) S_mid (hcomp_deg T_fin)
      rw [← hQ'_eq] at hz
      have hmid_le : (S_mid.card : ℝ) * Real.log 2 ≤ (j : ℝ) := by
        calc (S_mid.card : ℝ) * Real.log 2
            ≤ (S_mid.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg _)
          _ = (S_mid.card : ℝ) := mul_one _
          _ ≤ (j : ℝ) := by exact_mod_cast hS_mid_card
      have hN_pos : (0 : ℝ) < (N_int : ℝ) := by unfold N_int; positivity
      have hloss_le : ((2 * L * t : ℕ) : ℝ) + (N_int : ℝ) * (j : ℝ) ≤ (C_loss : ℝ) := by
        dsimp only [C_loss]
        have hjt : j * N_int ≤ j * t * N_int := by
          have : j ≤ j * t := Nat.le_mul_of_pos_right j ht
          exact Nat.mul_le_mul_right N_int this
        have hnat : 2 * L * t + j * N_int ≤ 2 * L * t + j * t * N_int := Nat.add_le_add_left hjt _
        have hR : ((2 * L * t + j * N_int : ℕ) : ℝ) ≤ ((2 * L * t + j * t * N_int : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR ⊢; linarith
      rw [div_le_iff₀ (by positivity)]
      have h1 : Lcost j P₀ - ((2 * L * t : ℕ) : ℝ) ≤ (N_int : ℝ) * (Lcost j Q' + (j : ℝ)) := by
        calc Lcost j P₀ - ((2 * L * t : ℕ) : ℝ)
            ≤ Lcost j P₁ := hL₁_ge
          _ ≤ (N_int : ℝ) * Lcost j (colorComp id colFin T_fin P₁) := hL₁_le_max
          _ ≤ (N_int : ℝ) * (Lcost j Q' + (j : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN_pos)
      have h2 : Lcost j P₀ - (C_loss : ℝ) ≤ (N_int : ℝ) * Lcost j Q' := by
        push_cast at h1 hloss_le
        linarith only [h1, hloss_le]
      linarith only [h2, hsmall]
    -- Step 5: Chain `cartesianBoxNorm_anchoredPhase`, `cartesianBoxNorm_mono`, and `box_avg_le_restriction_of_packets`
    let s' : Fin t → ℕ := fun b => H + (T_b b).card - 1
    have hs_le_s' : ∀ b : Fin t, s b ≤ s' b := fun b => by
      have h1 : s b ≤ smax := (hs b).2
      have h2 : smax ≤ H := le_of_lt (Nat.lt_two_pow_self (n := smax))
      have h3 : 1 ≤ (T_b b).card := Finset.one_le_card.mpr (hT_b_ne b)
      dsimp only [s']; omega
    have hbox_avg := box_avg_le_restriction_of_packets hj ht htj hsmax m hm_gt P₀ hP₀ T hT_card
      r_spec hr_mem hr_gap
    have hsum_s'_le : ∑ b : Fin t, s' b ≤ t * (H + j) := by
      calc ∑ b : Fin t, s' b
          ≤ ∑ _b : Fin t, (H + j) := Finset.sum_le_sum fun b _ => by
              have hle : (T_b b).card ≤ j := le_trans
                (Finset.card_le_card_of_injOn (fun r => (b, r))
                  (fun r hr => (Finset.mem_filter.mp hr).2)
                  (fun _ _ _ _ h => (Prod.mk.inj h).2)) hT_card
              dsimp only [s']; omega
        _ = t * (H + j) := by simp
    have hR_den_pos : (0 : ℝ) < (R_den : ℝ) := by
      exact_mod_cast restrDenom_pos (j := j) (b := j) (E := E_pkt) (by omega)
    have hexp_chain :
        Lcost j P₀ / M ≤ (Lcost j Q' / (R_den : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) := by
      have hCexp_pos : (0 : ℝ) < (C_exp : ℝ) := by
        dsimp only [C_exp]; push_cast
        have hN_pos : (0 : ℝ) < (N_int : ℝ) := by unfold N_int; positivity
        positivity
      have hpow_le : (2 : ℝ) ^ (∑ b : Fin t, s' b) ≤ (2 : ℝ) ^ (t * (H + j)) :=
        pow_le_pow_right₀ (by norm_num) hsum_s'_le
      calc Lcost j P₀ / M
          ≤ Lcost j P₀ / (C_exp : ℝ) := div_le_div_of_nonneg_left hL₀_nn hCexp_pos hM_ge_exp
        _ = (Lcost j P₀ / (2 * (N_int : ℝ)) / (R_den : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (t * (H + j))) := by
            dsimp only [C_exp]; push_cast
            have hN_ne : (N_int : ℝ) ≠ 0 := by unfold N_int; positivity
            have hR_ne : (R_den : ℝ) ≠ 0 := ne_of_gt hR_den_pos
            have h2_ne : (2 : ℝ) ^ (t * (H + j)) ≠ 0 := by positivity
            field_simp [hN_ne, hR_ne, h2_ne]
        _ ≤ (Lcost j Q' / (R_den : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (t * (H + j))) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hLQ'_ge (le_of_lt hR_den_pos)) (by positivity)
        _ ≤ (Lcost j Q' / (R_den : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) := by
            have hLQ'_nn : 0 ≤ Lcost j Q' := le_trans (by positivity) hLQ'_ge
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hLQ'_nn (le_of_lt hR_den_pos))
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow_le
    calc cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x))
        = cartesianBoxNorm m s (fun x => phaseVal P₀ (concatCyclic m x)) :=
          cartesianBoxNorm_anchoredPhase m s (fun b => by have := (hs b).1; omega) P
      _ ≤ cartesianBoxNorm m s' (fun x => phaseVal P₀ (concatCyclic m x)) :=
          cartesianBoxNorm_mono m s s' hs_le_s' _
      _ = (‖cartesianBoxAvg m s' (fun x => phaseVal P₀ (concatCyclic m x))‖) ^
            ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) := rfl
      _ ≤ (Real.exp (-(Lcost j Q' / (R_den : ℝ)))) ^ ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b)) :=
          Real.rpow_le_rpow (norm_nonneg _) hbox_avg (by positivity)
      _ = Real.exp (-(Lcost j Q' / (R_den : ℝ)) * ((1 : ℝ) / (2 : ℝ) ^ (∑ b : Fin t, s' b))) := by
          rw [← Real.exp_mul]
      _ ≤ Real.exp (-(Lcost j P₀ / M)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ ≤ M * Real.exp (-(Lcost j P₀ / M)) := by
          have hCexp_ge1 : (1 : ℝ) ≤ (C_exp : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (by
              dsimp only [C_exp, N_int, R_den]
              have : 0 < restrDenom j j E_pkt := restrDenom_pos (by omega)
              positivity : 0 < C_exp)
          have h1M : (1 : ℝ) ≤ M := le_trans hCexp_ge1 hM_ge_exp
          exact le_mul_of_one_le_left (Real.exp_pos _).le h1M

end

end D40dBox
