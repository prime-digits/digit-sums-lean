import Mathlib
import DigitSums.D8RowResidual6

/-!
# D8-RES4, continued: the inner sum of the type I estimate of Proposition `pvcc-prop:hbot`

Paper: D8 (`central_without_the_note.tex`, md5 `9f926721…`), proof of Proposition
`pvcc-prop:hbot`, Regime 1, type I: "Split `b = b₀ + 2^t j` (`b₀ ∈ (ℤ/2^tℤ)^×`,
`0 ≤ j < N₁/2^t + 1`). On each residue class `b₀`, `H_bot(ab mod 2^t) = H_bot(ab₀ mod 2^t)` is
constant in `j`, so the `j`-sum is a geometric series of frequency `ϑa2^t = ϑ'a`, bounded by
`min(X/(a2^t) + 1, (2‖ϑ'a‖)^{-1})`. Summing over `b₀ mod 2^t` (factor `2^t`) …"

* `geom_range_le`: `|Σ_{j<J} e(jθ)| ≤ 1/(2‖θ‖)`.
* `typeI_inner`: for `t ≥ 1`, every `a`, `N`, `ϑ`:
  `|Σ_{1≤b<N, b odd} H_bot(ab mod 2^t) e(ϑab)| ≤ 2^t (N/2^t + 1)` and, if `‖ϑa2^t‖ > 0`,
  `≤ 2^t/(2‖ϑa2^t‖)` — the paper's display, Lean-checked.
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual7

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.ClassicalIneq

/-- Geometric series: `|Σ_{j<J} e(jθ)| ≤ 1/(2‖θ‖)` for `‖θ‖ > 0`. -/
theorem geom_range_le (θ : ℝ) (hθ : 0 < dn θ) (J : ℕ) :
    ‖∑ j ∈ range J, eC (j * θ)‖ ≤ 1 / (2 * dn θ) := by
  simp_rw [eC_natMul]
  have hz : 0 < ‖eC θ - 1‖ := lt_of_lt_of_le (by linarith) (four_dn_le θ)
  have hgeom : ‖∑ k ∈ range J, eC θ ^ k‖ * ‖eC θ - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc ‖eC θ ^ J - 1‖ ≤ ‖eC θ ^ J‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eC, one_pow, norm_one]; norm_num
  have h4 := four_dn_le θ
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (∑ k ∈ range J, eC θ ^ k)]

/-- `j ↦ b₀ + 2^t j`. -/
def emb (t b0 : ℕ) : ℕ ↪ ℕ :=
  ⟨fun j => b0 + 2 ^ t * j, fun x y h =>
    Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)⟩

@[simp] theorem emb_apply (t b0 j : ℕ) : emb t b0 j = b0 + 2 ^ t * j := rfl

/-- The residue class `b ≡ b₀ (mod 2^t)` of odd `b ∈ [1, N)`, for odd `b₀ < 2^t`, is
`{b₀ + 2^t j : j < J}` with `J = (N + 2^t - 1 - b₀)/2^t`. -/
theorem fiber_eq {t N b0 : ℕ} (ht : 1 ≤ t) (hb0 : b0 < 2 ^ t) (hodd : Odd b0) :
    ((Ico 1 N).filter Odd).filter (fun b => b % 2 ^ t = b0) =
      (range ((N + 2 ^ t - 1 - b0) / 2 ^ t)).map
        (emb t b0) := by
  have hP : 0 < 2 ^ t := by positivity
  have hb1 : 1 ≤ b0 := hodd.pos
  have key : ∀ j : ℕ, b0 + 2 ^ t * j < N ↔ j < (N + 2 ^ t - 1 - b0) / 2 ^ t := by
    intro j
    rw [show j < (N + 2 ^ t - 1 - b0) / 2 ^ t ↔ j + 1 ≤ (N + 2 ^ t - 1 - b0) / 2 ^ t from
      Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hP, add_mul, one_mul, mul_comm j]
    generalize 2 ^ t * j = q
    generalize 2 ^ t = P at *
    omega
  have hev : ∀ j : ℕ, Even (2 ^ t * j) := fun j =>
    (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right j
  ext b
  simp only [mem_filter, mem_Ico, mem_map, mem_range, emb_apply]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _⟩, hmod⟩
    have hb := Nat.mod_add_div b (2 ^ t)
    rw [hmod] at hb
    refine ⟨b / 2 ^ t, (key _).1 (by rw [hb]; exact h2), hb⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨⟨by omega, (key j).2 hj⟩, hodd.add_even (hev j)⟩, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]

theorem fiber_even {t N b0 : ℕ} (ht : 1 ≤ t) (heven : ¬ Odd b0) :
    ((Ico 1 N).filter Odd).filter (fun b => b % 2 ^ t = b0) = ∅ := by
  ext b
  simp only [mem_filter, mem_Ico, Finset.notMem_empty, iff_false, not_and]
  intro h1 hmod
  have hodd := h1.2
  have h2 : (2 : ℕ) ∣ 2 ^ t := dvd_pow_self 2 (by omega)
  have : b % 2 = b0 % 2 := by rw [← hmod, Nat.mod_mod_of_dvd b h2]
  rw [Nat.odd_iff] at hodd
  rw [Nat.not_odd_iff_even, Nat.even_iff] at heven
  omega

theorem Hbot_mul_shift (n t a b0 j : ℕ) :
    Hbot n t (a * (b0 + 2 ^ t * j)) = Hbot n t (a * b0) := by
  have : (a * (b0 + 2 ^ t * j)) % 2 ^ t = (a * b0) % 2 ^ t := by
    rw [mul_add, show a * (2 ^ t * j) = 2 ^ t * (a * j) by ring, Nat.add_mul_mod_self_left]
  unfold Hbot; rw [this]

/-- **The inner sum of the type I estimate** (proof of Proposition `pvcc-prop:hbot`, Regime 1,
type I): for `t ≥ 1`, `|Σ_{1≤b<N, b odd} H_bot(ab mod 2^t) e(ϑab)| ≤ 2^t (N/2^t + 1)`, and
`≤ 2^t/(2‖ϑa2^t‖)` when `‖ϑa2^t‖ > 0`. -/
theorem typeI_inner {t : ℕ} (ht : 1 ≤ t) (n a N : ℕ) (ϑ : ℝ) :
    ‖∑ b ∈ (Ico 1 N).filter Odd, ((Hbot n t (a * b) : ℤ) : ℂ) * D8Interfaces.e (ϑ * (a * b : ℕ))‖ ≤
      2 ^ t * ((N : ℝ) / 2 ^ t + 1) ∧
    (0 < dn (ϑ * a * 2 ^ t) →
      ‖∑ b ∈ (Ico 1 N).filter Odd, ((Hbot n t (a * b) : ℤ) : ℂ) * D8Interfaces.e (ϑ * (a * b : ℕ))‖ ≤
        2 ^ t * (1 / (2 * dn (ϑ * a * 2 ^ t)))) := by
  have hP : 0 < 2 ^ t := by positivity
  set F : ℕ → ℂ := fun b => ((Hbot n t (a * b) : ℤ) : ℂ) * D8Interfaces.e (ϑ * (a * b : ℕ)) with hF
  set θ := ϑ * a * 2 ^ t with hθ
  set S := (Ico 1 N).filter Odd
  have hmaps : ∀ b ∈ S, b % 2 ^ t ∈ range (2 ^ t) := fun b _ => mem_range.2 (Nat.mod_lt b hP)
  rw [← sum_fiberwise_of_maps_to hmaps]
  -- one fiber
  have hfib : ∀ b0 ∈ range (2 ^ t), ∃ J : ℕ, (J : ℝ) ≤ (N : ℝ) / 2 ^ t + 1 ∧
      ‖∑ b ∈ S.filter (fun b => b % 2 ^ t = b0), F b‖ ≤ ‖∑ j ∈ range J, eC (j * θ)‖ ∧
      ‖∑ j ∈ range J, eC (j * θ)‖ ≤ J := by
    intro b0 hb0
    have hb0' := mem_range.1 hb0
    by_cases hodd : Odd b0
    · refine ⟨(N + 2 ^ t - 1 - b0) / 2 ^ t, ?_, ?_, ?_⟩
      · have h1 : (N + 2 ^ t - 1 - b0) / 2 ^ t ≤ N / 2 ^ t + 1 := by
          calc (N + 2 ^ t - 1 - b0) / 2 ^ t ≤ (N + 2 ^ t * 1) / 2 ^ t :=
                Nat.div_le_div_right (by omega)
            _ = N / 2 ^ t + 1 := by rw [Nat.add_mul_div_left _ _ hP]
        have h2 : ((N / 2 ^ t : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ t := by
          have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ t); push_cast at this; exact this
        have h1' : (((N + 2 ^ t - 1 - b0) / 2 ^ t : ℕ) : ℝ) ≤ ((N / 2 ^ t + 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at h1'; linarith
      · rw [fiber_eq ht hb0' hodd, sum_map]
        have : ∀ j ∈ range ((N + 2 ^ t - 1 - b0) / 2 ^ t),
            F (emb t b0 j) =
            (((Hbot n t (a * b0) : ℤ) : ℂ) * D8Interfaces.e (ϑ * (a * b0 : ℕ))) * eC (j * θ) := by
          intro j _
          simp only [hF, emb_apply]
          rw [Hbot_mul_shift]
          have : D8Interfaces.e (ϑ * ((a * (b0 + 2 ^ t * j) : ℕ) : ℝ)) =
              D8Interfaces.e (ϑ * (a * b0 : ℕ)) * eC (j * θ) := by
            unfold D8Interfaces.e eC
            rw [← Complex.exp_add]; congr 1; rw [hθ]; push_cast; ring
          rw [this]; ring
        rw [sum_congr rfl this, ← mul_sum, norm_mul, norm_mul]
        have h1 : ‖(((Hbot n t (a * b0) : ℤ) : ℂ))‖ = 1 := D8RowResidual2.norm_Hbot _ _ _
        have h2 : ‖D8Interfaces.e (ϑ * (a * b0 : ℕ))‖ = 1 := by
          unfold D8Interfaces.e; exact norm_eC _
        rw [h1, h2, one_mul, one_mul]
      · refine (norm_sum_le _ _).trans ?_
        simp [norm_eC]
    · refine ⟨0, by positivity, ?_, by simp⟩
      rw [fiber_even ht hodd]; simp
  constructor
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ b0 ∈ range (2 ^ t), ‖∑ b ∈ S.filter (fun b => b % 2 ^ t = b0), F b‖
        ≤ ∑ _b0 ∈ range (2 ^ t), ((N : ℝ) / 2 ^ t + 1) := by
          refine sum_le_sum (fun b0 hb0 => ?_)
          obtain ⟨J, hJ, h1, h2⟩ := hfib b0 hb0
          linarith
      _ = 2 ^ t * ((N : ℝ) / 2 ^ t + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · intro hd
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b0 ∈ range (2 ^ t), ‖∑ b ∈ S.filter (fun b => b % 2 ^ t = b0), F b‖
        ≤ ∑ _b0 ∈ range (2 ^ t), (1 / (2 * dn θ)) := by
          refine sum_le_sum (fun b0 hb0 => ?_)
          obtain ⟨J, hJ, h1, h2⟩ := hfib b0 hb0
          exact h1.trans (geom_range_le θ hd J)
      _ = 2 ^ t * (1 / (2 * dn θ)) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **The type I estimate on a dyadic range of `a`** (proof of Proposition `pvcc-prop:hbot`,
Regime 1, type I, before the subcases): for `t ≥ 1`, `A ≥ 1`, `N_a ≤ X/a`, `Y = X/(A2^t) ≥ 1`,
and `(b', r')` with `(b', r') = 1`, `|ϑ2^t - b'/r'| ≤ 2/r'²`:
`Σ_{A<a≤2A} |Σ_{1≤b<N_a, b odd} H_bot(ab) e(ϑab)| ≤ 2^t · 2 · 50 (2AY/r' + (2A + r') log(r'+2))`
(each inner sum is `≤ 2^t · 2 min(Y, ‖ϑ'a‖^{-1})` by `typeI_inner`, then Lemma `pvcc-lem:weyl`,
`D8RowResidual6.weylLemma_full`, with `K = 2A`). -/
theorem typeI_dyadic {t A : ℕ} (ht : 1 ≤ t) (hA : 1 ≤ A) (n : ℕ) (X ϑ : ℝ) (Nf : ℕ → ℕ)
    (hNf : ∀ a ∈ Ioc A (2 * A), (Nf a : ℝ) ≤ X / a) (hY : 1 ≤ X / (A * 2 ^ t))
    (b : ℤ) (r : ℕ) (hr : 1 ≤ r) (hcop : b.natAbs.Coprime r)
    (hγ : |ϑ * 2 ^ t - (b : ℝ) / r| ≤ 2 / (r : ℝ) ^ 2) :
    ∑ a ∈ Ioc A (2 * A), ‖∑ c ∈ (Ico 1 (Nf a)).filter Odd,
        ((Hbot n t (a * c) : ℤ) : ℂ) * D8Interfaces.e (ϑ * (a * c : ℕ))‖ ≤
      2 ^ t * 2 * (50 * ((2 * A : ℕ) * (X / (A * 2 ^ t)) / r +
        ((2 * A : ℕ) + r) * Real.log (r + 2))) := by
  set Y := X / (A * 2 ^ t) with hYdef
  have hP : (0 : ℝ) < 2 ^ t := by positivity
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hX : 0 < X := by
    by_contra h; push Not at h
    have : X / (A * 2 ^ t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith
  have hper : ∀ a ∈ Ioc A (2 * A), ‖∑ c ∈ (Ico 1 (Nf a)).filter Odd,
      ((Hbot n t (a * c) : ℤ) : ℂ) * D8Interfaces.e (ϑ * (a * c : ℕ))‖ ≤
      2 ^ t * 2 * D8RowResidual6.fW (ϑ * 2 ^ t) Y a := by
    intro a ha
    have ha' := mem_Ioc.1 ha
    have har : (A : ℝ) < a := by exact_mod_cast ha'.1
    have hapos : (0 : ℝ) < a := by linarith
    obtain ⟨h1, h2⟩ := typeI_inner ht n a (Nf a) ϑ
    -- `N_a/2^t + 1 ≤ 2Y`
    have hN : (Nf a : ℝ) / 2 ^ t + 1 ≤ 2 * Y := by
      have e1 : (Nf a : ℝ) / 2 ^ t ≤ X / (a * 2 ^ t) := by
        rw [div_le_div_iff₀ hP (by positivity)]
        have := hNf a ha
        rw [le_div_iff₀ hapos] at this
        nlinarith
      have e2 : X / (a * 2 ^ t) ≤ Y := by
        rw [hYdef]; exact div_le_div_of_nonneg_left hX.le (by positivity)
          (mul_le_mul_of_nonneg_right har.le hP.le)
      linarith
    have hθ : ϑ * a * 2 ^ t = ϑ * 2 ^ t * a := by ring
    unfold D8RowResidual6.fW
    split_ifs with hd
    · calc _ ≤ 2 ^ t * ((Nf a : ℝ) / 2 ^ t + 1) := h1
        _ ≤ 2 ^ t * (2 * Y) := mul_le_mul_of_nonneg_left hN hP.le
        _ = 2 ^ t * 2 * Y := by ring
    · have hdpos : 0 < dn (ϑ * a * 2 ^ t) := by
        rw [hθ]; unfold dn; exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)
      rcases le_total Y (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹ with hm | hm
      · rw [min_eq_left hm]
        calc _ ≤ 2 ^ t * ((Nf a : ℝ) / 2 ^ t + 1) := h1
          _ ≤ 2 ^ t * (2 * Y) := mul_le_mul_of_nonneg_left hN hP.le
          _ = 2 ^ t * 2 * Y := by ring
      · rw [min_eq_right hm]
        have e : 2 ^ t * (1 / (2 * dn (ϑ * a * 2 ^ t))) =
            2 ^ t * (1 / 2 * (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹) := by
          rw [hθ]; unfold dn; field_simp
        refine (h2 hdpos).trans (e ▸ ?_)
        have : (0 : ℝ) ≤ (|ϑ * 2 ^ t * a - round (ϑ * 2 ^ t * a)|)⁻¹ :=
          inv_nonneg.2 (abs_nonneg _)
        nlinarith
  refine (sum_le_sum hper).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : Ioc A (2 * A) ⊆ Icc 1 (2 * A) := by
    intro a ha; rw [mem_Ioc] at ha; rw [mem_Icc]; omega
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
    D8RowResidual6.fW_nonneg (by linarith) k)).trans ?_
  exact D8RowResidual6.weylLemma_full (ϑ * 2 ^ t) b r (2 * A) Y hr hcop hγ (by omega) hY

end DigitSums.D8RowResidual7

#print axioms DigitSums.D8RowResidual7.geom_range_le
#print axioms DigitSums.D8RowResidual7.typeI_inner
#print axioms DigitSums.D8RowResidual7.typeI_dyadic
