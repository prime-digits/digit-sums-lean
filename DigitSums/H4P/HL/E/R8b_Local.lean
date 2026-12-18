import DigitSums.H4P.HL.E.R8b_Params

/-!
# Node R8 (Duet E, seat R8b): the structural part of `LocalFactors` (R8.5)

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4` l.325 (the local factors of the
Goldston–Yıldırım computation).

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

The earlier E seat's `GYLocal` (in `R8_Requested.lean`) has five fields. The first four are
proved here for the local densities `omegaSys` of every system, at every prime `p > w`:

* `nonneg`, `le_one`, `anti` (a larger set of forms has fewer common zeros);
* `single`: `ω_p({a}) = 1/p` for a prime `p > w`. Each form is `W(α + x + E(m)) + γ` with
  `W = ∏_{q ≤ w} q` a unit mod `p`, so for every `m` exactly one `x` is a zero.

The remaining field `exc` (an exceptional set of `∑ 1/p ≤ δ` outside which
`|ω_p(V) − p^{−|V|}| ≤ K/p²` for `|V| ≥ 2`) is isolated as `LocalFactorsExc`; `localFactors_of`
gives the earlier seat's `LocalFactors` from it. `LocalFactorsExc` is the genuine content of
R8.5 (Schwartz–Zippel on the differences `P_i − P_{i'}` and the shift `y`), and stays OPEN.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

section Local

variable {L m : ℕ} {w b r : ℕ} {y u : ℤ} {Ntz : ℕ} {P : Fin L → MvPolynomial (Fin m) ℤ}
  {jj : Fin L → ℕ} {c : Fin L → ℤ} {S : Finset (Fin L × Bool)}

theorem omegaSys_nonneg (p : ℕ) (V : Finset S) : 0 ≤ omegaSys w b r y u Ntz P jj c S p V := by
  unfold omegaSys
  split_ifs
  · exact le_rfl
  · positivity

theorem omegaSys_le_one (p : ℕ) (V : Finset S) : omegaSys w b r y u Ntz P jj c S p V ≤ 1 := by
  unfold omegaSys
  split_ifs with h
  · norm_num
  · haveI : NeZero p := ⟨h⟩
    have hp0 : (0 : ℝ) < (p : ℝ) ^ (m + 1) := by
      have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity
    rw [div_le_one hp0]
    refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_pi_const, ZMod.card, ← pow_succ']
    simp

theorem omegaSys_anti (p : ℕ) {V V' : Finset S} (hVV : V ⊆ V') :
    omegaSys w b r y u Ntz P jj c S p V' ≤ omegaSys w b r y u Ntz P jj c S p V := by
  unfold omegaSys
  split_ifs with h
  · exact le_rfl
  · haveI : NeZero p := ⟨h⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_cast
    apply card_le_card
    intro xm hxm
    simp only [mem_filter] at hxm ⊢
    exact ⟨hxm.1, fun a ha => hxm.2 a (hVV ha)⟩

/-- A prime `p > w` does not divide `W = ∏_{q ≤ w} q`. -/
theorem primorial_ne_zero_mod {p : ℕ} (hp : p.Prime) (hw : w < p) [NeZero p] :
    (((primorial w : ℕ) : ℤ) : ZMod p) ≠ 0 := by
  intro h0
  rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0
  unfold primorial at h0
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h0
  have hq' := mem_filter.mp hq
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq'.2).mp hpq
  have := mem_range.mp hq'.1
  omega

/-- **`GYLocal.single`**: `ω_p({a}) = 1/p` for a prime `p > w`. -/
theorem omegaSys_single {p : ℕ} (hp : p.Prime) (hw : w < p) (a : S) :
    omegaSys w b r y u Ntz P jj c S p {a} = 1 / p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set Wz : ZMod p := (((primorial w : ℕ) : ℤ) : ZMod p) with hWz
  have hW0 : Wz ≠ 0 := primorial_ne_zero_mod hp hw
  set α : ZMod p := ((u + (if a.1.2 then y else 0) - c a.1.1 * Ntz : ℤ) : ZMod p) with hα
  set γ : ZMod p := ((bJ b r (jj a.1.1) : ℤ) : ZMod p) with hγ
  set E : (Fin m → ZMod p) → ZMod p := fun v =>
    MvPolynomial.eval v (MvPolynomial.map (Int.castRingHom (ZMod p)) (P a.1.1)) with hE
  set root : (Fin m → ZMod p) → ZMod p := fun v => Wz⁻¹ * (-γ) - α - E v with hroot
  have hform : ∀ xm : ZMod p × (Fin m → ZMod p),
      formModP p w b r y u Ntz P jj c a.1 xm = Wz * (α + xm.1 + E xm.2) + γ := fun xm => rfl
  have hinv : Wz * Wz⁻¹ = 1 := mul_inv_cancel₀ hW0
  have key : ∀ (x : ZMod p) (v : Fin m → ZMod p),
      formModP p w b r y u Ntz P jj c a.1 (x, v) = 0 ↔ x = root v := by
    intro x v
    rw [hform]
    constructor
    · intro h
      apply mul_left_cancel₀ hW0
      simp only [hroot]
      linear_combination h + γ * hinv
    · intro hx
      rw [hx]
      simp only [hroot]
      linear_combination (-γ) * hinv
  have hcard : #(univ.image (fun v : Fin m → ZMod p => (root v, v))) = p ^ m := by
    rw [card_image_of_injective _ (fun v v' h => congrArg Prod.snd h), card_univ,
      Fintype.card_pi_const, ZMod.card]
  -- any set of pairs cut out by `x = root(v)` has `p^m` elements (stated for an arbitrary
  -- finset, so that it applies to `omegaSys`'s filter whatever its decidability instance)
  have hnum : ∀ s : Finset (ZMod p × (Fin m → ZMod p)),
      (∀ xm, xm ∈ s ↔ xm.1 = root xm.2) → #s = p ^ m := by
    intro s hs
    have hs' : s = univ.image (fun v => (root v, v)) := by
      ext ⟨x, v⟩
      rw [hs]
      simp only [mem_image, mem_univ, true_and, Prod.mk.injEq, exists_eq_right]
      exact eq_comm
    rw [hs', hcard]
  unfold omegaSys
  rw [dif_neg hp.ne_zero]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hnum _ (fun xm => ?_)]
  · push_cast
    rw [pow_succ]
    field_simp
  · rw [mem_filter]
    simp only [mem_univ, true_and, mem_singleton, forall_eq]
    exact key xm.1 xm.2

end Local

/-- **R8.5-exc (OPEN; the paper's own, l.325).** The genuine content of `LocalFactors`: for
`y ∉ E_w` an exceptional set of primes `> w` (those dividing `y`, a fixed non-zero coefficient of
some `P_i − P_{i'}`, …) with `∑ 1/p ≤ δ`, outside which every sub-system of `≥ 2` forms has
`|ω_p(V) − p^{−|V|}| ≤ K/p²`. -/
def LocalFactorsExc (d : ℕ) (η Lmax Cc κ : ℝ) (w : ℝ → ℕ) : Prop :=
  ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (P : Fin L → MvPolynomial (Fin m) ℤ),
      SysOK d Lmax Cc κ (w X) X H u Ntz jj t M I P →
      ∀ (S : Finset (Fin L × Bool)) (c : Fin L → ℤ),
        ∃ E : Finset ℕ, (∀ p ∈ E, p.Prime ∧ w X < p) ∧ ∑ p ∈ E, (1 : ℝ) / p ≤ δ ∧
          ∀ p : ℕ, p.Prime → w X < p → p ∉ E → ∀ V : Finset S, 2 ≤ V.card →
            |omegaSys (w X) b r y u Ntz P jj c S p V - (1 / (p : ℝ)) ^ V.card| ≤ K / (p : ℝ) ^ 2

/-- **`LocalFactors` from `LocalFactorsExc`** (the four structural fields are proved above).
CONDITIONAL on `LocalFactorsExc`; PROVED (compiled). -/
theorem localFactors_of {d : ℕ} {η Lmax Cc κ : ℝ} {w : ℝ → ℕ}
    (h : LocalFactorsExc d η Lmax Cc κ w) : LocalFactors d η Lmax Cc κ w := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun δ hδ => ?_⟩
  filter_upwards [hK δ hδ] with X hX
  intro H b r hv y hy u Ntz L m jj t M I P hsys S c
  exact
    { nonneg := fun p V => omegaSys_nonneg p V
      le_one := fun p V => omegaSys_le_one p V
      anti := fun p V V' hVV => omegaSys_anti p hVV
      single := fun p hp hw a => omegaSys_single hp hw a
      exc := hX H b r hv y hy u Ntz L m jj t M I P hsys S c }

end H4P.HL.E.R8b
