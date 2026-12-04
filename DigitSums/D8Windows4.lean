import Mathlib
import DigitSums.D8Windows3

/-!
# D8 Section 5, fourth part (work package D8-W4): Step 6 of Proposition W in the real variables

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex` (md5 9f926721…),
Section 5, proof of Proposition `prop:wg15-W`, Step 6: "For `r, s ≥ 1` …, on the tiling of
`[σ, σ+ρ)` the digits of `a` are `⌊ur/2^{μ_o}⌋`, an at most `2`-to-`1` function of `r`; the digits
of `c` are uniform and independent in `v₀` because `v₂(s) < ρ' ≤ σ - μ₁`; and `c₀ < 2^σ`.
Lemma `lem:wg15-W`, averaged as in Lemma `lem:wgAv`(b) …, gives
`E_r E_{v₀} |D| ≤ 4(1-2^{-24})^G`."

Here `a = u d r`, `c = q s v₀`, `c₀ = q s d r`, `d = 2^{σ-μ_o}`, `q = 2^{μ₁}`, `μ₁ = μ_o - 2ρ`,
`μ₂ = σ + 2ρ + 2`, `Q₀ = 2^{μ₂-μ₁}`, `v₀ ∈ [0, Q₀)`, `r ∈ [1, R)`, `R = 2^ρ`, `U < u ≤ 2U`,
`U = 2^{μ_o-1}`, `1 ≤ s < S = 2^{⌊ρ/2⌋}`, and `D(u, v₀) = E_Y G(Y+a+c+c₀) conj G(Y+a) conj G(Y+c) G(Y)`
with `G = G_{μ₂}` (this is `D8Windows3.DII α μ₂ n a c c₀`).

* `floor_mul_twoToOne`, `digits_a` (**the digits of `a`**): `a / 2^σ mod 2^ρ = ⌊ur/2^{μ_o}⌋`, and
  `r ↦ ⌊ur/2^{μ_o}⌋` is at most 2-to-1 on `[1, 2^ρ)`.
* `sum_digits_odd_mul`, `sum_digits_c` (**the digits of `c` are equidistributed in `v₀`**): for every
  `F`, `Σ_{v₀ < Q₀} F(c/2^σ mod 2^ρ) = 2^{μ₂-μ₁-ρ} Σ_{x<2^ρ} F(x)`.
* `c0_lt` (**`c₀ < 2^σ`**).
* `step6` (**Step 6 of Proposition W, Lean-checked**): `E_r E_{v₀} |D| ≤ 4 Π_i (1 - 2^{-16} δ_i)`, and
  `step6_G`: `≤ 4(1-2^{-24})^G` with `G = Gcount n σ ρ o` for the tiling of Lemma `lem:wg15-G`
  (`M = ⌊ρ/8⌋ - 1` windows).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Windows4

open Finset DigitSums.D8Interfaces DigitSums.D8Analytic DigitSums.D8Windows3 DigitSums.D8Windows2
  DigitSums.ClassicalIneq DigitSums.D8Exhaustive

/-! ## The digits of `a = u d r` -/

/-- `r ↦ ⌊ur/2^μ⌋` is at most `2`-to-`1` when `2^μ < 2u` (i.e. `u > 2^{μ-1}`). -/
theorem floor_mul_twoToOne {u μ ρ : ℕ} (hu : 2 ^ μ < 2 * u) (x : ℕ) :
    ((Ico 1 (2 ^ ρ)).filter (fun r => u * r / 2 ^ μ = x)).card ≤ 2 := by
  set T := (Ico 1 (2 ^ ρ)).filter (fun r => u * r / 2 ^ μ = x)
  have hgap : ∀ r ∈ T, ∀ r' ∈ T, r' ≤ r + 1 := by
    intro r hr r' hr'
    simp only [T, mem_filter] at hr hr'
    by_contra h
    push Not at h
    have h1 : u * r + 2 ^ μ ≤ u * r' := by
      have : u * (r + 2) ≤ u * r' := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have h2 : (u * r + 2 ^ μ) / 2 ^ μ ≤ u * r' / 2 ^ μ := Nat.div_le_div_right h1
    rw [Nat.add_div_right _ (by positivity)] at h2
    omega
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  · set m := T.min' hne
    have hsub : T ⊆ Icc m (m + 1) := by
      intro r hr
      simp only [mem_Icc]
      exact ⟨T.min'_le r hr, hgap m (T.min'_mem hne) r hr⟩
    calc T.card ≤ (Icc m (m + 1)).card := card_le_card hsub
      _ = 2 := by simp; omega

/-- The value `⌊ur/2^μ⌋` stays below `2^ρ` for `u ≤ 2^μ`, `r < 2^ρ`. -/
theorem floor_mul_lt {u μ ρ r : ℕ} (hu : u ≤ 2 ^ μ) (hr : r < 2 ^ ρ) : u * r / 2 ^ μ < 2 ^ ρ := by
  have : u * r / 2 ^ μ ≤ r := by
    apply Nat.div_le_of_le_mul
    calc u * r ≤ 2 ^ μ * r := Nat.mul_le_mul_right _ hu
      _ = _ := by ring
  omega

/-- **The digits of `a = u d r` on `[σ, σ+ρ)`** are `⌊ur/2^{μ_o}⌋` (`d = 2^{σ-μ_o}`, `μ_o ≤ σ`,
`u ≤ 2^{μ_o}`, `r < 2^ρ`). -/
theorem digits_a {u μo σ ρ r : ℕ} (hμ : μo ≤ σ) (hu : u ≤ 2 ^ μo) (hr : r < 2 ^ ρ) :
    u * 2 ^ (σ - μo) * r / 2 ^ σ % 2 ^ ρ = u * r / 2 ^ μo := by
  have e : u * 2 ^ (σ - μo) * r / 2 ^ σ = u * r / 2 ^ μo := by
    rw [show σ = μo + (σ - μo) by omega, pow_add, show μo + (σ - μo) - μo = σ - μo by omega,
      show u * 2 ^ (σ - μo) * r = u * r * 2 ^ (σ - μo) by ring]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  rw [e]
  exact Nat.mod_eq_of_lt (floor_mul_lt hu hr)

/-! ## The digits of `c = q s v₀` -/

/-- The odd-multiplier permutation of `ℤ/2^ρ` (as in `D10Core.odd_mul_perm`). -/
theorem odd_mul_perm {M : Type} [AddCommMonoid M] (F : ℕ → M) (ρ c : ℕ) (hc : c % 2 = 1) :
    ∑ r ∈ range (2 ^ ρ), F (r * c % 2 ^ ρ) = ∑ u ∈ range (2 ^ ρ), F u := by
  have hcop : Nat.Coprime c (2 ^ ρ) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_comm.1 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hc))))
  have hmaps : ∀ r ∈ range (2 ^ ρ), r * c % 2 ^ ρ ∈ range (2 ^ ρ) :=
    fun r _ => Finset.mem_range.2 (Nat.mod_lt _ (by positivity))
  have hinj : Set.InjOn (fun r => r * c % 2 ^ ρ) (range (2 ^ ρ) : Set ℕ) := by
    intro a ha b hb hab
    simp only [coe_range, Set.mem_Iio] at ha hb
    have h : a * c ≡ b * c [MOD 2 ^ ρ] := hab
    have := Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hcop) h
    exact Nat.ModEq.eq_of_lt_of_lt this ha hb
  apply Finset.sum_nbij (fun r => r * c % 2 ^ ρ) hmaps hinj
  · intro u hu
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := range (2 ^ ρ)) (t := range (2 ^ ρ))
      (fun r _ => r * c % 2 ^ ρ) hmaps (fun a b ha hb h => hinj ha hb h) le_rfl u hu
    obtain ⟨a, ha, h⟩ := hsurj
    exact ⟨a, ha, h.symm⟩
  · intro r _; rfl

/-- **Equidistribution of the digits of an odd multiple.** For odd `b` and `t + ρ ≤ K`:
`Σ_{v < 2^K} F(⌊bv/2^t⌋ mod 2^ρ) = 2^{K-ρ} Σ_{x < 2^ρ} F(x)`. -/
theorem sum_digits_odd_mul {M : Type} [AddCommMonoid M] (F : ℕ → M) (t ρ K b : ℕ)
    (hb : b % 2 = 1) (hK : t + ρ ≤ K) :
    ∑ v ∈ range (2 ^ K), F (b * v / 2 ^ t % 2 ^ ρ) = 2 ^ (K - ρ) • ∑ x ∈ range (2 ^ ρ), F x := by
  set m := t + ρ
  have hdig : ∀ v, b * v / 2 ^ t % 2 ^ ρ = (v * b % 2 ^ m) / 2 ^ t := by
    intro v
    rw [show m = t + ρ from rfl, pow_add, Nat.mod_mul_right_div_self, mul_comm v b]
  simp_rw [hdig]
  -- periodicity in `v` modulo `2^m`
  have hsplit : ∑ v ∈ range (2 ^ K), F ((v * b % 2 ^ m) / 2 ^ t) =
      ∑ y ∈ range (2 ^ m), ∑ _w ∈ range (2 ^ (K - m)), F ((y * b % 2 ^ m) / 2 ^ t) := by
    rw [show 2 ^ K = 2 ^ m * 2 ^ (K - m) by rw [← pow_add]; congr 1; omega,
      D8Windows3.sum_range_mul_split]
    refine sum_congr rfl (fun y _ => sum_congr rfl (fun w _ => ?_))
    congr 2
    rw [add_mul, mul_assoc, Nat.add_mul_mod_self_left]
  rw [hsplit]
  simp only [sum_const, card_range]
  rw [← sum_nsmul, odd_mul_perm (fun y => 2 ^ (K - m) • F (y / 2 ^ t)) m b hb]
  -- `y = z + 2^t x`
  rw [show 2 ^ m = 2 ^ t * 2 ^ ρ by rw [← pow_add], D8Windows3.sum_range_mul_split]
  have hz : ∀ z ∈ range (2 ^ t), ∀ x ∈ range (2 ^ ρ), (z + 2 ^ t * x) / 2 ^ t = x := by
    intro z hz x _
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (mem_range.1 hz), zero_add]
  rw [sum_congr rfl (fun z hzm => sum_congr rfl (fun x hx => by rw [hz z hzm x hx]))]
  simp only [sum_const, card_range, ← smul_sum, smul_smul]
  congr 1
  rw [← pow_add]; congr 1; omega

/-- **The digits of `c = q s v₀` are equidistributed in `v₀`** (`q = 2^{μ₁}`, `1 ≤ s`,
`v₂(s) + μ₁ ≤ σ`, `v₂(s) = s.factorization 2`, `σ - μ₁ + ρ ≤ K`): `Σ_{v₀ < 2^K} F(c/2^σ mod 2^ρ) = 2^{K-ρ} Σ_{x<2^ρ} F(x)`. -/
theorem sum_digits_c {M : Type} [AddCommMonoid M] (F : ℕ → M) (μ₁ σ ρ K s : ℕ) (hs : s ≠ 0)
    (hv : s.factorization 2 + μ₁ ≤ σ) (hK : σ - μ₁ + ρ ≤ K) :
    ∑ v ∈ range (2 ^ K), F (2 ^ μ₁ * s * v / 2 ^ σ % 2 ^ ρ) =
      2 ^ (K - ρ) • ∑ x ∈ range (2 ^ ρ), F x := by
  set k := s.factorization 2
  set b := s / 2 ^ k
  have hbs : s = 2 ^ k * b := (Nat.ordProj_mul_ordCompl_eq_self s 2).symm
  have hb : b % 2 = 1 := by
    have hcop := Nat.coprime_ordCompl Nat.prime_two hs
    have : ¬ 2 ∣ b := fun h => by
      have := Nat.Coprime.eq_one_of_dvd hcop h; omega
    omega
  have e : ∀ v, 2 ^ μ₁ * s * v / 2 ^ σ % 2 ^ ρ = b * v / 2 ^ (σ - μ₁ - k) % 2 ^ ρ := by
    intro v
    congr 1
    rw [hbs, show σ = (σ - μ₁ - k) + (μ₁ + k) by omega, pow_add,
      show 2 ^ μ₁ * (2 ^ k * b) * v = b * v * 2 ^ (μ₁ + k) by rw [pow_add]; ring,
      show σ - μ₁ - k + (μ₁ + k) - μ₁ - k = σ - μ₁ - k by omega]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  simp_rw [e]
  exact sum_digits_odd_mul F (σ - μ₁ - k) ρ K b hb (by omega)

/-! ## `c₀ < 2^σ` -/

/-- **`c₀ = q s d r < 2^σ`** for `s < 2^{⌊ρ/2⌋}`, `r < 2^ρ`, `μ₁ = μ_o - 2ρ`, `2ρ ≤ μ_o ≤ σ`. -/
theorem c0_lt {μo σ ρ s r : ℕ} (h2ρ : 2 * ρ ≤ μo) (hμ : μo ≤ σ) (hs : s < 2 ^ (ρ / 2))
    (hr : r < 2 ^ ρ) : 2 ^ (μo - 2 * ρ) * s * 2 ^ (σ - μo) * r < 2 ^ σ := by
  have e : 2 ^ (μo - 2 * ρ) * s * 2 ^ (σ - μo) * r = 2 ^ (σ - 2 * ρ) * (s * r) := by
    rw [show σ - 2 * ρ = (μo - 2 * ρ) + (σ - μo) by omega, pow_add]; ring
  rw [e, show σ = (σ - 2 * ρ) + 2 * ρ by omega, pow_add, show σ - 2 * ρ + 2 * ρ - 2 * ρ = σ - 2 * ρ by omega]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  calc s * r < 2 ^ (ρ / 2) * 2 ^ ρ := Nat.mul_lt_mul'' hs hr
    _ ≤ 2 ^ ρ * 2 ^ ρ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 2 ^ (2 * ρ) := by rw [← pow_add]; ring_nf

/-! ## Step 6 -/

/-- The product bound of Lemma `lem:wg15-W` as a function of the window digits `x₁, x₂` of the two
shifts. -/
noncomputable def Pbd (n σ o M x1 x2 : ℕ) : ℝ :=
  ∏ i : Fin M, (1 - dgood n σ o i * if D8Analytic4.blk o x1 i = 8 ∧ D8Analytic4.blk o x2 i = 8 then 1 else 0)

theorem Pbd_nonneg (n σ o M x1 x2 : ℕ) : 0 ≤ Pbd n σ o M x1 x2 := by
  unfold Pbd
  apply prod_nonneg; intro i _
  have : dgood n σ o i ≤ 1 := by unfold dgood; split_ifs <;> norm_num [zpow_neg]
  split_ifs <;> linarith

/-- The pointwise bound `|D| ≤ Pbd(digits of h₁, digits of h₂)` (from `DII_le_prod`). -/
theorem DII_le_Pbd (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n h1 h2 e σ o M ρ : ℕ)
    (hM : o + 8 * M ≤ ρ) (hlam : σ + ρ ≤ lam) (he : e < 2 ^ σ) :
    ‖DII α lam n h1 h2 e‖ ≤ Pbd n σ o M (h1 / 2 ^ σ % 2 ^ ρ) (h2 / 2 ^ σ % 2 ^ ρ) := by
  classical
  refine le_trans (DII_le_prod α hα lam n h1 h2 e σ o M (by omega) he) (le_of_eq ?_)
  unfold Pbd
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - dgood n σ o i *
    if D8Analytic4.blk o (h1 / 2 ^ σ % 2 ^ ρ) i = 8 ∧ D8Analytic4.blk o (h2 / 2 ^ σ % 2 ^ ρ) i = 8
    then 1 else 0)]
  refine prod_congr rfl (fun i hi => ?_)
  have hi' : o + 8 * i + 8 ≤ ρ := by have := mem_range.1 hi; omega
  have e1 : winDig (σ + o + 8 * i) h1 = D8Analytic4.blk o (h1 / 2 ^ σ % 2 ^ ρ) i := by
    unfold winDig; rw [D8TheoremNII.blk_window h1 σ ρ o i hi']
  have e2 : winDig (σ + o + 8 * i) h2 = D8Analytic4.blk o (h2 / 2 ^ σ % 2 ^ ρ) i := by
    unfold winDig; rw [D8TheoremNII.blk_window h2 σ ρ o i hi']
  rw [e1, e2]

/-- **Step 6 of the proof of Proposition `prop:wg15-W`** (Lean-checked). With `a = u d r`,
`c = q s v₀`, `c₀ = q s d r` (`d = 2^{σ-μ_o}`, `q = 2^{μ_o-2ρ}`), `λ = μ₂ = σ+2ρ+2`, `Q₀ = 2^{μ₂-μ₁}`,
`2^{μ_o-1} < u ≤ 2^{μ_o}`, `1 ≤ s < 2^{⌊ρ/2⌋}`, `2ρ ≤ μ_o ≤ σ`, and the tiling
`[σ+o+8i, σ+o+8i+8)`, `i < M`, `o + 8M ≤ ρ`:
`E_{r ∈ [1,2^ρ)} E_{v₀ < Q₀} |D(u, v₀)| ≤ 4 Π_{i<M} (1 - 2^{-16} δ_i)`, `δ_i = 2^{-8}` on `n`-good
windows. -/
theorem step6 (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (n σ ρ μo o M u s : ℕ) (hρ : 1 ≤ ρ)
    (hM : o + 8 * M ≤ ρ) (hμσ : μo ≤ σ) (h2ρ : 2 * ρ ≤ μo) (hu1 : 2 ^ μo < 2 * u)
    (hu2 : u ≤ 2 ^ μo) (hs1 : 1 ≤ s) (hs2 : s < 2 ^ (ρ / 2)) :
    (∑ r ∈ Ico 1 (2 ^ ρ), ∑ v₀ ∈ range (2 ^ (σ + 2 * ρ + 2 - (μo - 2 * ρ))),
        ‖DII α (σ + 2 * ρ + 2) n (u * 2 ^ (σ - μo) * r) (2 ^ (μo - 2 * ρ) * s * v₀)
          (2 ^ (μo - 2 * ρ) * s * 2 ^ (σ - μo) * r)‖) /
      (((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ (σ + 2 * ρ + 2 - (μo - 2 * ρ))) ≤
    4 * ∏ i : Fin M, (1 - 2 ^ (-16 : ℤ) * dgood n σ o i) := by
  set K := σ + 2 * ρ + 2 - (μo - 2 * ρ)
  set τ : ℕ → ℕ := fun r => u * r / 2 ^ μo
  have hτ : ∀ r ∈ Ico 1 (2 ^ ρ), τ r < 2 ^ ρ := fun r hr => floor_mul_lt hu2 (mem_Ico.1 hr).2
  have h2 : ∀ x ∈ range (2 ^ ρ), ((Ico 1 (2 ^ ρ)).filter (fun r => τ r = x)).card ≤ 2 :=
    fun x _ => floor_mul_twoToOne hu1 x
  have hmain := D8TheoremNII.avg_blocks_bound_II_twoToOne ρ o M hρ hM (fun i => dgood n σ o i)
    (Pbd n σ o M) τ hτ h2 (Pbd_nonneg n σ o M) (fun _ _ _ _ => le_rfl)
  refine le_trans ?_ hmain
  have hpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ ρ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ
    have : 1 ≤ 2 ^ ρ - 1 := by omega
    exact_mod_cast this
  have hs0 : s ≠ 0 := by omega
  have hk : s.factorization 2 < ρ / 2 + 1 := by
    have h1 : 2 ^ s.factorization 2 ≤ s := Nat.ordProj_le 2 hs0
    have h3 : 2 ^ s.factorization 2 < 2 ^ (ρ / 2) := lt_of_le_of_lt h1 hs2
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3
    omega
  -- the inner sums
  have hinner : ∀ r ∈ Ico 1 (2 ^ ρ),
      ∑ v₀ ∈ range (2 ^ K), ‖DII α (σ + 2 * ρ + 2) n (u * 2 ^ (σ - μo) * r)
        (2 ^ (μo - 2 * ρ) * s * v₀) (2 ^ (μo - 2 * ρ) * s * 2 ^ (σ - μo) * r)‖ ≤
      (2 : ℝ) ^ (K - ρ) * ∑ x ∈ range (2 ^ ρ), Pbd n σ o M (τ r) x := by
    intro r hr
    have hr' := (mem_Ico.1 hr).2
    calc _ ≤ ∑ v₀ ∈ range (2 ^ K), Pbd n σ o M (τ r) (2 ^ (μo - 2 * ρ) * s * v₀ / 2 ^ σ % 2 ^ ρ) := by
          apply sum_le_sum; intro v₀ _
          have hb := DII_le_Pbd α hα (σ + 2 * ρ + 2) n (u * 2 ^ (σ - μo) * r)
            (2 ^ (μo - 2 * ρ) * s * v₀) (2 ^ (μo - 2 * ρ) * s * 2 ^ (σ - μo) * r) σ o M ρ hM
            (by omega) (c0_lt h2ρ hμσ hs2 hr')
          rwa [digits_a hμσ hu2 hr'] at hb
      _ = _ := by
          rw [sum_digits_c (Pbd n σ o M (τ r)) (μo - 2 * ρ) σ ρ K s hs0 (by omega) (by omega),
            nsmul_eq_mul]
          push_cast; ring
  have hK : (2 : ℝ) ^ K = 2 ^ (K - ρ) * 2 ^ ρ := by rw [← pow_add]; congr 1; omega
  rw [hK, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ r ∈ Ico 1 (2 ^ ρ), ∑ v₀ ∈ range (2 ^ K), _) * (((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ ρ)
      ≤ (∑ r ∈ Ico 1 (2 ^ ρ), (2 : ℝ) ^ (K - ρ) * ∑ x ∈ range (2 ^ ρ), Pbd n σ o M (τ r) x) *
          (((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ ρ) :=
        mul_le_mul_of_nonneg_right (sum_le_sum hinner) (by positivity)
    _ = _ := by rw [← mul_sum]; ring

/-! ## From the product to `(1 - 2^{-24})^G` -/

/-- An `n`-good window (`NGood`) has `δ_i = 2^{-8}`: its lowest six digits are not all equal. -/
theorem ngood_not_lowSixConst (n j : ℕ) (h : NGood n j) : ¬ LowSixConst (winDig j n) := by
  obtain ⟨i, hi, hne⟩ := h
  unfold LowSixConst winDig
  have hm : n / 2 ^ j % 256 % 64 = n / 2 ^ j % 64 := by
    rw [show (256 : ℕ) = 64 * 4 by norm_num, Nat.mod_mul_right_mod]
  rw [hm]
  have hb : ∀ t < 6, DigitSums.bit n (j + t) = n / 2 ^ j % 64 / 2 ^ t % 2 := by
    intro t ht
    unfold DigitSums.bit
    rw [pow_add, ← Nat.div_div_eq_div_mul,
      show (64 : ℕ) = 2 ^ t * 2 ^ (6 - t) by rw [← pow_add, Nat.add_sub_of_le (by omega)]; norm_num,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
    exact dvd_pow_self 2 (by omega)
  rw [show j + i + 1 = j + (i + 1) by ring, hb i (by omega), hb (i + 1) (by omega)] at hne
  intro hc
  rcases hc with hc | hc <;> rw [hc] at hne <;> interval_cases i <;> norm_num at hne

/-- `Π_{i<M} (1 - 2^{-16} δ_i) ≤ (1 - 2^{-24})^G`, `G = Gcount n σ ρ o` the number of `n`-good
windows of the tiling of Lemma `lem:wg15-G` (`M = ⌊ρ/8⌋ - 1`). -/
theorem prod_le_G (n σ ρ o : ℕ) :
    ∏ i : Fin (ρ / 8 - 1), (1 - 2 ^ (-16 : ℤ) * dgood n σ o i) ≤
      (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o := by
  classical
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - 2 ^ (-16 : ℤ) * dgood n σ o i)]
  have hg : (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o =
      ∏ i ∈ range (ρ / 8 - 1), (if NGood n (σ + o + 8 * i) then 1 - (2 : ℝ)⁻¹ ^ 24 else 1) := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    unfold Gcount; congr 1
  rw [hg]
  apply Finset.prod_le_prod₀
  · intro i _
    have : dgood n σ o i ≤ 1 := by unfold dgood; split_ifs <;> norm_num [zpow_neg]
    have : (2 : ℝ) ^ (-16 : ℤ) ≤ 1 := by norm_num [zpow_neg]
    have : 0 ≤ dgood n σ o i := by unfold dgood; split_ifs <;> norm_num [zpow_neg]
    nlinarith
  · intro i _
    split_ifs with hN
    · have := ngood_not_lowSixConst n _ hN
      unfold dgood; rw [if_pos this]; norm_num [zpow_neg]
    · have : 0 ≤ dgood n σ o i := by unfold dgood; split_ifs <;> norm_num [zpow_neg]
      have : (0 : ℝ) ≤ 2 ^ (-16 : ℤ) := by positivity
      nlinarith

/-- **Step 6 of Proposition `prop:wg15-W`, in the paper's form** (Lean-checked):
`E_{r ∈ [1,R)} E_{v₀ < Q₀} |D(u, v₀)| ≤ 4(1 - 2^{-24})^G`, `G` the number of `n`-good windows of
the tiling of `[σ, σ+ρ)` with offset `o < 8` (`Gcount n σ ρ o`, Lemma `lem:wg15-G`). Hypotheses:
`‖α - ½‖ ≤ 0.04`, `ρ ≥ 8` (the paper has `ρ ≥ 24`), `2ρ ≤ μ_o ≤ σ` (from (P1), (P4)), `2^{μ_o-1} < u ≤ 2^{μ_o}`,
`1 ≤ s < 2^{⌊ρ/2⌋}`. -/
theorem step6_G (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (n σ ρ μo o u s : ℕ) (hρ : 8 ≤ ρ) (ho : o < 8)
    (hμσ : μo ≤ σ) (h2ρ : 2 * ρ ≤ μo) (hu1 : 2 ^ μo < 2 * u)
    (hu2 : u ≤ 2 ^ μo) (hs1 : 1 ≤ s) (hs2 : s < 2 ^ (ρ / 2)) :
    (∑ r ∈ Ico 1 (2 ^ ρ), ∑ v₀ ∈ range (2 ^ (σ + 2 * ρ + 2 - (μo - 2 * ρ))),
        ‖DII α (σ + 2 * ρ + 2) n (u * 2 ^ (σ - μo) * r) (2 ^ (μo - 2 * ρ) * s * v₀)
          (2 ^ (μo - 2 * ρ) * s * 2 ^ (σ - μo) * r)‖) /
      (((2 ^ ρ - 1 : ℕ) : ℝ) * 2 ^ (σ + 2 * ρ + 2 - (μo - 2 * ρ))) ≤
    4 * (1 - (2 : ℝ)⁻¹ ^ 24) ^ Gcount n σ ρ o := by
  have hM : o + 8 * (ρ / 8 - 1) ≤ ρ := by omega
  refine le_trans (step6 α hα n σ ρ μo o (ρ / 8 - 1) u s (by omega) hM hμσ h2ρ hu1 hu2 hs1 hs2) ?_
  have := prod_le_G n σ ρ o
  linarith

/-! ## Part B: the type I transfer bound (for Lemma `lem:wg15-I`) -/

/-- Signs of type I: `C_λ(h) = E_Y G(Y+h) conj G(Y)` (point `Y` with `-1`, point `Y+h` with `+1`). -/
def sgI : Fin 2 → ℤ := ![-1, 1]
/-- Carry caps of type I: the point `Y` itself never carries. -/
def capI : Fin 2 → ℕ := ![0, 1]

/-- An `n`-good 8-bit type I window block (shift digits `00001000`) is an `IsWindow` block, via
the exhaustive Lemma P model `D8Analytic.isWindow_typeI`. -/
theorem window_isWindow_I (α : ℝ) (nI : ℕ) (hn : nI < 256) (hgood : ¬ LowSixConst nI) :
    IsWindow α True (mkBlk α sgI capI 8 nI ![0, 8]) := by
  have h := isWindow_typeI α nI hn (mkBlk α sgI capI 8 nI ![0, 8])
    (by simp [mkBlk])
    (fun s => min (s 1).1 1) (fun s => min (s 0).2 1) (fun s => min (s 1).2 1)
    (fun s => ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _⟩)
    (fun s x1 x2 hx => by
      simp only [stI, st, List.cons.injEq, Prod.mk.injEq, and_true] at hx
      obtain ⟨⟨h01, h02⟩, ⟨h11, h12⟩⟩ := hx
      funext ω
      fin_cases ω
      · simp only [mkBlk, capI, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [bK_eq (A := 0) (c := 0) (by simp), bK_eq (A := 0) (c := 0) (by simp),
          bB_eq (A := 0) (c := 0) (by simp), bB_eq (A := 0) (c := 0) (by simp), h01, h02]
      · simp only [mkBlk, capI, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [bK_eq (A := 8) (c := min (s 1).1 1) (by ring), bK_eq (A := 8) (c := min (s 1).1 1) (by ring),
          bB_eq (A := 8) (c := min (s 1).1 1) (by ring), bB_eq (A := 8) (c := min (s 1).1 1) (by ring),
          h11, h12])
    (fun _ => 0)
    (fun s x => by
      simp only [mkBlk, Fin.sum_univ_two, sgI, capI, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, phI, add_zero]
      rw [bPh_eq (A := 0) (c := 0) hn (min_le_right _ _) (by simp),
        bPh_eq (A := 8) (c := min (s 1).1 1) hn (min_le_right _ _) (by ring)]
      push_cast; ring)
  rwa [eq_true hgood] at h

/-- The type I average `C_λ(h) = E_Y G_λ(Y+h) conj G_λ(Y)`. -/
noncomputable def DI (α : ℝ) (lam n h : ℕ) : ℂ :=
  ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ lam),
    eC (α * ∑ ω, (sgI ω : ℝ) * (pv lam n (![0, h] ω) 0 0 Y : ℝ))

open Classical in
/-- **Lemma `lem:wg15-W` (transfer bound), type I, one configuration** (Lean-checked):
`|C_λ(h)| ≤ (1-2^{-8})^{#windows of the tiling [a+o+8i, a+o+8i+8), i < M, where h has the digits
00001000 and n is good}`, for `‖α - ½‖ ≤ 0.04`, `a + o + 8M ≤ λ`. -/
theorem lemma_wg15_W_I (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n h a o M : ℕ)
    (hM : a + o + 8 * M ≤ lam) :
    ‖DI α lam n h‖ ≤
      (1 - 2 ^ (-8 : ℤ)) ^ ((range M).filter (fun i => winDig (a + o + 8 * i) h = 8 ∧
        ¬ LowSixConst (winDig (a + o + 8 * i) n))).card := by
  unfold DI
  set c : Fin 2 → ℕ := ![0, h]
  set ws : List ℕ := (a + o) :: (List.replicate M 8 ++ [lam - (a + o) - 8 * M])
  have hsum : ws.sum = lam := by
    simp only [ws, List.sum_cons, List.sum_append, List.sum_replicate,
      List.sum_nil, smul_eq_mul]
    omega
  have hcap : ∀ ω, capI ω ≤ 1 := by intro ω; fin_cases ω <;> simp [capI]
  have hc : ∀ ω, capI ω = 0 → c ω = 0 := by
    intro ω hω; fin_cases ω <;> simp_all [capI, c]
  have hchain := avg_eq_chain α sgI capI hcap ws n c (fun _ => (0, 0)) hc
    (fun ω => ⟨Nat.zero_le _, Nat.zero_le _⟩)
  simp only at hchain
  rw [← hsum, hchain]
  set bs := blocks α sgI capI ws n c
  have hW := (lem_wgW α bs (fun _ => 1) (fun _ => by simp) (fun b => IsWindow α True b)
    (fun _ => True) (fun b _ h => h) (fun _ => (0, 0))).2.2 hα
  refine le_trans hW ?_
  apply pow_le_pow_of_le_one (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num)
  have hbs : bs = mkBlk α sgI capI (a + o) (n % 2 ^ (a + o)) (fun ω => c ω % 2 ^ (a + o)) ::
      ((List.range M).map (fun i => mkBlk α sgI capI 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)) ++
       blocks α sgI capI [lam - (a + o) - 8 * M] (n / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (List.replicate M 8).sum)) := by
    simp only [bs, ws]
    rw [blocks, blocks_append, blocks_replicate]
  rw [hbs, List.filter_cons, List.filter_append]
  have hmid : ((range M).filter (fun i => winDig (a + o + 8 * i) h = 8 ∧
        ¬ LowSixConst (winDig (a + o + 8 * i) n))).card ≤
      (((List.range M).map (fun i => mkBlk α sgI capI 8 (n / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8)
        (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8))).filter
        (fun b => decide (IsWindow α True b ∧ True))).length := by
    rw [← List.countP_eq_length_filter, List.countP_map]
    have hcard : ((range M).filter (fun i => winDig (a + o + 8 * i) h = 8 ∧
        ¬ LowSixConst (winDig (a + o + 8 * i) n))).card =
        (List.range M).countP (fun i => decide (winDig (a + o + 8 * i) h = 8 ∧
          ¬ LowSixConst (winDig (a + o + 8 * i) n))) := by
      rw [List.countP_eq_length_filter, Finset.card_def, Finset.filter_val, Finset.range_val,
        Multiset.range, Multiset.filter_coe, Multiset.coe_card]
    rw [hcard]
    apply List.countP_mono_left
    intro i _ hi
    simp only [decide_eq_true_eq] at hi
    obtain ⟨hd1, hg⟩ := hi
    simp only [Function.comp, decide_eq_true_eq, and_true]
    set j := a + o + 8 * i
    have hdiv : ∀ z, z / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8 = winDig j z := by
      intro z; unfold winDig
      rw [Nat.div_div_eq_div_mul, ← pow_add]; norm_num; rfl
    have hvec : (fun ω => c ω / 2 ^ (a + o) / 2 ^ (8 * i) % 2 ^ 8) = ![0, 8] := by
      funext ω
      rw [hdiv]
      fin_cases ω
      · simp [c, winDig]
      · simp [c, hd1]
    rw [hvec, hdiv]
    exact window_isWindow_I α _ (Nat.mod_lt _ (by norm_num)) hg
  split_ifs
  · simp only [List.length_cons, List.length_append]; omega
  · simp only [List.length_append]; omega

/-- **Lemma `lem:wg15-W`, type I, averaged as in Lemma `lem:wgAv`(b)** (Lean-checked): if the
digits of `h` on `[a, a+ρ)` are `τ(v)` for `v ∈ [1, 2^ρ)`, `τ` at most 2-to-1 into `[0, 2^ρ)`,
then `E_v |C_λ(h(v))| ≤ 4 Π_{i<M} (1 - 2^{-8} δ_i)`. -/
theorem lemma_wg15_W_I_avg (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n a o M ρ : ℕ) (hρ : 1 ≤ ρ)
    (hM : o + 8 * M ≤ ρ) (hlam : a + ρ ≤ lam) (τ : ℕ → ℕ)
    (hτ : ∀ v ∈ Ico 1 (2 ^ ρ), τ v < 2 ^ ρ)
    (h2 : ∀ x ∈ range (2 ^ ρ), ((Ico 1 (2 ^ ρ)).filter (fun v => τ v = x)).card ≤ 2)
    (H : ℕ → ℕ) (hH : ∀ v ∈ Ico 1 (2 ^ ρ), H v / 2 ^ a % 2 ^ ρ = τ v) :
    (∑ v ∈ Ico 1 (2 ^ ρ), ‖DI α lam n (H v)‖) / ((2 ^ ρ - 1 : ℕ) : ℝ) ≤
      4 * ∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * dgood n a o i) := by
  classical
  set f : ℕ → ℝ := fun x => ∏ i : Fin M, (1 - dgood n a o i *
    if D8Analytic4.blk o x i = 8 then 1 else 0)
  have hd : ∀ i, 0 ≤ dgood n a o i ∧ dgood n a o i ≤ 1 := by
    intro i; unfold dgood; split_ifs <;> constructor <;> norm_num [zpow_neg]
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x; apply prod_nonneg; intro i _
    have := hd i
    split_ifs <;> nlinarith
  have hR2 : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) hρ
  have hV : (Ico 1 (2 ^ ρ)).Nonempty := ⟨1, by simp; omega⟩
  have hcardV : ((Ico 1 (2 ^ ρ)).card : ℝ) = ((2 ^ ρ - 1 : ℕ) : ℝ) := by rw [Nat.card_Ico]
  have hVpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ ρ - 1 := by omega
    exact_mod_cast this
  have h1 := D8Analytic.avg_two_to_one (Ico 1 (2 ^ ρ)) (range (2 ^ ρ)) τ
    (fun v hv => mem_range.2 (hτ v hv)) h2 hV f (fun x _ => hf0 x)
  have hI := D8Analytic4.avg_blocks_bound ρ o M hM (fun i => dgood n a o i) f
    (fun r _ => le_rfl)
  rw [card_range, hcardV] at h1
  -- pointwise
  have hpt : ∀ v ∈ Ico 1 (2 ^ ρ), ‖DI α lam n (H v)‖ ≤ f (τ v) := by
    intro v hv
    refine le_trans (lemma_wg15_W_I α hα lam n (H v) a o M (by omega)) (le_of_eq ?_)
    simp only [f]
    rw [← prod_const, prod_filter, Fin.prod_univ_eq_prod_range (fun i => 1 - dgood n a o i *
      if D8Analytic4.blk o (τ v) i = 8 then 1 else 0)]
    refine prod_congr rfl (fun i hi => ?_)
    have hi' : o + 8 * i + 8 ≤ ρ := by have := mem_range.1 hi; omega
    have e1 : winDig (a + o + 8 * i) (H v) = D8Analytic4.blk o (τ v) i := by
      unfold winDig; rw [D8TheoremNII.blk_window (H v) a ρ o i hi', hH v hv]
    rw [e1]
    unfold dgood
    by_cases hb : D8Analytic4.blk o (τ v) i = 8 <;>
      by_cases hg : LowSixConst (winDig (a + o + 8 * i) n) <;> simp [hb, hg]
  have hfac : 2 * ((2 ^ ρ : ℕ) : ℝ) / ((2 ^ ρ - 1 : ℕ) : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hVpos]
    have : ((2 ^ ρ - 1 : ℕ) : ℝ) = ((2 ^ ρ : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    have : (2 : ℝ) ≤ ((2 ^ ρ : ℕ) : ℝ) := by exact_mod_cast hR2
    linarith
  have hP0 : 0 ≤ (∑ x ∈ range (2 ^ ρ), f x) / ((2 ^ ρ : ℕ) : ℝ) :=
    div_nonneg (sum_nonneg fun _ _ => hf0 _) (by positivity)
  calc (∑ v ∈ Ico 1 (2 ^ ρ), ‖DI α lam n (H v)‖) / ((2 ^ ρ - 1 : ℕ) : ℝ)
      ≤ (∑ v ∈ Ico 1 (2 ^ ρ), f (τ v)) / ((2 ^ ρ - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum hpt) hVpos.le
    _ ≤ _ := h1
    _ ≤ 4 * ((∑ x ∈ range (2 ^ ρ), f x) / ((2 ^ ρ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hfac hP0
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        push_cast; exact hI

/-- `Π_{i<⌊ρ/8⌋-1} (1 - 2^{-8} δ_i) ≤ (1 - 2^{-16})^{G'}`. -/
theorem prod_le_G_I (n σ ρ o : ℕ) :
    ∏ i : Fin (ρ / 8 - 1), (1 - 2 ^ (-8 : ℤ) * dgood n σ o i) ≤
      (1 - (2 : ℝ)⁻¹ ^ 16) ^ Gcount n σ ρ o := by
  classical
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 - 2 ^ (-8 : ℤ) * dgood n σ o i)]
  have hg : (1 - (2 : ℝ)⁻¹ ^ 16) ^ Gcount n σ ρ o =
      ∏ i ∈ range (ρ / 8 - 1), (if NGood n (σ + o + 8 * i) then 1 - (2 : ℝ)⁻¹ ^ 16 else 1) := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    unfold Gcount; congr 1
  rw [hg]
  apply Finset.prod_le_prod₀
  · intro i _
    have : dgood n σ o i ≤ 1 := by unfold dgood; split_ifs <;> norm_num [zpow_neg]
    have : (2 : ℝ) ^ (-8 : ℤ) ≤ 1 := by norm_num [zpow_neg]
    have : 0 ≤ dgood n σ o i := by unfold dgood; split_ifs <;> norm_num [zpow_neg]
    nlinarith
  · intro i _
    split_ifs with hN
    · have := ngood_not_lowSixConst n _ hN
      unfold dgood; rw [if_pos this]; norm_num [zpow_neg]
    · have : 0 ≤ dgood n σ o i := by unfold dgood; split_ifs <;> norm_num [zpow_neg]
      have : (0 : ℝ) ≤ 2 ^ (-8 : ℤ) := by positivity
      nlinarith

/-- **The transfer step of Lemma `lem:wg15-I`** (Lean-checked): for `2^{μ'-1} < m ≤ 2^{μ'}`,
`μ' ≤ σ'`, `ρ ≥ 8`, `λ ≥ σ' + ρ`, offset `o < 8`:
`E_{r₀ ∈ [1, 2^ρ)} |C_λ(m 2^{σ'-μ'} r₀)| ≤ 4 (1 - 2^{-16})^{G'}`, `G'` the number of `n'`-good
windows of the tiling of `[σ', σ'+ρ)` (the window digits of `m d r₀` are `⌊m r₀/2^{μ'}⌋`, at
most 2-to-1 in `r₀`). -/
theorem lemmaI_transfer (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n' σ' ρ μ' o m : ℕ)
    (hρ : 8 ≤ ρ) (ho : o < 8) (hμ : μ' ≤ σ') (hlam : σ' + ρ ≤ lam) (hm1 : 2 ^ μ' < 2 * m)
    (hm2 : m ≤ 2 ^ μ') :
    (∑ r₀ ∈ Ico 1 (2 ^ ρ), ‖DI α lam n' (m * 2 ^ (σ' - μ') * r₀)‖) / ((2 ^ ρ - 1 : ℕ) : ℝ) ≤
      4 * (1 - (2 : ℝ)⁻¹ ^ 16) ^ Gcount n' σ' ρ o := by
  have h := lemma_wg15_W_I_avg α hα lam n' σ' o (ρ / 8 - 1) ρ (by omega) (by omega) hlam
    (fun r => m * r / 2 ^ μ') (fun r hr => floor_mul_lt hm2 (mem_Ico.1 hr).2)
    (fun x _ => floor_mul_twoToOne hm1 x) (fun r => m * 2 ^ (σ' - μ') * r)
    (fun r hr => digits_a hμ hm2 (mem_Ico.1 hr).2)
  refine le_trans h ?_
  have := prod_le_G_I n' σ' ρ o
  linarith

end DigitSums.D8Windows4

#print axioms DigitSums.D8Windows4.floor_mul_twoToOne
#print axioms DigitSums.D8Windows4.digits_a
#print axioms DigitSums.D8Windows4.sum_digits_c
#print axioms DigitSums.D8Windows4.c0_lt
#print axioms DigitSums.D8Windows4.step6
#print axioms DigitSums.D8Windows4.step6_G
#print axioms DigitSums.D8Windows4.window_isWindow_I
#print axioms DigitSums.D8Windows4.lemma_wg15_W_I
#print axioms DigitSums.D8Windows4.lemma_wg15_W_I_avg
#print axioms DigitSums.D8Windows4.lemmaI_transfer
