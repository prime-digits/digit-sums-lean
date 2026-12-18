import DigitSums.H4P.HL.E.R13_MinorParts
import DigitSums.H4P.HL.E.R13_MajorKernel

/-!
# R13.5b+c (seat r13): `TileTransfer` — the `W`-trick and the dyadic tiling

Paper: `H4-final-v7.3.tex`, proof of `lem:parseval-sharp`, minor-arc bullet, l.280–281:
"Expanding `1_{m ≡ b_k (W)}` into `W` additive shifts expresses `\hat{Λ̃_k}(β)` as an average of
`S'((β + c)/W)` … over the `d + 1` dyadic intervals … the shift `Wn + b_k` moves only `O(W)`
terms at the two ends … `∫_𝕋 |S - S'_ℓ|² ≪ X_ℓ^{1/2} L²` … the substitution `γ = (β+c)/W`
(so `dβ = W dγ`) maps an arc of length `1/H^k` into an arc of length `1/(W H^k)`."

We prove the named child `H4P.HL.E.R13.Minor.TileTransfer d k` (R13_MinorParts) for all `d, k`.

Write `W = primorial w`, `c = b + P_k(r)`, `X' = X/W`, `N₁ = ⌊X'⌋`, `N₂ = ⌊2^{d+1}X'⌋`.
* `fhat_eq`: `f̂(β) = (φ(W)/W) G(β) - Ê(β)`, `G(β) = ∑_{N₁<n≤N₂} Λ'(Wn+c) e(-nβ)`.
* `G_eq` (the `W` additive shifts): `G(β) = W⁻¹ ∑_{c'<W} e(-cγ_{c'}) T(γ_{c'})`,
  `γ_{c'} = (c' - β)/W`, `T(γ) = ∑_{WN₁+c < m ≤ WN₂+c} Λ'(m) e(mγ)`.
* `T = ∑_{ℓ ≤ d} S(2^ℓ X, ·) + R` with `R` a trigonometric polynomial whose coefficients live on
  the two end strips (`≤ 2(W + c)` integers) and on the prime powers `p^j`, `j ≥ 2`
  (`≤ √Y · log Y/log 2` of them), each `≤ log Y` (`sumsq_r_le`).
* Pointwise `1_{Mc}|f̂|² ≤ (2(d+2)/W) ∑_{c'} (∑_ℓ 1_{𝔪}|S_ℓ|² + |R|²)(γ_{c'}) + 2·1_{Mc}|Ê|²`,
  then the substitution `β ↦ γ_{c'}` (`dβ = W dγ`) and Parseval for `R`.
-/

open Finset MeasureTheory Filter
open scoped ComplexConjugate

namespace H4P.HL.E.R13.Tile

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-! ### Trigonometric polynomials indexed by `ℕ` -/

/-- `∑_{m∈S} a_m e(mγ)`. -/
noncomputable def trigN (S : Finset ℕ) (a : ℕ → ℝ) (γ : ℝ) : ℂ :=
  ∑ m ∈ S, (a m : ℂ) * e ((m : ℝ) * γ)

theorem continuous_trigN (S : Finset ℕ) (a : ℕ → ℝ) : Continuous (trigN S a) := by
  unfold trigN
  exact continuous_finsetSum _ fun m _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem trigN_add_one (S : Finset ℕ) (a : ℕ → ℝ) (γ : ℝ) : trigN S a (γ + 1) = trigN S a γ := by
  unfold trigN
  refine sum_congr rfl fun m _ => ?_
  rw [show (m : ℝ) * (γ + 1) = (m : ℝ) * γ + ((m : ℤ) : ℝ) by push_cast; ring, e_add',
    e_int_mul, mul_one]

theorem trigN_eq_conj (S : Finset ℕ) (a : ℕ → ℝ) (γ : ℝ) :
    trigN S a γ = conj (fhat (S.map Nat.castEmbedding) (fun n => ((a n.toNat : ℝ) : ℂ)) γ) := by
  unfold trigN fhat
  rw [map_sum, Finset.sum_map]
  refine sum_congr rfl fun m _ => ?_
  simp only [Nat.castEmbedding_apply, Int.toNat_natCast, map_mul, Complex.conj_ofReal, conj_e,
    neg_neg, Int.cast_natCast]

/-- Parseval on `[0, 1]`. -/
theorem integral_trigN_sq (S : Finset ℕ) (a : ℕ → ℝ) :
    ∫ γ in (0 : ℝ)..1, ‖trigN S a γ‖ ^ 2 = ∑ m ∈ S, a m ^ 2 := by
  have h : ∀ γ, ‖trigN S a γ‖ ^ 2 = Fsq (S.map Nat.castEmbedding) (fun n => a n.toNat) γ := by
    intro γ; rw [trigN_eq_conj, Complex.norm_conj]; rfl
  simp_rw [h]
  rw [integral_Fsq, sum_map]
  simp [Int.toNat_natCast]

/-- Parseval on any interval of length `ℓ ∈ [0, 1]`: at most `∑ a_m²`. -/
theorem integral_trigN_sq_le (S : Finset ℕ) (a : ℕ → ℝ) (s ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∫ γ in Set.Icc s (s + ℓ), ‖trigN S a γ‖ ^ 2 ≤ ∑ m ∈ S, a m ^ 2 := by
  have hc : Continuous fun γ => ‖trigN S a γ‖ ^ 2 := (continuous_trigN S a).norm.pow 2
  have hper : Function.Periodic (fun γ => ‖trigN S a γ‖ ^ 2) 1 := fun γ => by
    simp only [trigN_add_one]
  calc ∫ γ in Set.Icc s (s + ℓ), ‖trigN S a γ‖ ^ 2
      ≤ ∫ γ in Set.Icc s (s + 1), ‖trigN S a γ‖ ^ 2 :=
        setIntegral_mono_set hc.integrableOn_Icc (ae_of_all _ fun γ => sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx => (Set.Icc_subset_Icc le_rfl (by linarith)) hx)
    _ = ∫ γ in s..s + 1, ‖trigN S a γ‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    _ = ∫ γ in (0 : ℝ)..0 + 1, ‖trigN S a γ‖ ^ 2 := hper.intervalIntegral_add_eq s 0
    _ = ∑ m ∈ S, a m ^ 2 := by rw [zero_add, integral_trigN_sq]

/-! ### Elementary inequalities -/

theorem norm_sub_sq_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_sub_le x y
  have h0 := norm_nonneg (x - y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg x, norm_nonneg y]

/-- `‖∑_{i∈s} u_i‖² ≤ #s ∑ ‖u_i‖²`. -/
theorem norm_sum_sq_le {ι : Type*} (s : Finset ι) (u : ι → ℂ) :
    ‖∑ i ∈ s, u i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, u i‖ ≤ ∑ i ∈ s, ‖u i‖ := norm_sum_le _ _
  have h2 : (∑ i ∈ s, ‖u i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖u i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc ‖∑ i ∈ s, u i‖ ^ 2 ≤ (∑ i ∈ s, ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-! ### Integer intervals -/

theorem sum_Icc_int_eq {M : Type*} [AddCommMonoid M] (a b : ℕ) (g : ℤ → M) :
    ∑ n ∈ Finset.Icc (a : ℤ) (b : ℤ), g n = ∑ n ∈ Finset.Icc a b, g (n : ℤ) := by
  have h : Finset.Icc (a : ℤ) (b : ℤ) = (Finset.Icc a b).map Nat.castEmbedding := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_map, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨n.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [h, sum_map]
  rfl

/-- The windows `(⌊2^ℓ X⌋, ⌊2^{ℓ+1} X⌋]`, `ℓ ≤ d`, tile `(⌊X⌋, ⌊2^{d+1} X⌋]`. -/
theorem sum_windows {M : Type*} [AddCommMonoid M] (X : ℝ) (hX : 0 ≤ X) (g : ℕ → M) (d : ℕ) :
    ∑ ℓ ∈ range (d + 1), ∑ m ∈ win (2 ^ ℓ * X), g m =
      ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 ^ (d + 1) * X⌋₊, g m := by
  induction d with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul, pow_one, win]
  | succ d ih =>
    rw [sum_range_succ, ih]
    have e1 : win (2 ^ (d + 1) * X) = Finset.Ioc ⌊2 ^ (d + 1) * X⌋₊ ⌊2 ^ (d + 1 + 1) * X⌋₊ := by
      unfold win; congr 2; ring_nf
    rw [e1]
    refine sum_Ioc_consecutive _ ?_ ?_
    · exact Nat.floor_le_floor (le_mul_of_one_le_left hX (one_le_pow₀ (by norm_num)))
    · exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) hX)

/-- `W ⌊y/W⌋ ≤ ⌊y⌋ < W ⌊y/W⌋ + W`. -/
theorem floor_div_bounds (y : ℝ) (W : ℕ) (hW : 0 < W) :
    W * ⌊y / W⌋₊ ≤ ⌊y⌋₊ ∧ ⌊y⌋₊ < W * ⌊y / W⌋₊ + W := by
  rw [Nat.floor_div_natCast]
  constructor
  · rw [mul_comm]; exact Nat.div_mul_le_self _ _
  · have := Nat.lt_div_mul_add (a := ⌊y⌋₊) hW
    linarith [mul_comm (⌊y⌋₊ / W) W]

/-- Prime powers `p^j` (`j ≥ 2`) up to `Y`: at most `√Y · K` of them, `2^{K+1} > Y`. -/
theorem card_ppow_le (Y K : ℕ) (hK : ∀ j : ℕ, 2 ^ j ≤ Y → j ≤ K) :
    ((Finset.Icc 1 Y).filter (fun m => vM m ≠ 0 ∧ ¬ m.Prime)).card ≤ Nat.sqrt Y * K := by
  classical
  have hsub : (Finset.Icc 1 Y).filter (fun m => vM m ≠ 0 ∧ ¬ m.Prime) ⊆
      (Finset.Icc 1 (Nat.sqrt Y) ×ˢ Finset.Icc 2 (K + 1)).image (fun p => p.1 ^ p.2) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmY⟩, hv, hnp⟩ := hm
    have hpp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hv
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff m).1 hpp
    have hj2 : 2 ≤ j := by
      by_contra h
      have : j = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    rw [Finset.mem_image]
    refine ⟨(p, j), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hp1 := hp.one_lt
    refine ⟨⟨hp.one_le, ?_⟩, ⟨hj2, ?_⟩⟩
    · rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
        _ ≤ Y := hmY
    · have : 2 ^ j ≤ Y := le_trans (Nat.pow_le_pow_left hp.two_le j) hmY
      have := hK j this
      omega
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  have : K + 1 + 1 - 2 = K := by omega
  rw [this, Nat.add_sub_cancel]

/-! ### The objects at a fixed `X` -/

/-- `N₁ = ⌊X'⌋`. -/
noncomputable def N1 (w : ℕ) (X : ℝ) : ℕ := ⌊D.R15.Xp w X⌋₊
/-- `N₂ = ⌊2^{d+1} X'⌋`. -/
noncomputable def N2 (d w : ℕ) (X : ℝ) : ℕ := ⌊2 ^ (d + 1) * D.R15.Xp w X⌋₊

/-- `G(β) = ∑_{N₁ < n ≤ N₂} Λ'(Wn + c) e(-nβ)`. -/
noncomputable def Gs (d w c : ℕ) (X β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc (N1 w X) (N2 d w X), (HL2a.vMp (primorial w * n + c) : ℂ) * e (-((n : ℝ) * β))

/-- The `m`-window `J = (W N₁ + c, W N₂ + c]`. -/
noncomputable def Jm (d w c : ℕ) (X : ℝ) : Finset ℕ :=
  Finset.Ioc (primorial w * N1 w X + c) (primorial w * N2 d w X + c)

/-- The dyadic window `J' = (⌊X⌋, ⌊2^{d+1}X⌋]`. -/
noncomputable def Jd (d : ℕ) (X : ℝ) : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊2 ^ (d + 1) * X⌋₊

/-- The coefficients of `R = T - ∑_ℓ S_ℓ`. -/
noncomputable def Rc (d w c : ℕ) (X : ℝ) (m : ℕ) : ℝ :=
  (if m ∈ Jm d w c X then HL2a.vMp m else 0) - (if m ∈ Jd d X then vM m else 0)

theorem Xp_nonneg (w : ℕ) (X : ℝ) (hX : 0 ≤ X) : 0 ≤ D.R15.Xp w X := by
  unfold D.R15.Xp
  exact div_nonneg hX (Nat.cast_nonneg _)

/-- **The `W`-trick, step 1**: `f̂ = (φ(W)/W) G - Ê`. -/
theorem fhat_eq (d k w b r : ℕ) (X : ℝ) (hX : 0 ≤ X) (β : ℝ) :
    fhat (D.R13.Sf d w X) (fun n => ((D.R15.fZ d k w b r X n : ℝ) : ℂ)) β =
      (((Nat.totient (primorial w) : ℝ) / primorial w : ℝ) : ℂ) * Gs d w (b + shift r k) X β -
        Minor.Ehat (Minor.aX w X) (Minor.bX d w X) β := by
  have hXp := Xp_nonneg w X hX
  have h2Xp : 0 ≤ 2 ^ (d + 1) * D.R15.Xp w X := mul_nonneg (by positivity) hXp
  -- the condition of `fbu`
  have hcond : ∀ n : ℕ, (D.R15.Xp w X < n ∧ (n : ℝ) ≤ 2 ^ (d + 1) * D.R15.Xp w X) ↔
      n ∈ Finset.Ioc (N1 w X) (N2 d w X) := by
    intro n
    rw [Finset.mem_Ioc, N1, N2, Nat.floor_lt hXp, Nat.le_floor_iff h2Xp]
  have hS : D.R13.Sf d w X = Finset.Icc ((1 : ℕ) : ℤ) ((N2 d w X : ℕ) : ℤ) := by
    unfold D.R13.Sf N2; rfl
  unfold fhat
  rw [hS, sum_Icc_int_eq]
  have hE : Minor.Ehat (Minor.aX w X) (Minor.bX d w X) β =
      ∑ n ∈ Finset.Ioc (N1 w X) (N2 d w X), e (-((n : ℝ) * β)) := by
    unfold Minor.Ehat Minor.aX Minor.bX
    rw [sum_Icc_int_eq, ← N1, ← N2, Finset.Icc_add_one_left_eq_Ioc]
    rfl
  have hfZ : ∀ n : ℕ, D.R15.fZ d k w b r X (n : ℤ) =
      if n ∈ Finset.Ioc (N1 w X) (N2 d w X) then
        (Nat.totient (primorial w) : ℝ) / primorial w * HL2a.vMp (primorial w * n + (b + shift r k)) - 1
      else 0 := by
    intro n
    unfold D.R15.fZ C3.R5BU.fbu C3.fk C3.LamTilde
    rw [Int.toNat_natCast]
    by_cases h : n ∈ Finset.Ioc (N1 w X) (N2 d w X)
    · have h' : X / (primorial w : ℝ) < n ∧ (n : ℝ) ≤ 2 ^ (d + 1) * (X / (primorial w : ℝ)) :=
        (hcond n).2 h
      rw [if_pos h', if_pos h, mul_one]
    · have h' : ¬ (X / (primorial w : ℝ) < n ∧ (n : ℝ) ≤ 2 ^ (d + 1) * (X / (primorial w : ℝ))) :=
        fun h' => h ((hcond n).1 h')
      rw [if_neg h', if_neg h, mul_zero]
  have hsub : Finset.Ioc (N1 w X) (N2 d w X) ⊆ Finset.Icc 1 (N2 d w X) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    omega
  rw [hE, Gs, mul_sum, ← sum_sub_distrib]
  rw [← sum_subset hsub (fun n _ hn => by dsimp only; rw [hfZ, if_neg hn]; simp)]
  refine sum_congr rfl fun n hn => ?_
  dsimp only
  rw [hfZ, if_pos hn]
  push_cast
  ring

/-- **The `W`-trick, step 2** (the `W` additive shifts):
`G(β) = W⁻¹ ∑_{c'<W} e(-c γ_{c'}) T(γ_{c'})`, `γ_{c'} = (c' - β)/W`. -/
theorem G_eq (d w c : ℕ) (X β : ℝ) :
    Gs d w c X β = (1 / (primorial w : ℂ)) * ∑ c' ∈ range (primorial w),
      e (-((c : ℝ) * (((c' : ℝ) - β) / primorial w))) *
        trigN (Jm d w c X) HL2a.vMp (((c' : ℝ) - β) / primorial w) := by
  have hW0 : 0 < primorial w := HL2a.primorial_pos w
  have hWR : (primorial w : ℝ) ≠ 0 := by exact_mod_cast hW0.ne'
  have hWC : (primorial w : ℂ) ≠ 0 := by exact_mod_cast hW0.ne'
  set W := primorial w with hWdef
  -- expand and swap
  have h1 : ∀ c' : ℕ, e (-((c : ℝ) * (((c' : ℝ) - β) / W))) *
      trigN (Jm d w c X) HL2a.vMp (((c' : ℝ) - β) / W) =
      ∑ m ∈ Jm d w c X, (HL2a.vMp m : ℂ) *
        (e ((c' : ℝ) * (((m : ℤ) - c : ℤ) : ℝ) / W) * e (-((((m : ℝ) - c) / W) * β))) := by
    intro c'
    unfold trigN
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [← e_add', mul_left_comm, ← e_add']
    congr 2
    push_cast
    field_simp
    ring
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ m ∈ Jm d w c X, ∑ c' ∈ range W, (HL2a.vMp m : ℂ) *
      (e ((c' : ℝ) * (((m : ℤ) - c : ℤ) : ℝ) / W) * e (-((((m : ℝ) - c) / W) * β))) =
      (W : ℂ) * (if (W : ℤ) ∣ ((m : ℤ) - c) then (HL2a.vMp m : ℂ) * e (-((((m : ℝ) - c) / W) * β))
        else 0) := by
    intro m _
    rw [← mul_sum, ← sum_mul, sum_e_div W hW0]
    split_ifs <;> ring
  rw [sum_congr rfl h2, ← mul_sum, ← mul_assoc, one_div_mul_cancel hWC, one_mul, ← sum_filter]
  -- the filter is the image of `n ↦ Wn + c`
  have himg : (Jm d w c X).filter (fun m : ℕ => (W : ℤ) ∣ ((m : ℤ) - c)) =
      (Finset.Ioc (N1 w X) (N2 d w X)).image (fun n => W * n + c) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_image, Jm, Finset.mem_Ioc, ← hWdef]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, hj⟩⟩
      have hmc : c ≤ m := by omega
      have hj0 : 0 ≤ j := by
        by_contra hneg
        push_neg at hneg
        have : (W : ℤ) * j < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hW0) hneg
        omega
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
      have hm : m = W * n + c := by
        have : (m : ℤ) = W * n + c := by linarith
        exact_mod_cast this
      subst hm
      refine ⟨n, ⟨?_, ?_⟩, rfl⟩
      · exact Nat.lt_of_mul_lt_mul_left (a := W) (by omega)
      · exact Nat.le_of_mul_le_mul_left (by omega) hW0
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨n, by push_cast; ring⟩⟩
      · have := Nat.mul_lt_mul_of_pos_left h1 hW0; omega
      · have := Nat.mul_le_mul_left W h2; omega
  rw [himg, sum_image (fun n₁ _ n₂ _ h => by
    have : W * n₁ = W * n₂ := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hW0 this)]
  unfold Gs
  refine sum_congr rfl fun n _ => ?_
  congr 3
  push_cast
  field_simp
  ring

/-- **The dyadic tiling**: `T = ∑_{ℓ ≤ d} S(2^ℓ X, ·) + R`. -/
theorem T_eq (d w c : ℕ) (X : ℝ) (hX : 0 ≤ X) (γ : ℝ) :
    trigN (Jm d w c X) HL2a.vMp γ =
      ∑ ℓ ∈ range (d + 1), S (2 ^ ℓ * X) γ + trigN (Jm d w c X ∪ Jd d X) (Rc d w c X) γ := by
  classical
  have hS : ∑ ℓ ∈ range (d + 1), S (2 ^ ℓ * X) γ =
      ∑ m ∈ Jd d X, (vM m : ℂ) * e ((m : ℝ) * γ) := by
    unfold S Jd
    exact sum_windows X hX (fun m => (vM m : ℂ) * e ((m : ℝ) * γ)) d
  have hR : trigN (Jm d w c X ∪ Jd d X) (Rc d w c X) γ =
      trigN (Jm d w c X) HL2a.vMp γ - ∑ m ∈ Jd d X, (vM m : ℂ) * e ((m : ℝ) * γ) := by
    unfold trigN Rc
    have e1 : ∀ m ∈ Jm d w c X ∪ Jd d X,
        ((((if m ∈ Jm d w c X then HL2a.vMp m else 0) - (if m ∈ Jd d X then vM m else 0) : ℝ)) : ℂ)
          * e ((m : ℝ) * γ) =
        (if m ∈ Jm d w c X then (HL2a.vMp m : ℂ) * e ((m : ℝ) * γ) else 0) -
          (if m ∈ Jd d X then (vM m : ℂ) * e ((m : ℝ) * γ) else 0) := by
      intro m _
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl e1, sum_sub_distrib, sum_ite_mem, sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]
  rw [hR, hS]
  ring

/-! ### Bounds used for integrability -/

theorem norm_trigN_le (S' : Finset ℕ) (a : ℕ → ℝ) (γ : ℝ) :
    ‖trigN S' a γ‖ ≤ ∑ m ∈ S', |a m| := by
  unfold trigN
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun m _ => ?_))
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_S_le (Y γ : ℝ) : ‖S Y γ‖ ≤ ∑ n ∈ win Y, |vM n| := by
  unfold S
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun m _ => ?_))
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem norm_Ehat_le_card (a b : ℤ) (β : ℝ) : ‖Minor.Ehat a b β‖ ≤ (Finset.Icc a b).card := by
  unfold Minor.Ehat
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_e]

theorem continuous_S' (Y : ℝ) : Continuous (fun α => S Y α) := by
  unfold S
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem continuous_Ehat (a b : ℤ) : Continuous (Minor.Ehat a b) := by
  unfold Minor.Ehat
  exact continuous_finsetSum _ fun n _ =>
    continuous_e.comp (continuous_const.mul continuous_id).neg

theorem intOn_of_bdd (h : ℝ → ℝ) (hm : Measurable h) (B : ℝ) (hb : ∀ x, |h x| ≤ B) (a b : ℝ) :
    IntegrableOn h (Set.Icc a b) :=
  Measure.integrableOn_of_bounded (M := B) measure_Icc_lt_top.ne hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- The substitution `γ = (c' - β)/W`, `dβ = W dγ`. -/
theorem integral_subst (h : ℝ → ℝ) (W : ℝ) (hW : 0 < W) (c' t δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ β in Set.Icc t (t + δ), h ((c' - β) / W) =
      W * ∫ γ in Set.Icc ((c' - t - δ) / W) ((c' - t - δ) / W + δ / W), h γ := by
  have h1 : t ≤ t + δ := by linarith
  have h2 : (c' - t - δ) / W ≤ (c' - t - δ) / W + δ / W := by
    have : 0 ≤ δ / W := div_nonneg hδ hW.le
    linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2]
  have e1 : (fun β => h ((c' - β) / W)) = fun β => h (c' / W - β / W) := by
    funext β; congr 1; ring
  rw [e1, intervalIntegral.integral_comp_sub_div (f := h) hW.ne' (c' / W), smul_eq_mul]
  congr 2 <;> ring

/-- `‖∑_{ℓ ≤ d} a_ℓ + z‖² ≤ (d+2)(∑ ‖a_ℓ‖² + ‖z‖²)`. -/
theorem norm_sum_add_sq_le (d : ℕ) (a : ℕ → ℂ) (z : ℂ) :
    ‖∑ ℓ ∈ range (d + 1), a ℓ + z‖ ^ 2 ≤
      ((d : ℝ) + 2) * (∑ ℓ ∈ range (d + 1), ‖a ℓ‖ ^ 2 + ‖z‖ ^ 2) := by
  set u : ℕ → ℂ := fun i => if i < d + 1 then a i else z
  have hu : ∑ i ∈ range (d + 2), u i = ∑ ℓ ∈ range (d + 1), a ℓ + z := by
    rw [sum_range_succ]
    simp only [u, lt_irrefl, if_false]
    congr 1
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]
  have hu2 : ∑ i ∈ range (d + 2), ‖u i‖ ^ 2 = ∑ ℓ ∈ range (d + 1), ‖a ℓ‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [sum_range_succ]
    simp only [u, lt_irrefl, if_false]
    congr 1
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.1 hi)]
  have h := norm_sum_sq_le (range (d + 2)) u
  rw [hu, hu2, card_range] at h
  push_cast at h
  linarith

/-! ### The core estimate at a fixed `X` -/

/-- **R13.5b+c at a fixed `X`**, given the bound `2(d+2) ∑ R_m² ≤ X^{3/4}` on the coefficients of
`R` (proved for large `X` in `sumsq_Rc_le`). -/
theorem tile_core (d k w b r : ℕ) (X : ℝ) (hX : 0 ≤ X) (b₀ D₀ V M : ℝ) (hV : 1 ≤ V)
    (Mc : Set ℝ) (hMc : MeasurableSet Mc)
    (htr : ∀ ℓ ≤ d, ∀ c : ℤ, ∀ γ : ℝ, (c : ℝ) - (primorial w : ℝ) * γ ∈ Mc →
        γ ∈ minorArcs (2 ^ ℓ * X) b₀ D₀)
    (hM : ∀ ℓ ≤ d, ∀ t : ℝ, ∫ γ in Set.Icc t (t + 1 / ((primorial w : ℝ) * V)) ∩
        minorArcs (2 ^ ℓ * X) b₀ D₀, ‖S (2 ^ ℓ * X) γ‖ ^ 2 ≤ M)
    (hR : 2 * ((d : ℝ) + 2) * ∑ m ∈ Jm d w (b + shift r k) X ∪ Jd d X,
        Rc d w (b + shift r k) X m ^ 2 ≤ X ^ (3 / 4 : ℝ))
    (t : ℝ) :
    ∫ β in Set.Icc t (t + 1 / V),
        Mc.indicator (Fsq (D.R13.Sf d w X) (D.R15.fZ d k w b r X)) β ≤
      2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) * (primorial w : ℝ) * M +
        (primorial w : ℝ) * X ^ (3 / 4 : ℝ) +
        2 * ∫ β in Set.Icc t (t + 1 / V),
          Mc.indicator (fun β => ‖Minor.Ehat (Minor.aX w X) (Minor.bX d w X) β‖ ^ 2) β := by
  classical
  set W := primorial w with hWdef
  have hW0 : 0 < W := HL2a.primorial_pos w
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW0
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
  set c := b + shift r k with hc
  set F := Fsq (D.R13.Sf d w X) (D.R15.fZ d k w b r X) with hF
  set Pf : ℕ → ℝ → ℝ := fun ℓ => (minorArcs (2 ^ ℓ * X) b₀ D₀).indicator
    (fun γ => ‖S (2 ^ ℓ * X) γ‖ ^ 2) with hPf
  set Qf : ℝ → ℝ := fun γ => ‖trigN (Jm d w c X ∪ Jd d X) (Rc d w c X) γ‖ ^ 2 with hQf
  set Ef : ℝ → ℝ := Mc.indicator
    (fun β => ‖Minor.Ehat (Minor.aX w X) (Minor.bX d w X) β‖ ^ 2) with hEf
  set gam : ℕ → ℝ → ℝ := fun c' β => ((c' : ℝ) - β) / W with hgam
  set SR : ℝ := ∑ m ∈ Jm d w c X ∪ Jd d X, Rc d w c X m ^ 2 with hSR
  have hmin : ∀ ℓ, MeasurableSet (minorArcs (2 ^ ℓ * X) b₀ D₀) := fun ℓ =>
    (measurableSet_majP _ _ _ _).compl
  have hPf0 : ∀ ℓ γ, 0 ≤ Pf ℓ γ := fun ℓ γ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) γ
  have hEf0 : ∀ β, 0 ≤ Ef β := fun β => Set.indicator_nonneg (fun _ _ => sq_nonneg _) β
  -- pointwise
  have hpt : ∀ β, Mc.indicator F β ≤
      (2 * ((d : ℝ) + 2) / W) * ∑ c' ∈ range W,
        (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) + 2 * Ef β := by
    intro β
    have hRHS0 : 0 ≤ (2 * ((d : ℝ) + 2) / W) * ∑ c' ∈ range W,
        (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) :=
      mul_nonneg (by positivity) (sum_nonneg fun c' _ =>
        add_nonneg (sum_nonneg fun ℓ _ => hPf0 _ _) (sq_nonneg _))
    by_cases hβ : β ∈ Mc
    · rw [Set.indicator_of_mem hβ]
      have hEβ : Ef β = ‖Minor.Ehat (Minor.aX w X) (Minor.bX d w X) β‖ ^ 2 := by
        rw [hEf, Set.indicator_of_mem hβ]
      -- `F ≤ 2‖G‖² + 2‖Ê‖²`
      have hρ0 : (0 : ℝ) ≤ (Nat.totient W : ℝ) / W := by positivity
      have hρ1 : (Nat.totient W : ℝ) / W ≤ 1 := by
        rw [div_le_one hWR]; exact_mod_cast Nat.totient_le _
      have hF1 : F β ≤ 2 * ‖Gs d w c X β‖ ^ 2 +
          2 * ‖Minor.Ehat (Minor.aX w X) (Minor.bX d w X) β‖ ^ 2 := by
        have h1 : F β = ‖(((Nat.totient W : ℝ) / W : ℝ) : ℂ) * Gs d w c X β -
            Minor.Ehat (Minor.aX w X) (Minor.bX d w X) β‖ ^ 2 := by
          rw [hF, Fsq, fhat_eq d k w b r X hX β]
        rw [h1]
        refine (norm_sub_sq_le _ _).trans ?_
        have h2 : ‖(((Nat.totient W : ℝ) / W : ℝ) : ℂ) * Gs d w c X β‖ ^ 2 ≤
            ‖Gs d w c X β‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hρ0 hρ1)
        linarith
      -- `‖G‖² ≤ W⁻¹ ∑_{c'} ‖T(γ_{c'})‖²`
      have hG : ‖Gs d w c X β‖ ^ 2 ≤
          (1 / (W : ℝ)) * ∑ c' ∈ range W, ‖trigN (Jm d w c X) HL2a.vMp (gam c' β)‖ ^ 2 := by
        rw [G_eq d w c X β]
        have h1 := norm_sum_sq_le (range W) (fun c' => e (-((c : ℝ) * (((c' : ℝ) - β) / W))) *
          trigN (Jm d w c X) HL2a.vMp (((c' : ℝ) - β) / W))
        rw [card_range] at h1
        simp only [norm_mul, norm_e, one_mul] at h1
        rw [norm_mul, mul_pow]
        have hn : ‖(1 / (W : ℂ))‖ ^ 2 = 1 / (W : ℝ) ^ 2 := by
          rw [norm_div, norm_one, Complex.norm_natCast, div_pow, one_pow]
        rw [hn]
        calc 1 / (W : ℝ) ^ 2 * ‖∑ c' ∈ range W, e (-((c : ℝ) * (((c' : ℝ) - β) / W))) *
              trigN (Jm d w c X) HL2a.vMp (((c' : ℝ) - β) / W)‖ ^ 2
            ≤ 1 / (W : ℝ) ^ 2 * ((W : ℝ) * ∑ c' ∈ range W,
                ‖trigN (Jm d w c X) HL2a.vMp (((c' : ℝ) - β) / W)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 / (W : ℝ)) * ∑ c' ∈ range W, ‖trigN (Jm d w c X) HL2a.vMp (gam c' β)‖ ^ 2 := by
              simp only [hgam]; field_simp
      -- `‖T‖² ≤ (d+2)(∑_ℓ P_ℓ + Q)` on `Mc`
      have hT : ∀ c' ∈ range W, ‖trigN (Jm d w c X) HL2a.vMp (gam c' β)‖ ^ 2 ≤
          ((d : ℝ) + 2) * (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) := by
        intro c' _
        rw [T_eq d w c X hX]
        refine (norm_sum_add_sq_le d _ _).trans (le_of_eq ?_)
        congr 2
        refine sum_congr rfl fun ℓ hℓ => ?_
        have hℓd : ℓ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hℓ)
        have hmem : gam c' β ∈ minorArcs (2 ^ ℓ * X) b₀ D₀ := by
          refine htr ℓ hℓd (c' : ℤ) (gam c' β) ?_
          have : ((c' : ℤ) : ℝ) - (W : ℝ) * gam c' β = β := by
            simp only [hgam]; push_cast; field_simp; ring
          rw [this]; exact hβ
        simp only [hPf]
        rw [Set.indicator_of_mem hmem]
      have hsum : ∑ c' ∈ range W, ‖trigN (Jm d w c X) HL2a.vMp (gam c' β)‖ ^ 2 ≤
          ((d : ℝ) + 2) * ∑ c' ∈ range W,
            (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) := by
        rw [mul_sum]; exact sum_le_sum hT
      have : (1 / (W : ℝ)) * ∑ c' ∈ range W, ‖trigN (Jm d w c X) HL2a.vMp (gam c' β)‖ ^ 2 ≤
          (1 / (W : ℝ)) * (((d : ℝ) + 2) * ∑ c' ∈ range W,
            (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      have e2 : (2 * ((d : ℝ) + 2) / W) * ∑ c' ∈ range W,
          (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) =
          2 * ((1 / (W : ℝ)) * (((d : ℝ) + 2) * ∑ c' ∈ range W,
            (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)))) := by
        field_simp
      rw [e2, hEβ]
      linarith
    · rw [Set.indicator_of_notMem hβ]
      have := hEf0 β
      linarith
  -- integrability
  have hgm : ∀ c' : ℕ, Measurable (gam c') := fun c' =>
    (measurable_const.sub measurable_id).div_const _
  have hPm : ∀ ℓ, Measurable (Pf ℓ) := fun ℓ =>
    ((continuous_S' _).norm.pow 2).measurable.indicator (hmin ℓ)
  set BS : ℕ → ℝ := fun ℓ => (∑ n ∈ win (2 ^ ℓ * X), |vM n|) ^ 2 with hBS
  have hPb : ∀ ℓ γ, |Pf ℓ γ| ≤ BS ℓ := by
    intro ℓ γ
    rw [abs_of_nonneg (hPf0 ℓ γ)]
    refine (Set.indicator_le_self' (fun _ _ => sq_nonneg _) γ).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_S_le _ _) 2
  have hQc : Continuous Qf := (continuous_trigN _ _).norm.pow 2
  have hQb : ∀ γ, |Qf γ| ≤ (∑ m ∈ Jm d w c X ∪ Jd d X, |Rc d w c X m|) ^ 2 := by
    intro γ
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_trigN_le _ _ _) 2
  have hEm : Measurable Ef :=
    ((continuous_Ehat _ _).norm.pow 2).measurable.indicator hMc
  have hEb : ∀ β, |Ef β| ≤ (((Finset.Icc (Minor.aX w X) (Minor.bX d w X)).card : ℕ) : ℝ) ^ 2 := by
    intro β
    rw [abs_of_nonneg (hEf0 β)]
    refine (Set.indicator_le_self' (fun _ _ => sq_nonneg _) β).trans ?_
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_Ehat_le_card _ _ _) 2
  set a1 := t + 1 / V
  have iP : ∀ c' ℓ, IntegrableOn (fun β => Pf ℓ (gam c' β)) (Set.Icc t a1) := fun c' ℓ =>
    intOn_of_bdd _ ((hPm ℓ).comp (hgm c')) (BS ℓ) (fun β => hPb ℓ _) _ _
  have iQ : ∀ c', IntegrableOn (fun β => Qf (gam c' β)) (Set.Icc t a1) := fun c' =>
    intOn_of_bdd _ (hQc.measurable.comp (hgm c')) _ (fun β => hQb _) _ _
  have iE : IntegrableOn Ef (Set.Icc t a1) := intOn_of_bdd _ hEm _ hEb _ _
  have iInner : ∀ c', IntegrableOn
      (fun β => ∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) (Set.Icc t a1) :=
    fun c' => (integrable_finsetSum _ fun ℓ _ => iP c' ℓ).add (iQ c')
  have iRHS : IntegrableOn (fun β => (2 * ((d : ℝ) + 2) / W) * ∑ c' ∈ range W,
      (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) + 2 * Ef β) (Set.Icc t a1) :=
    ((integrable_finsetSum _ fun c' _ => iInner c').const_mul _).add (iE.const_mul _)
  have iLHS : IntegrableOn (Mc.indicator F) (Set.Icc t a1) := by
    refine intOn_of_bdd _ ((continuous_Fsq _ _).measurable.indicator hMc)
      ((∑ n ∈ D.R13.Sf d w X, |D.R15.fZ d k w b r X n|) ^ 2) (fun β => ?_) _ _
    rw [abs_of_nonneg (Set.indicator_nonneg (fun _ _ => Fsq_nonneg _ _ _) β)]
    exact (Set.indicator_le_self' (fun _ _ => Fsq_nonneg _ _ _) β).trans (Fsq_le _ _ _)
  -- the substituted integrals
  have hV0 : 0 < V := by linarith
  have hδ0 : (0 : ℝ) ≤ 1 / V := by positivity
  have hδW : (1 / V) / (W : ℝ) = 1 / ((W : ℝ) * V) := by field_simp
  have hIP : ∀ c' : ℕ, ∀ ℓ ∈ range (d + 1),
      ∫ β in Set.Icc t a1, Pf ℓ (gam c' β) ≤ W * M := by
    intro c' ℓ hℓ
    have hℓd : ℓ ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hℓ)
    simp only [hgam, a1]
    rw [integral_subst (Pf ℓ) W hWR c' t (1 / V) hδ0, hδW]
    refine mul_le_mul_of_nonneg_left ?_ hWR.le
    simp only [hPf]
    rw [setIntegral_indicator (hmin ℓ)]
    exact hM ℓ hℓd _
  have hIQ : ∀ c' : ℕ, ∫ β in Set.Icc t a1, Qf (gam c' β) ≤ W * SR := by
    intro c'
    simp only [hgam, a1]
    rw [integral_subst Qf W hWR c' t (1 / V) hδ0]
    refine mul_le_mul_of_nonneg_left ?_ hWR.le
    have hl1 : (1 / V) / (W : ℝ) ≤ 1 := by
      rw [div_le_one hWR]
      calc 1 / V ≤ 1 := by rw [div_le_one hV0]; exact hV
        _ ≤ W := hW1
    exact integral_trigN_sq_le _ _ _ _ (div_nonneg hδ0 hWR.le) hl1
  have hSR0 : 0 ≤ SR := sum_nonneg fun m _ => sq_nonneg _
  have hR' : 2 * ((d : ℝ) + 2) * SR ≤ X ^ (3 / 4 : ℝ) := hR
  calc ∫ β in Set.Icc t a1, Mc.indicator F β
      ≤ ∫ β in Set.Icc t a1, ((2 * ((d : ℝ) + 2) / W) * ∑ c' ∈ range W,
          (∑ ℓ ∈ range (d + 1), Pf ℓ (gam c' β) + Qf (gam c' β)) + 2 * Ef β) :=
        setIntegral_mono_on iLHS iRHS measurableSet_Icc fun β _ => hpt β
    _ = (2 * ((d : ℝ) + 2) / W) * ∑ c' ∈ range W,
          ((∑ ℓ ∈ range (d + 1), ∫ β in Set.Icc t a1, Pf ℓ (gam c' β)) +
            ∫ β in Set.Icc t a1, Qf (gam c' β)) + 2 * ∫ β in Set.Icc t a1, Ef β := by
        rw [integral_add ((integrable_finsetSum _ fun c' _ => iInner c').const_mul _)
          (iE.const_mul _), integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun c' _ => iInner c']
        congr 2
        refine sum_congr rfl fun c' _ => ?_
        rw [integral_add (integrable_finsetSum _ fun ℓ _ => iP c' ℓ) (iQ c'),
          integral_finsetSum _ fun ℓ _ => iP c' ℓ]
    _ ≤ (2 * ((d : ℝ) + 2) / W) * ∑ c' ∈ range W,
          (∑ ℓ ∈ range (d + 1), (W : ℝ) * M + W * SR) + 2 * ∫ β in Set.Icc t a1, Ef β := by
        have hin : ∀ c' ∈ range W, ((∑ ℓ ∈ range (d + 1), ∫ β in Set.Icc t a1, Pf ℓ (gam c' β)) +
            ∫ β in Set.Icc t a1, Qf (gam c' β)) ≤ (∑ ℓ ∈ range (d + 1), (W : ℝ) * M + W * SR) :=
          fun c' _ => add_le_add (sum_le_sum fun ℓ hℓ => hIP c' ℓ hℓ) (hIQ c')
        have hc0 : 0 ≤ 2 * ((d : ℝ) + 2) / W := by positivity
        linarith [mul_le_mul_of_nonneg_left (sum_le_sum hin) hc0]
    _ = 2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) * W * M + W * (2 * ((d : ℝ) + 2) * SR) +
          2 * ∫ β in Set.Icc t a1, Ef β := by
        rw [sum_const, card_range, nsmul_eq_mul, sum_const, card_range, nsmul_eq_mul]
        field_simp
        push_cast
        ring
    _ ≤ 2 * ((d : ℝ) + 2) * ((d : ℝ) + 1) * W * M + W * X ^ (3 / 4 : ℝ) +
          2 * ∫ β in Set.Icc t a1, Ef β := by
        have := mul_le_mul_of_nonneg_left hR' hWR.le
        linarith

/-! ### The coefficients of `R`: end strips and prime powers -/

/-- `∑ R_m² ≤ (2(W + c) + √Y · log₂ Y) (log Y)²`, `Y = ⌊2^{d+1}X⌋ + c`. -/
theorem sumsq_Rc_le (d w c : ℕ) (X : ℝ) (Y : ℕ) (hY : Y = ⌊2 ^ (d + 1) * X⌋₊ + c) :
    ∑ m ∈ Jm d w c X ∪ Jd d X, Rc d w c X m ^ 2 ≤
      (((2 * (primorial w + c) + Nat.sqrt Y * Nat.log 2 Y : ℕ) : ℝ)) * Real.log (Y : ℝ) ^ 2 := by
  classical
  have hW0 : 0 < primorial w := HL2a.primorial_pos w
  set W := primorial w with hWdef
  have hA := floor_div_bounds X W hW0
  have hB := floor_div_bounds (2 ^ (d + 1) * X) W hW0
  have hN1 : ⌊X / (W : ℝ)⌋₊ = N1 w X := rfl
  have hN2 : ⌊2 ^ (d + 1) * X / (W : ℝ)⌋₊ = N2 d w X := by
    unfold N2 D.R15.Xp; rw [mul_div_assoc]
  rw [hN1] at hA
  rw [hN2] at hB
  set A := W * N1 w X + c with hAdef
  set B := W * N2 d w X + c with hBdef
  set A' := ⌊X⌋₊ with hA'def
  set B' := ⌊2 ^ (d + 1) * X⌋₊ with hB'def
  set P : Finset ℕ := Finset.Ioc (min A A') (max A A') ∪ Finset.Ioc (min B B') (max B B')
    with hPdef
  set PP : Finset ℕ := (Finset.Icc 1 Y).filter (fun m => vM m ≠ 0 ∧ ¬ m.Prime) with hPPdef
  have hJm : ∀ m, m ∈ Jm d w c X ↔ A < m ∧ m ≤ B := fun m => Finset.mem_Ioc
  have hJd : ∀ m, m ∈ Jd d X ↔ A' < m ∧ m ≤ B' := fun m => Finset.mem_Ioc
  have hmY : ∀ m ∈ Jm d w c X ∪ Jd d X, 1 ≤ m ∧ m ≤ Y := by
    intro m hm
    rw [Finset.mem_union, hJm, hJd] at hm
    have h1 := hB.1
    generalize W * N1 w X = u at *
    generalize W * N2 d w X = v at *
    omega
  have hvan : ∀ m ∈ Jm d w c X ∪ Jd d X, m ∉ P ∪ PP → Rc d w c X m = 0 := by
    intro m hm hP
    rw [Finset.mem_union, not_or] at hP
    obtain ⟨hP1, hPP⟩ := hP
    have hiff : m ∈ Jm d w c X ↔ m ∈ Jd d X := by
      rw [hJm, hJd]
      simp only [hPdef, Finset.mem_union, Finset.mem_Ioc, not_or, not_and_or, not_lt,
        not_le] at hP1
      have h1 := hA.1
      have h2 := hA.2
      have h3 := hB.1
      have h4 := hB.2
      generalize W * N1 w X = u at *
      generalize W * N2 d w X = v at *
      omega
    unfold Rc
    by_cases h1 : m ∈ Jm d w c X
    · have h2 := hiff.1 h1
      rw [if_pos h1, if_pos h2]
      unfold HL2a.vMp
      split_ifs with hp
      · ring
      · have hv : vM m = 0 := by
          by_contra hne
          exact hPP (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 (hmY m hm), hne, hp⟩)
        rw [hv]; ring
    · have h2 : m ∉ Jd d X := fun h => h1 (hiff.2 h)
      rw [if_neg h1, if_neg h2]; ring
  have hbound : ∀ m ∈ (Jm d w c X ∪ Jd d X).filter (fun m => m ∈ P ∪ PP),
      Rc d w c X m ^ 2 ≤ Real.log (Y : ℝ) ^ 2 := by
    intro m hm'
    have hm := (Finset.mem_filter.1 hm').1
    obtain ⟨h1, h2⟩ := hmY m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h1
    have hlog : Real.log m ≤ Real.log Y :=
      Real.log_le_log (by linarith) (by exact_mod_cast h2)
    have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
    have hv0 : 0 ≤ vM m := ArithmeticFunction.vonMangoldt_nonneg
    have hv1 : vM m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
    have hp0 : 0 ≤ HL2a.vMp m := by unfold HL2a.vMp; split_ifs <;> linarith
    have hp1 : HL2a.vMp m ≤ Real.log m := by unfold HL2a.vMp; split_ifs <;> linarith
    have hR1 : -Real.log Y ≤ Rc d w c X m := by unfold Rc; split_ifs <;> linarith
    have hR2 : Rc d w c X m ≤ Real.log Y := by unfold Rc; split_ifs <;> linarith
    exact sq_le_sq' hR1 hR2
  have hsplit : ∑ m ∈ Jm d w c X ∪ Jd d X, Rc d w c X m ^ 2 =
      ∑ m ∈ (Jm d w c X ∪ Jd d X).filter (fun m => m ∈ P ∪ PP), Rc d w c X m ^ 2 := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun m hm => ?_
    split_ifs with h
    · rfl
    · rw [hvan m hm h]; ring
  have hcardP : P.card ≤ 2 * (W + c) := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ioc, Nat.card_Ioc]
    have h1 := hA.1
    have h2 := hA.2
    have h3 := hB.1
    have h4 := hB.2
    generalize W * N1 w X = u at *
    generalize W * N2 d w X = v at *
    omega
  have hcardPP : PP.card ≤ Nat.sqrt Y * Nat.log 2 Y :=
    card_ppow_le Y (Nat.log 2 Y) fun j hj => Nat.le_log_of_pow_le (by norm_num) hj
  have hcard : ((Jm d w c X ∪ Jd d X).filter (fun m => m ∈ P ∪ PP)).card ≤
      2 * (W + c) + Nat.sqrt Y * Nat.log 2 Y := by
    refine (card_le_card fun m hm => (Finset.mem_filter.1 hm).2).trans ?_
    exact (card_union_le _ _).trans (Nat.add_le_add hcardP hcardPP)
  rw [hsplit]
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

theorem sqrt_le_self' (a : ℝ) (ha : 1 ≤ a) : Real.sqrt a ≤ a := by
  calc Real.sqrt a ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = a := Real.sqrt_sq (by linarith)

/-- For large `X`, uniformly in `W ≤ log X`, `b < W`, `r ≤ W`: `2(d+2) ∑ R_m² ≤ X^{3/4}`. -/
theorem eventually_sumsq (d k : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ w b r : ℕ,
    (primorial w : ℝ) ≤ Real.log X → b < primorial w → r ≤ primorial w →
    2 * ((d : ℝ) + 2) * ∑ m ∈ Jm d w (b + shift r k) X ∪ Jd d X,
      Rc d w (b + shift r k) X m ^ 2 ≤ X ^ (3 / 4 : ℝ) := by
  set Q : ℝ := (d : ℝ) + 3 with hQdef
  set C : ℝ := 2 * ((d : ℝ) + 2) * (6 + 2 ^ (d + 3)) * Q ^ 3 with hCdef
  filter_upwards [R13Major.eventually_logpow_le C ((k + 3 : ℕ) : ℝ) (1 / 4) (by norm_num),
    eventually_ge_atTop (Real.exp 1)] with X hC hXe
  intro w b r hWL hb hr
  rw [Real.rpow_natCast] at hC
  set L := Real.log X with hLdef
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hXe
    rwa [Real.log_exp] at this
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hXe
  have hL0 : 0 ≤ L := by linarith
  have hQ1 : 1 ≤ Q := by rw [hQdef]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hd2 : (2 : ℝ) ≤ (d : ℝ) + 2 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have h6 : (6 : ℝ) ≤ 6 + 2 ^ (d + 3) := by linarith [show (0 : ℝ) ≤ 2 ^ (d + 3) by positivity]
  have hQ3 : (1 : ℝ) ≤ Q ^ 3 := one_le_pow₀ hQ1
  have hC3 : 3 ≤ C := by
    calc (3 : ℝ) ≤ 2 * 2 * 6 * 1 := by norm_num
      _ ≤ C := by rw [hCdef]; gcongr
  set W := primorial w with hWdef
  set c := b + shift r k with hcdef
  have hW0 : 0 < W := HL2a.primorial_pos w
  have hbL : (b : ℝ) ≤ L := le_trans (by exact_mod_cast hb.le) hWL
  have hrL : (r : ℝ) ≤ L := le_trans (by exact_mod_cast hr) hWL
  have hsh : (shift r k : ℝ) ≤ L ^ k := by
    unfold shift
    split_ifs
    · simp only [Nat.cast_zero]; positivity
    · push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrL k
  have hc : (c : ℝ) ≤ L + L ^ k := by
    rw [hcdef]; push_cast; linarith
  have hPk : L ≤ L ^ (k + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (k + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hPk' : L ^ k ≤ L ^ (k + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hPk3 : L ^ (k + 1) ≤ L ^ (k + 3) := pow_le_pow_right₀ hL1 (by omega)
  have hL3 : L ^ 3 ≤ L ^ (k + 3) := pow_le_pow_right₀ hL1 (by omega)
  have hP0 : 0 ≤ L ^ (k + 3) := by positivity
  have hWc : (W : ℝ) + c ≤ 3 * L ^ (k + 1) := by linarith
  have hX14 : X ^ (1 / 4 : ℝ) ≤ X := by
    calc X ^ (1 / 4 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one X
  have hcX : (c : ℝ) ≤ X := by
    have : 3 * L ^ (k + 3) ≤ C * L ^ (k + 3) := mul_le_mul_of_nonneg_right hC3 hP0
    linarith
  -- the size `Y`
  set Y : ℕ := ⌊2 ^ (d + 1) * X⌋₊ + c with hYdef
  have hfl := Nat.floor_le (show (0 : ℝ) ≤ 2 ^ (d + 1) * X by positivity)
  have hX2 : X ≤ 2 ^ (d + 1) * X := le_mul_of_one_le_left hX0.le (one_le_pow₀ (by norm_num))
  have hYr : (Y : ℝ) ≤ 2 ^ (d + 2) * X := by
    rw [hYdef]; push_cast
    have : (2 : ℝ) ^ (d + 2) * X = 2 ^ (d + 1) * X + 2 ^ (d + 1) * X := by ring
    linarith
  have hY1n : 1 ≤ Y := by
    have : 1 ≤ ⌊2 ^ (d + 1) * X⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY1n
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog2' : 1 / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  have hlogY : Real.log Y ≤ Q * L := by
    have h1 : Real.log Y ≤ Real.log (2 ^ (d + 2) * X) := Real.log_le_log (by linarith) hYr
    rw [Real.log_mul (by positivity) hX0.ne', Real.log_pow] at h1
    have h2 : ((d + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((d + 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2
    have h3 : ((d : ℝ) + 2) * 1 ≤ ((d : ℝ) + 2) * L := mul_le_mul_of_nonneg_left hL1 (by linarith)
    push_cast at h2 h1
    rw [← hLdef] at h1
    rw [hQdef]
    linarith
  have hK : (Nat.log 2 Y : ℝ) ≤ 2 * (Q * L) := by
    have hp := Nat.pow_log_le_self 2 (show Y ≠ 0 by omega)
    have hp' : (2 : ℝ) ^ (Nat.log 2 Y) ≤ Y := by exact_mod_cast hp
    have h1 := Real.log_le_log (by positivity) hp'
    rw [Real.log_pow] at h1
    have h2 : (Nat.log 2 Y : ℝ) * (1 / 2) ≤ (Nat.log 2 Y : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg _)
    linarith
  have hs1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.2 hX1
  have hsqrt : (Nat.sqrt Y : ℝ) ≤ 2 ^ (d + 2) * Real.sqrt X := by
    calc (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Y : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ Real.sqrt (2 ^ (d + 2) * X) := Real.sqrt_le_sqrt hYr
      _ = Real.sqrt (2 ^ (d + 2)) * Real.sqrt X := Real.sqrt_mul (by positivity) X
      _ ≤ 2 ^ (d + 2) * Real.sqrt X := by
          gcongr
          exact sqrt_le_self' _ (one_le_pow₀ (by norm_num))
  -- combine
  have hA := sumsq_Rc_le d w c X Y hYdef
  have hcast : (((2 * (W + c) + Nat.sqrt Y * Nat.log 2 Y : ℕ)) : ℝ) =
      2 * ((W : ℝ) + c) + (Nat.sqrt Y : ℝ) * (Nat.log 2 Y : ℝ) := by push_cast; ring
  rw [hcast] at hA
  set s := Real.sqrt X with hsdef
  set P := L ^ (k + 3) with hPdef
  have hcard : 2 * ((W : ℝ) + c) + (Nat.sqrt Y : ℝ) * (Nat.log 2 Y : ℝ) ≤
      6 * L ^ (k + 1) + 2 ^ (d + 2) * s * (2 * (Q * L)) := by
    have := mul_le_mul hsqrt hK (Nat.cast_nonneg _) (by positivity)
    linarith
  have hlY2 : Real.log Y ^ 2 ≤ (Q * L) ^ 2 := pow_le_pow_left₀ hlogY0 hlogY 2
  have hsum : ∑ m ∈ Jm d w c X ∪ Jd d X, Rc d w c X m ^ 2 ≤
      (6 * L ^ (k + 1) + 2 ^ (d + 2) * s * (2 * (Q * L))) * (Q * L) ^ 2 :=
    hA.trans (mul_le_mul hcard hlY2 (sq_nonneg _) (by positivity))
  have hQ23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hPs : P ≤ P * s := le_mul_of_one_le_right hP0 hs1
  have t1 : 6 * Q ^ 2 * P ≤ 6 * Q ^ 3 * P * s := by
    calc 6 * Q ^ 2 * P ≤ 6 * Q ^ 3 * P := by gcongr
      _ ≤ 6 * Q ^ 3 * (P * s) := by gcongr
      _ = 6 * Q ^ 3 * P * s := by ring
  have t2 : 2 ^ (d + 3) * Q ^ 3 * L ^ 3 * s ≤ 2 ^ (d + 3) * Q ^ 3 * P * s := by gcongr
  have hexp : (6 * L ^ (k + 1) + 2 ^ (d + 2) * s * (2 * (Q * L))) * (Q * L) ^ 2 =
      6 * Q ^ 2 * P + 2 ^ (d + 3) * Q ^ 3 * L ^ 3 * s := by
    rw [hPdef]; ring
  have hfin : 2 * ((d : ℝ) + 2) * ((6 * L ^ (k + 1) + 2 ^ (d + 2) * s * (2 * (Q * L))) *
      (Q * L) ^ 2) ≤ C * P * s := by
    rw [hexp, hCdef]
    have h0 : (0 : ℝ) ≤ 2 * ((d : ℝ) + 2) := by linarith
    calc 2 * ((d : ℝ) + 2) * (6 * Q ^ 2 * P + 2 ^ (d + 3) * Q ^ 3 * L ^ 3 * s)
        ≤ 2 * ((d : ℝ) + 2) * (6 * Q ^ 3 * P * s + 2 ^ (d + 3) * Q ^ 3 * P * s) := by
          gcongr
      _ = 2 * ((d : ℝ) + 2) * (6 + 2 ^ (d + 3)) * Q ^ 3 * P * s := by ring
  have hs : s = X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
  have hXs : C * P * s ≤ X ^ (3 / 4 : ℝ) := by
    have h1 : C * P * s ≤ X ^ (1 / 4 : ℝ) * s :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have h2 : X ^ (1 / 4 : ℝ) * s = X ^ (3 / 4 : ℝ) := by
      rw [hs, ← Real.rpow_add hX0]; norm_num
    linarith
  calc 2 * ((d : ℝ) + 2) * ∑ m ∈ Jm d w c X ∪ Jd d X, Rc d w c X m ^ 2
      ≤ 2 * ((d : ℝ) + 2) * ((6 * L ^ (k + 1) + 2 ^ (d + 2) * s * (2 * (Q * L))) *
          (Q * L) ^ 2) := mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ C * P * s := hfin
    _ ≤ X ^ (3 / 4 : ℝ) := hXs

/-- **R13.5b+c**: the named child `TileTransfer` holds for all `d, k`. -/
theorem tileTransfer (d k : ℕ) : Minor.TileTransfer d k := by
  filter_upwards [eventually_sumsq d k, eventually_ge_atTop (0 : ℝ)] with X hR hX0
  intro w b r hWL hb hr b₀ D₀ V M hV Mc hMc htr hM t
  exact tile_core d k w b r X hX0 b₀ D₀ V M hV Mc hMc htr hM (hR w b r hWL hb hr) t

end H4P.HL.E.R13.Tile
