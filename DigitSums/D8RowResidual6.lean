import Mathlib
import DigitSums.D8RowResidual5

/-!
# D8-RES4: Lemma `pvcc-lem:weyl` (a sum of reciprocals of distances)

Paper: D8 (`central_without_the_note.tex`, md5 `9f926721…`), Lemma `pvcc-lem:weyl` (line ~2172):
"Let `ϑ ∈ ℝ`, let `b, r` be integers with `r ≥ 1`, `(b, r) = 1` and `|ϑ - b/r| ≤ 2/r²`, and let
`K ≥ 1` and `Y ≥ 1`. Then `Σ_{k=1}^K min(Y, ‖ϑk‖^{-1}) ≪ KY/r + (K + r) log(r + 2)`, with an
absolute implied constant."

Proof (the paper's, organized by levels): on a block of `r` consecutive `k`, the points `ϑk`
with `⌊r‖ϑk‖⌋ = ℓ` and the same sign of `ϑk - round(ϑk)` are pairwise within `1/r` of each
other mod 1, so `b(k - k₀) mod r` lies in `{-2, …, 2} mod r` and, `k ↦ bk mod r` being injective on
the block, there are at most 5 of them (`card_cluster_le`); so at most 10 per level
(`card_level_le`). Summing `min(Y, r/ℓ)` over levels gives `10M + 10r(1 + log r)` per block
(`block_sum_le`, `M` a bound for the level-0 terms). For `r ≤ 4K` take `M = Y` and `⌊K/r⌋ + 1 ≤ 5K/r`
blocks; for `4K < r`, `‖ϑk‖ ≥ 1/(2r)` for `k ≤ K` (`dist_ge_of_small`), so `M = 2r`, one block.
The constant is `50`.

* `weylLemma : D8RowResidual5.WeylLemma` — PROVED (constant 50).
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual6

open Finset Real

/-- `‖x‖`, the distance from `x` to the nearest integer. -/
noncomputable def d0 (x : ℝ) : ℝ := |x - round x|

theorem d0_nonneg (x : ℝ) : 0 ≤ d0 x := abs_nonneg _

theorem d0_le_half (x : ℝ) : d0 x ≤ 1 / 2 := abs_sub_round x

theorem coprime_of_natAbs {b : ℤ} {r : ℕ} (h : b.natAbs.Coprime r) : IsCoprime (r : ℤ) b := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  show Nat.gcd (r : ℤ).natAbs b.natAbs = 1
  simpa [Nat.Coprime, Nat.gcd_comm] using h

/-- Two points of the block within `1/r` of each other mod 1: the residues `b(k - k₀) mod r` lie
in `{-2, …, 2} mod r`, so a cluster has at most 5 elements. -/
theorem card_cluster_le {ϑ : ℝ} {b : ℤ} {r : ℕ} (hr : 1 ≤ r) (hcop : IsCoprime (r : ℤ) b)
    (hγ : |ϑ - b / r| ≤ 2 / (r : ℝ) ^ 2) {k1 : ℕ} (S : Finset ℕ) (hS : S ⊆ Ico k1 (k1 + r))
    (hpair : ∀ k ∈ S, ∀ k' ∈ S, ∃ z : ℤ, |ϑ * k - ϑ * k' - z| < 1 / r) : S.card ≤ 5 := by
  rcases S.eq_empty_or_nonempty with h | ⟨k0, hk0⟩
  · simp [h]
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  set φ : ℕ → ℤ := fun k => (b * ((k : ℤ) - k0)) % (r : ℤ) with hφ
  have hblock : ∀ k ∈ S, ∀ k' ∈ S, |(k : ℤ) - k'| < r := by
    intro k hk k' hk'
    have h1 := mem_Ico.1 (hS hk)
    have h2 := mem_Ico.1 (hS hk')
    rw [abs_lt]; constructor <;> omega
  have hmaps : ∀ k ∈ S, φ k ∈ (Icc (-2 : ℤ) 2).image (fun j => j % (r : ℤ)) := by
    intro k hk
    obtain ⟨z, hz⟩ := hpair k hk k0 hk0
    set n : ℤ := b * ((k : ℤ) - k0) with hn
    have hkk : |((k : ℝ) - k0)| ≤ (r : ℝ) - 1 := by
      have h := hblock k hk k0 hk0
      have : |(k : ℤ) - k0| ≤ (r : ℤ) - 1 := by omega
      have : ((|(k : ℤ) - k0| : ℤ) : ℝ) ≤ (((r : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    have e : (n : ℝ) / r - z = (ϑ * k - ϑ * k0 - z) - (ϑ - b / r) * ((k : ℝ) - k0) := by
      rw [hn]; push_cast; field_simp; ring
    have h1 : |(n : ℝ) / r - z| < 3 / r := by
      rw [e]
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_mul]
      have h2 : |ϑ - b / r| * |((k : ℝ) - k0)| ≤ 2 / (r : ℝ) ^ 2 * ((r : ℝ) - 1) :=
        mul_le_mul hγ hkk (abs_nonneg _) (by positivity)
      have h3 : 2 / (r : ℝ) ^ 2 * ((r : ℝ) - 1) ≤ 2 / r := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hrr]; nlinarith
      have : 3 / (r : ℝ) = 1 / r + 2 / r := by ring
      linarith
    have h4 : |((n - r * z : ℤ) : ℝ)| < 3 := by
      have : ((n - r * z : ℤ) : ℝ) = r * ((n : ℝ) / r - z) := by push_cast; field_simp
      rw [this, abs_mul, abs_of_pos hrr]
      calc (r : ℝ) * |(n : ℝ) / r - z| < r * (3 / r) := mul_lt_mul_of_pos_left h1 hrr
        _ = 3 := by field_simp
    have h5 : |n - r * z| < 3 := by exact_mod_cast h4
    rw [mem_image]
    refine ⟨n - r * z, ?_, ?_⟩
    · rw [mem_Icc]; constructor <;> [skip; skip] <;> (rw [abs_lt] at h5; omega)
    · show (n - r * z) % (r : ℤ) = n % r
      rw [show n - r * z = n + r * (-z) by ring, Int.add_mul_emod_self_left]
  have hinj : Set.InjOn φ S := by
    intro k hk k' hk' hkk
    have hmod : Int.ModEq r (b * ((k : ℤ) - k0)) (b * ((k' : ℤ) - k0)) := hkk
    have hd := hmod.dvd
    rw [show b * ((k' : ℤ) - k0) - b * ((k : ℤ) - k0) = b * ((k' : ℤ) - k) by ring] at hd
    have hd' := hcop.dvd_of_dvd_mul_left hd
    have := Int.eq_zero_of_abs_lt_dvd hd' (hblock k' hk' k hk)
    omega
  calc S.card = (S.image φ).card := (card_image_of_injOn hinj).symm
    _ ≤ ((Icc (-2 : ℤ) 2).image (fun j => j % (r : ℤ))).card := by
        apply card_le_card
        intro y hy
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
        exact hmaps k hk
    _ ≤ (Icc (-2 : ℤ) 2).card := card_image_le
    _ = 5 := by simp

/-- The level of `k`: `⌊r‖ϑk‖⌋`. -/
noncomputable def lev (ϑ : ℝ) (r k : ℕ) : ℕ := ⌊(r : ℝ) * d0 (ϑ * k)⌋₊

/-- **At most 10 points of a block on each level.** -/
theorem card_level_le {ϑ : ℝ} {b : ℤ} {r : ℕ} (hr : 1 ≤ r) (hcop : IsCoprime (r : ℤ) b)
    (hγ : |ϑ - b / r| ≤ 2 / (r : ℝ) ^ 2) {k1 : ℕ} (S : Finset ℕ) (hS : S ⊆ Ico k1 (k1 + r))
    (ℓ : ℕ) : (S.filter (fun k => lev ϑ r k = ℓ)).card ≤ 10 := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  set T := S.filter (fun k => lev ϑ r k = ℓ) with hT
  have hTS : T ⊆ Ico k1 (k1 + r) := (filter_subset _ _).trans hS
  have hlev : ∀ k ∈ T, (ℓ : ℝ) ≤ r * d0 (ϑ * k) ∧ (r : ℝ) * d0 (ϑ * k) < ℓ + 1 := by
    intro k hk
    have h := (mem_filter.1 hk).2
    unfold lev at h
    exact (Nat.floor_eq_iff (by have := d0_nonneg (ϑ * k); positivity)).1 h
  have hpos : (T.filter (fun k : ℕ => 0 ≤ ϑ * k - round (ϑ * k))).card ≤ 5 := by
    refine card_cluster_le hr hcop hγ _ ((filter_subset _ _).trans hTS) ?_
    intro k hk k' hk'
    rw [mem_filter] at hk hk'
    refine ⟨round (ϑ * k) - round (ϑ * k'), ?_⟩
    have a1 := hlev k hk.1
    have a2 := hlev k' hk'.1
    unfold d0 at a1 a2
    rw [abs_of_nonneg hk.2] at a1
    rw [abs_of_nonneg hk'.2] at a2
    have : |(ϑ * k - round (ϑ * k)) - (ϑ * k' - round (ϑ * k'))| < 1 / r := by
      have hx : |(r : ℝ) * ((ϑ * k - round (ϑ * k)) - (ϑ * k' - round (ϑ * k')))| < 1 :=
        abs_lt.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hrr] at hx
      rw [lt_div_iff₀ hrr, mul_comm]; exact hx
    push_cast; convert this using 2; ring
  have hneg : (T.filter (fun k : ℕ => ¬ 0 ≤ ϑ * k - round (ϑ * k))).card ≤ 5 := by
    refine card_cluster_le hr hcop hγ _ ((filter_subset _ _).trans hTS) ?_
    intro k hk k' hk'
    rw [mem_filter] at hk hk'
    refine ⟨round (ϑ * k) - round (ϑ * k'), ?_⟩
    have a1 := hlev k hk.1
    have a2 := hlev k' hk'.1
    unfold d0 at a1 a2
    rw [abs_of_neg (lt_of_not_ge hk.2)] at a1
    rw [abs_of_neg (lt_of_not_ge hk'.2)] at a2
    have : |(ϑ * k - round (ϑ * k)) - (ϑ * k' - round (ϑ * k'))| < 1 / r := by
      have hx : |(r : ℝ) * ((ϑ * k - round (ϑ * k)) - (ϑ * k' - round (ϑ * k')))| < 1 :=
        abs_lt.2 ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos hrr] at hx
      rw [lt_div_iff₀ hrr, mul_comm]; exact hx
    push_cast; convert this using 2; ring
  have := card_filter_add_card_filter_not (s := T) (fun k : ℕ => 0 ≤ ϑ * k - round (ϑ * k))
  omega

/-- `min(Y, ‖ϑk‖^{-1})`, with the value `Y` when `‖ϑk‖ = 0` (the paper's convention). -/
noncomputable def fW (ϑ Y : ℝ) (k : ℕ) : ℝ :=
  if |ϑ * k - round (ϑ * k)| = 0 then Y else min Y (|ϑ * k - round (ϑ * k)|)⁻¹

theorem fW_nonneg {ϑ Y : ℝ} (hY : 0 ≤ Y) (k : ℕ) : 0 ≤ fW ϑ Y k := by
  unfold fW; split_ifs
  · exact hY
  · exact le_min hY (inv_nonneg.2 (abs_nonneg _))

theorem fW_le_Y (ϑ Y : ℝ) (k : ℕ) : fW ϑ Y k ≤ Y := by
  unfold fW; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem fW_le_inv {ϑ Y : ℝ} {k : ℕ} (h : |ϑ * k - round (ϑ * k)| ≠ 0) :
    fW ϑ Y k ≤ (|ϑ * k - round (ϑ * k)|)⁻¹ := by
  unfold fW; rw [if_neg h]; exact min_le_right _ _

/-- `Σ_{i<n} 1/(i+1) ≤ 1 + log n`. -/
theorem harm_le (n : ℕ) : ∑ i ∈ range n, (1 : ℝ) / (i + 1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  unfold harmonic at h
  push_cast at h
  simpa [one_div] using h

/-- **One block.** For `S` inside a block of `r` consecutive integers and `M` a bound for the
level-0 terms, `Σ_{k∈S} min(Y, ‖ϑk‖^{-1}) ≤ 10M + 10r(1 + log r)`. -/
theorem block_sum_le {ϑ Y : ℝ} {b : ℤ} {r : ℕ} (hr : 1 ≤ r) (hcop : IsCoprime (r : ℤ) b)
    (hγ : |ϑ - b / r| ≤ 2 / (r : ℝ) ^ 2) (_hY : 0 ≤ Y) {k1 : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Ico k1 (k1 + r)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ k ∈ S, lev ϑ r k = 0 → fW ϑ Y k ≤ M) :
    ∑ k ∈ S, fW ϑ Y k ≤ 10 * M + 10 * r * (1 + Real.log r) := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hmaps : ∀ k ∈ S, lev ϑ r k ∈ range (r + 1) := by
    intro k _
    rw [mem_range]
    have h1 : (r : ℝ) * d0 (ϑ * k) ≤ r := by
      have := d0_le_half (ϑ * k); nlinarith [d0_nonneg (ϑ * k)]
    have : lev ϑ r k ≤ r := by
      unfold lev; exact Nat.floor_le_of_le (by simpa using h1)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps, sum_range_succ']
  -- level 0
  have h0 : ∑ k ∈ S.filter (fun k => lev ϑ r k = 0), fW ϑ Y k ≤ 10 * M := by
    calc _ ≤ ∑ _k ∈ S.filter (fun k => lev ϑ r k = 0), M :=
          sum_le_sum (fun k hk => hM k (mem_filter.1 hk).1 (mem_filter.1 hk).2)
      _ = (S.filter (fun k => lev ϑ r k = 0)).card * M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 10 * M := by
          have := card_level_le hr hcop hγ S hS 0
          have : ((S.filter (fun k => lev ϑ r k = 0)).card : ℝ) ≤ 10 := by exact_mod_cast this
          nlinarith
  -- level `ℓ + 1`
  have hl : ∀ ℓ ∈ range r, ∑ k ∈ S.filter (fun k => lev ϑ r k = ℓ + 1), fW ϑ Y k ≤
      10 * r * (1 / (ℓ + 1)) := by
    intro ℓ _
    have hterm : ∀ k ∈ S.filter (fun k => lev ϑ r k = ℓ + 1), fW ϑ Y k ≤ r / (ℓ + 1) := by
      intro k hk
      have h := (mem_filter.1 hk).2
      unfold lev at h
      have h' := ((Nat.floor_eq_iff (by have := d0_nonneg (ϑ * k); positivity)).1 h).1
      push_cast at h'
      have hd : ((ℓ : ℝ) + 1) / r ≤ |ϑ * k - round (ϑ * k)| := by
        rw [div_le_iff₀ hrr]; unfold d0 at h'; linarith
      have hdpos : 0 < ((ℓ : ℝ) + 1) / r := by positivity
      refine (fW_le_inv (ne_of_gt (lt_of_lt_of_le hdpos hd))).trans ?_
      rw [show (r : ℝ) / (ℓ + 1) = (((ℓ : ℝ) + 1) / r)⁻¹ by rw [inv_div]]
      exact inv_anti₀ hdpos hd
    calc _ ≤ ∑ _k ∈ S.filter (fun k => lev ϑ r k = ℓ + 1), (r : ℝ) / (ℓ + 1) := sum_le_sum hterm
      _ = (S.filter (fun k => lev ϑ r k = ℓ + 1)).card * ((r : ℝ) / (ℓ + 1)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 10 * ((r : ℝ) / (ℓ + 1)) := by
          have := card_level_le hr hcop hγ S hS (ℓ + 1)
          have : ((S.filter (fun k => lev ϑ r k = ℓ + 1)).card : ℝ) ≤ 10 := by exact_mod_cast this
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 10 * r * (1 / (ℓ + 1)) := by ring
  have hsum := sum_le_sum hl
  rw [← mul_sum] at hsum
  have hh := harm_le r
  have : 10 * (r : ℝ) * ∑ i ∈ range r, 1 / ((i : ℝ) + 1) ≤ 10 * r * (1 + Real.log r) :=
    mul_le_mul_of_nonneg_left hh (by positivity)
  linarith

/-- Splitting `[a, a + Qr)` into `Q` blocks of length `r`. -/
theorem sum_blocks (f : ℕ → ℝ) (a r : ℕ) : ∀ Q : ℕ,
    ∑ k ∈ Ico a (a + Q * r), f k = ∑ q ∈ range Q, ∑ k ∈ Ico (a + q * r) (a + q * r + r), f k := by
  intro Q
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [sum_range_succ, ← ih, show a + (Q + 1) * r = a + Q * r + r by ring,
      sum_Ico_consecutive _ (by omega) (by omega)]

/-- For `k ≤ K < r/4`: `‖ϑk‖ ≥ 1/(2r)`. -/
theorem dist_ge_of_small {ϑ : ℝ} {b : ℤ} {r K k : ℕ} (hr : 1 ≤ r) (hcop : IsCoprime (r : ℤ) b)
    (hγ : |ϑ - b / r| ≤ 2 / (r : ℝ) ^ 2) (hK : 4 * K < r) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    1 / (2 * (r : ℝ)) ≤ |ϑ * k - round (ϑ * k)| := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  set z := round (ϑ * k)
  -- `r ∤ bk`
  have hnd : b * k - r * z ≠ 0 := by
    intro h
    have hd : (r : ℤ) ∣ b * k := ⟨z, by linarith⟩
    have := Int.eq_zero_of_abs_lt_dvd (hcop.dvd_of_dvd_mul_left hd)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (show k < r by omega))
    omega
  have h1 : (1 : ℝ) ≤ |((b * k - r * z : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |b * k - r * z| := Int.one_le_abs hnd
    exact_mod_cast this
  have h2 : 1 / (r : ℝ) ≤ |(b : ℝ) / r * k - z| := by
    have : ((b * k - r * z : ℤ) : ℝ) = r * ((b : ℝ) / r * k - z) := by push_cast; field_simp
    rw [this, abs_mul, abs_of_pos hrr] at h1
    rw [div_le_iff₀ hrr]; linarith
  have hkr : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hKr : 4 * (K : ℝ) < r := by exact_mod_cast hK
  have h3 : |(ϑ - b / r) * k| ≤ 1 / (2 * r) := by
    rw [abs_mul, Nat.abs_cast]
    calc |ϑ - b / r| * k ≤ 2 / (r : ℝ) ^ 2 * K :=
          mul_le_mul hγ hkr (Nat.cast_nonneg _) (by positivity)
      _ ≤ 1 / (2 * r) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have e : ϑ * k - z = ((b : ℝ) / r * k - z) + (ϑ - b / r) * k := by ring
  rw [e]
  have := abs_sub_abs_le_abs_sub ((b : ℝ) / r * k - z) (-((ϑ - b / r) * k))
  rw [sub_neg_eq_add, abs_neg] at this
  have : 1 / (r : ℝ) - 1 / (2 * r) = 1 / (2 * r) := by field_simp; ring
  linarith

theorem one_le_log_r2 {r : ℕ} (hr : 1 ≤ r) : 1 ≤ Real.log ((r : ℝ) + 2) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by
    have := Real.exp_one_lt_d9; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith)

/-- **Lemma `pvcc-lem:weyl`, PROVED** (constant `50`), with the paper's convention that a term
with `‖ϑk‖ = 0` is `Y` (`fW`). -/
theorem weylLemma_full (ϑ : ℝ) (b : ℤ) (r K : ℕ) (Y : ℝ) (hr : 1 ≤ r)
    (hcop' : b.natAbs.Coprime r) (hγ : |ϑ - (b : ℝ) / r| ≤ 2 / (r : ℝ) ^ 2) (hK : 1 ≤ K)
    (hY : 1 ≤ Y) :
    ∑ k ∈ Icc 1 K, fW ϑ Y k ≤ 50 * (K * Y / r + (K + r) * Real.log (r + 2)) := by
  have hcop := coprime_of_natAbs hcop'
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hY0 : 0 ≤ Y := by linarith
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hl1 := one_le_log_r2 hr
  have hlr : Real.log r ≤ Real.log ((r : ℝ) + 2) := Real.log_le_log hrr (by linarith)
  have hlr0 : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
  have hfn : ∀ k, 0 ≤ fW ϑ Y k := fW_nonneg hY0
  by_cases hcase : r ≤ 4 * K
  · -- many blocks, `M = Y`
    set Q := K / r + 1 with hQ
    have hsub : Icc 1 K ⊆ Ico 1 (1 + Q * r) := by
      intro k hk
      rw [mem_Icc] at hk; rw [mem_Ico]
      have := Nat.lt_div_mul_add (a := K) (b := r) (by omega)
      constructor <;> [omega; nlinarith]
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hfn k)
    rw [sum_blocks] at h1
    have h2 : ∀ q ∈ range Q, ∑ k ∈ Ico (1 + q * r) (1 + q * r + r), fW ϑ Y k ≤
        10 * Y + 10 * r * (1 + Real.log r) :=
      fun q _ => block_sum_le hr hcop hγ hY0 _ subset_rfl Y hY0 (fun k _ _ => fW_le_Y _ _ _)
    have h3 := (sum_le_sum h2)
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    have hQr : (Q : ℝ) ≤ K / r + 1 := by
      rw [hQ]; push_cast
      have := Nat.cast_div_le (α := ℝ) (m := K) (n := r)
      linarith
    have hQ5 : (Q : ℝ) ≤ 5 * K / r := by
      have : (r : ℝ) ≤ 4 * K := by exact_mod_cast hcase
      have : (1 : ℝ) ≤ 4 * K / r := by rw [le_div_iff₀ hrr]; linarith
      have : (K : ℝ) / r + 1 ≤ 5 * K / r := by
        rw [show 5 * (K : ℝ) / r = K / r + 4 * K / r by ring]; linarith
      linarith
    have hA : (Q : ℝ) * (10 * Y) ≤ 50 * (K * Y / r) := by
      calc (Q : ℝ) * (10 * Y) ≤ 5 * K / r * (10 * Y) := mul_le_mul_of_nonneg_right hQ5 (by positivity)
        _ = 50 * (K * Y / r) := by ring
    have hB : (Q : ℝ) * (10 * r * (1 + Real.log r)) ≤ 20 * ((K + r) * Real.log (r + 2)) := by
      calc (Q : ℝ) * (10 * r * (1 + Real.log r)) ≤ ((K : ℝ) / r + 1) * (10 * r * (1 + Real.log r)) :=
            mul_le_mul_of_nonneg_right hQr (by positivity)
        _ = 10 * ((K : ℝ) + r) * (1 + Real.log r) := by field_simp
        _ ≤ 10 * ((K : ℝ) + r) * (2 * Real.log (r + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 20 * ((K + r) * Real.log (r + 2)) := by ring
    have hKY : 0 ≤ (K : ℝ) * Y / r := by positivity
    have hlg : 0 ≤ ((K : ℝ) + r) * Real.log (r + 2) := by positivity
    nlinarith
  · -- one block, `M = 2r`
    push Not at hcase
    have hsub : Icc 1 K ⊆ Ico 1 (1 + r) := by
      intro k hk; rw [mem_Icc] at hk; rw [mem_Ico]; omega
    have hM : ∀ k ∈ Icc 1 K, lev ϑ r k = 0 → fW ϑ Y k ≤ 2 * r := by
      intro k hk _
      rw [mem_Icc] at hk
      have hd := dist_ge_of_small hr hcop hγ hcase hk.1 hk.2
      have : (0 : ℝ) < 1 / (2 * r) := div_pos one_pos (by linarith)
      refine (fW_le_inv (ne_of_gt (lt_of_lt_of_le this hd))).trans ?_
      calc (|ϑ * k - round (ϑ * k)|)⁻¹ ≤ (1 / (2 * (r : ℝ)))⁻¹ := inv_anti₀ this hd
        _ = 2 * r := by rw [one_div, inv_inv]
    have h := block_sum_le hr hcop hγ hY0 (Icc 1 K) hsub (2 * r) (by positivity) hM
    have hKY : 0 ≤ (K : ℝ) * Y / r := by positivity
    have : 10 * (2 * (r : ℝ)) + 10 * r * (1 + Real.log r) ≤ 40 * (r * Real.log (r + 2)) := by
      nlinarith
    have : (r : ℝ) * Real.log (r + 2) ≤ ((K : ℝ) + r) * Real.log (r + 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

/-- **Lemma `pvcc-lem:weyl`** in the form `D8RowResidual5.WeylLemma` (Lean's `0⁻¹ = 0`). -/
theorem weylLemma : D8RowResidual5.WeylLemma := by
  refine ⟨50, fun ϑ b r K Y hr hcop hγ hK hY => ?_⟩
  refine le_trans (sum_le_sum (fun k _ => ?_)) (weylLemma_full ϑ b r K Y hr hcop hγ hK hY)
  unfold fW; split_ifs with h
  · exact min_le_left _ _
  · exact le_rfl

end DigitSums.D8RowResidual6

#print axioms DigitSums.D8RowResidual6.card_cluster_le
#print axioms DigitSums.D8RowResidual6.card_level_le
#print axioms DigitSums.D8RowResidual6.block_sum_le
#print axioms DigitSums.D8RowResidual6.weylLemma_full
#print axioms DigitSums.D8RowResidual6.weylLemma
