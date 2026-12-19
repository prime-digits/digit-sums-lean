import Mathlib
import DigitSums.H1.MiddleBlock
import DigitSums.H1.V36aItem2_MiddleBlock

/-!
# Paper 1 v4.3, `lem:midblock-dft`, parts (a) and (b)

Objects are those of `DigitSums.H1.MiddleBlock` (used by part (c),
`DigitSums.H1.V36aItem2.middle_block_low_height_vanishing`):

* `coef P F h = P⁻¹ ∑_{n<P} F n e(-hn/P)` — the DFT on `ℤ/Pℤ`;
* `ghat D G r = D⁻¹ ∑_{u<D} G u e(-ru/D)` — `Ĝ(r)` on `ℤ/Dℤ`;
* `dir B P k = B⁻¹ ∑_{v<B} e(-kv/P)` — the normalized geometric sum.

New here: `Fmid b k₀ k₂ G n = G(⌊n/b^{k₀}⌋ mod b^{k₂})`, and
`phi Q t = |sin(πQt)| / (Q |sin(πt)|)` (value `1` where `sin(πt) = 0`, i.e. at integers).
`blockFn_eq_Fmid` shows that the digit-block function `blockFn b j₁ m Ψ` of part (c) is
`Fmid b j₁ m (Ψ ∘ digitsF b m)`, and `midblock_dft_c_lift` / `midblock_dft_c_blockFn` restate
part (c) on `ℤ/b^Lℤ`, `L = k₀ + k₂ + k₃`, the modulus used in (a), (b).

Neither (a) nor (b) needs the mean-zero hypothesis `Ĝ(0) = 0`, nor `k₀, k₂, k₃ ≥ 1`;
`b ≥ 1` suffices, and (b) holds for `p ∈ (1, 2]`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.MidblockDFT

open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.MiddleBlock

/-- `F_mid(n) = G(⌊n / b^{k₀}⌋ mod b^{k₂})`. -/
def Fmid (b k0 k2 : ℕ) (G : ℕ → ℂ) (n : ℕ) : ℂ := G (n / b ^ k0 % b ^ k2)

/-- `φ_Q(t) = |sin(πQt)| / (Q |sin(πt)|)`, with value `1` when `sin(πt) = 0`. -/
def phi (Q : ℕ) (t : ℝ) : ℝ :=
  if Real.sin (Real.pi * t) = 0 then 1
  else |Real.sin (Real.pi * (Q : ℝ) * t)| / ((Q : ℝ) * |Real.sin (Real.pi * t)|)

lemma coef_lift (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (F : ℕ → ℂ)
    (hF : ∀ u v, v < B → F (B * u + v) = F v) (h : ℕ) :
    coef (B * D) F h = (if (D : ℤ) ∣ (-(h : ℤ)) then (1 : ℂ) else 0) *
      ((1 / (B : ℂ)) * ∑ v ∈ range B, F v * e (-((h : ℝ) * v / ((B * D : ℕ) : ℝ)))) := by
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  unfold coef
  rw [sum_range_mul_split]
  have hrow : ∀ u ∈ range D, ∑ v ∈ range B, F (B * u + v) *
        e (-((h : ℝ) * ((B * u + v : ℕ) : ℝ) / ((B * D : ℕ) : ℝ)))
      = e ((u : ℝ) * ((-(h : ℤ) : ℤ) : ℝ) / D) *
        ∑ v ∈ range B, F v * e (-((h : ℝ) * v / ((B * D : ℕ) : ℝ))) := by
    intro u _
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun v hv => ?_)
    rw [hF u v (mem_range.1 hv), mul_left_comm, ← e_add']
    congr 2
    push_cast
    field_simp
    ring
  rw [sum_congr rfl hrow, ← Finset.sum_mul, orth D hD]
  split_ifs with hd
  · push_cast; field_simp
  · simp

lemma coef_lift_zero (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (F : ℕ → ℂ)
    (hF : ∀ u v, v < B → F (B * u + v) = F v) (h : ℕ) (hh : ¬ D ∣ h) :
    coef (B * D) F h = 0 := by
  rw [coef_lift B D hB hD F hF h]
  split_ifs with h1
  · exfalso
    apply hh
    have : (D : ℤ) ∣ (h : ℤ) := (Int.dvd_neg).1 h1
    exact_mod_cast this
  · rw [zero_mul]

lemma coef_lift_dvd (B D : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (F : ℕ → ℂ)
    (hF : ∀ u v, v < B → F (B * u + v) = F v) (h' : ℕ) :
    coef (B * D) F (D * h') = coef B F h' := by
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  rw [coef_lift B D hB hD F hF]
  split_ifs with h1
  · rw [one_mul, coef]
    refine congrArg _ (sum_congr rfl (fun v _ => congrArg _ (congrArg e ?_)))
    push_cast
    field_simp
  · exact absurd ⟨-(h' : ℤ), by push_cast; ring⟩ h1

lemma Fmid_periodic (b k0 k2 : ℕ) (hb : 1 ≤ b) (G : ℕ → ℂ) (u v : ℕ) :
    Fmid b k0 k2 G (b ^ k0 * b ^ k2 * u + v) = Fmid b k0 k2 G v := by
  unfold Fmid
  have hpos : 0 < b ^ k0 := pow_pos (by omega) _
  congr 1
  rw [show b ^ k0 * b ^ k2 * u + v = v + b ^ k0 * (b ^ k2 * u) by ring,
    Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]

lemma Fmid_split (b k0 k2 : ℕ) (hb : 1 ≤ b) (G : ℕ → ℂ) (u v : ℕ) (hv : v < b ^ k0) :
    Fmid b k0 k2 G (b ^ k0 * u + v) = G (u % b ^ k2) := by
  unfold Fmid
  have hpos : 0 < b ^ k0 := pow_pos (by omega) _
  rw [add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hv, zero_add]

lemma ghat_mod (D : ℕ) (G : ℕ → ℂ) (k : ℕ) : ghat D (fun u => G (u % D)) k = ghat D G k := by
  unfold ghat
  refine congrArg _ (sum_congr rfl (fun u hu => ?_))
  show G (u % D) * _ = _
  rw [Nat.mod_eq_of_lt (mem_range.1 hu)]


lemma norm_e_sub_one_eq (y : ℝ) : ‖e y - 1‖ = 2 * |Real.sin (Real.pi * y)| := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  norm_num

lemma norm_dir_eq_phi (B P k : ℕ) (hB : 1 ≤ B) : ‖dir B P k‖ = phi B ((k : ℝ) / P) := by
  set x : ℝ := (k : ℝ) / P with hx
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set z := e (-x) with hz
  have hterm : ∀ v : ℕ, e (-((k : ℝ) * v / P)) = z ^ v := by
    intro v
    rw [hz, ← IntervalFourierAux.e_nat_mul]
    congr 1; rw [hx]; ring
  unfold dir
  simp_rw [hterm]
  have hz1 : ‖z - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
    rw [hz, norm_e_sub_one_eq, show Real.pi * -x = -(Real.pi * x) by ring, Real.sin_neg, abs_neg]
  unfold phi
  split_ifs with hs
  · have : z = 1 := by
      have : ‖z - 1‖ = 0 := by rw [hz1, hs]; simp
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    simp only [this, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    field_simp
  · have hzne : z ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at hz1
      have : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hs
      linarith
    rw [geom_sum_eq hzne, norm_mul, norm_div (z ^ B - 1), hz1]
    have hzB : z ^ B = e (-((B : ℝ) * x)) := by
      rw [hz, ← IntervalFourierAux.e_nat_mul]; congr 1; ring
    rw [hzB, norm_e_sub_one_eq, show Real.pi * -((B : ℝ) * x) = -(Real.pi * B * x) by ring,
      Real.sin_neg, abs_neg, norm_div, norm_one, Complex.norm_natCast]
    have : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hs
    field_simp

lemma coef_Fmid_eq (b k0 k2 k3 : ℕ) (hb : 1 ≤ b) (G : ℕ → ℂ) (q r : ℕ) :
    coef (b ^ (k0 + k2 + k3)) (Fmid b k0 k2 G) (b ^ k3 * (b ^ k2 * q + r))
      = ghat (b ^ k2) G r * dir (b ^ k0) (b ^ k0 * b ^ k2) (b ^ k2 * q + r) := by
  have hB : 1 ≤ b ^ k0 := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ b ^ k2 := Nat.one_le_pow _ _ (by omega)
  have hD3 : 1 ≤ b ^ k3 := Nat.one_le_pow _ _ (by omega)
  have hBD : 1 ≤ b ^ k0 * b ^ k2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [pow_add, pow_add, coef_lift_dvd (b ^ k0 * b ^ k2) (b ^ k3) hBD hD3 _
      (fun u v _ => Fmid_periodic b k0 k2 hb G u v),
    coef_factor (b ^ k0) (b ^ k2) hB hD _ (fun u => G (u % b ^ k2))
      (fun u v hv => Fmid_split b k0 k2 hb G u v hv), ghat_mod, ghat_periodic _ hD]

/-- **lem:midblock-dft (a).** `F̂_mid(h) = 0` unless `b^{k₃} ∣ h`; and for
`h = b^{k₃}(b^{k₂} q + r)`, `|F̂_mid(h)| = |Ĝ(r)| · φ_{b^{k₀}}((q + r/b^{k₂})/b^{k₀})`.
(The identity holds for all `q, r`; the paper's ranges `q < b^{k₀}`, `r < b^{k₂}` make the
representation of `h` unique.) -/
theorem midblock_dft_a (b k0 k2 k3 : ℕ) (hb : 1 ≤ b) (G : ℕ → ℂ) :
    (∀ h : ℕ, ¬ b ^ k3 ∣ h → coef (b ^ (k0 + k2 + k3)) (Fmid b k0 k2 G) h = 0) ∧
    (∀ q r : ℕ,
      ‖coef (b ^ (k0 + k2 + k3)) (Fmid b k0 k2 G) (b ^ k3 * (b ^ k2 * q + r))‖
        = ‖ghat (b ^ k2) G r‖ *
          phi (b ^ k0) (((q : ℝ) + (r : ℝ) / (b : ℝ) ^ k2) / (b : ℝ) ^ k0)) := by
  have hD3 : 1 ≤ b ^ k3 := Nat.one_le_pow _ _ (by omega)
  have hBD : 1 ≤ b ^ k0 * b ^ k2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨fun h hh => ?_, fun q r => ?_⟩
  · rw [pow_add, pow_add]
    exact coef_lift_zero (b ^ k0 * b ^ k2) (b ^ k3) hBD hD3 _
      (fun u v _ => Fmid_periodic b k0 k2 hb G u v) h hh
  · rw [coef_Fmid_eq b k0 k2 k3 hb G q r, norm_mul, norm_dir_eq_phi _ _ _ (Nat.one_le_pow _ _ (by omega))]
    congr 2
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    push_cast
    field_simp

/-- `(2m)^{-p}`, with value `0` at `m = 0`. -/
def wt (p : ℝ) (m : ℕ) : ℝ := (2 : ℝ) ^ (-p) * (1 / (m : ℝ) ^ p)

lemma wt_nonneg (p : ℝ) (m : ℕ) : 0 ≤ wt p m := by
  unfold wt; have := Real.rpow_nonneg (Nat.cast_nonneg m) p; positivity

lemma rpow_le_wt (p : ℝ) (hp : 0 < p) (a : ℝ) (ha : 0 ≤ a) (t : ℕ) (ht : 1 ≤ t)
    (hle : a ≤ 1 / (2 * (t : ℝ))) : a ^ p ≤ wt p t := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  calc a ^ p ≤ (1 / (2 * (t : ℝ))) ^ p := Real.rpow_le_rpow ha hle hp.le
    _ = wt p t := by
      unfold wt
      rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
        Real.mul_rpow (by norm_num) htr.le, Real.rpow_neg (by norm_num)]
      field_simp

lemma norm_dir_rpow_le (B D j h0 : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hj : j < B) (hh : h0 < D)
    (p : ℝ) (hp : 0 < p) :
    ‖dir B (B * D) (D * j + h0)‖ ^ p ≤ (if j = 0 then 1 else 0) + (if j = B - 1 then 1 else 0)
      + wt p j + wt p (B - 1 - j) := by
  set x : ℝ := ((D * j + h0 : ℕ) : ℝ) / ((B * D : ℕ) : ℝ) with hx
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set w : ℝ := (h0 : ℝ) / D with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by rw [hw, div_lt_one hDr]; exact_mod_cast hh
  have hBx : (B : ℝ) * x = j + w := by rw [hx, hw]; push_cast; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    have : (j : ℝ) + 1 ≤ B := by exact_mod_cast hj
    have : (B : ℝ) * x < B * 1 := by rw [hBx]; linarith
    exact lt_of_mul_lt_mul_left this hBr.le
  have hlb := dnint_neg_lb x hx0 hx1
  have hlbB : min ((j : ℝ) + w) (B - (j + w)) ≤ B * dnint (-x) := by
    have := mul_le_mul_of_nonneg_left hlb hBr.le
    rw [mul_min_of_nonneg _ _ hBr.le, mul_sub, mul_one, hBx] at this
    exact this
  have hs : -x = -(((D * j + h0 : ℕ) : ℝ) / ((B * D : ℕ) : ℝ)) := by rw [hx]
  have h1 := norm_dir_le_one B (B * D) (D * j + h0) hB
  have hn0 := norm_nonneg (dir B (B * D) (D * j + h0))
  have hp1 : ‖dir B (B * D) (D * j + h0)‖ ^ p ≤ 1 := Real.rpow_le_one hn0 h1 hp.le
  have hw0' := wt_nonneg p j
  have hw1' := wt_nonneg p (B - 1 - j)
  have hi0 : (0 : ℝ) ≤ (if j = 0 then 1 else 0) := by split_ifs <;> norm_num
  have hi1 : (0 : ℝ) ≤ (if j = B - 1 then 1 else 0) := by split_ifs <;> norm_num
  have geo : ∀ t : ℝ, 0 < t → t ≤ B * dnint (-x) →
      ‖dir B (B * D) (D * j + h0)‖ ≤ 1 / (2 * t) := by
    intro t ht htle
    have hd : dnint (-x) ≠ 0 := by
      intro h0'; rw [h0', mul_zero] at htle; linarith
    refine (norm_dir_le_geom B (B * D) (D * j + h0) hB (-x) hs hd).trans ?_
    apply one_div_le_one_div_of_le (by positivity); linarith
  rcases le_or_gt ((j : ℝ) + w) (B - (j + w)) with hc | hc
  · rw [min_eq_left hc] at hlbB
    by_cases hj0 : j = 0
    · have : (if j = 0 then (1 : ℝ) else 0) = 1 := by simp [hj0]
      linarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
      have h2 := geo j (by linarith) (by linarith)
      have := rpow_le_wt p hp _ hn0 j (Nat.one_le_iff_ne_zero.mpr hj0) h2
      linarith
  · rw [min_eq_right hc.le] at hlbB
    by_cases hjB : j = B - 1
    · have : (if j = B - 1 then (1 : ℝ) else 0) = 1 := by simp [hjB]
      linarith
    · have hk : (1 : ℝ) ≤ ((B - 1 - j : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ B - 1 - j by omega)
      have hcast : ((B - 1 - j : ℕ) : ℝ) + j + 1 = B := by
        exact_mod_cast (show B - 1 - j + j + 1 = B by omega)
      have h2 := geo ((B - 1 - j : ℕ) : ℝ) (by linarith) (by linarith)
      have := rpow_le_wt p hp _ hn0 (B - 1 - j) (by omega) h2
      linarith

/-- `C_p = 2 + 2^{1-p} ζ(p)`, with `ζ(p) = ∑_{m ≥ 1} m^{-p}` written as a `tsum` over `ℕ`. -/
def Cp (p : ℝ) : ℝ := 2 + (2 : ℝ) ^ (1 - p) * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ p

lemma sum_wt_le (p : ℝ) (hp : 1 < p) (B : ℕ) :
    ∑ j ∈ range B, wt p j ≤ (2 : ℝ) ^ (-p) * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ p := by
  have hsum : Summable (fun m : ℕ => 1 / (m : ℝ) ^ p) := Real.summable_one_div_nat_rpow.mpr hp
  have hwt : Summable (wt p) := hsum.mul_left _
  calc ∑ j ∈ range B, wt p j ≤ ∑' m, wt p m :=
        hwt.sum_le_tsum _ (fun i _ => wt_nonneg p i)
    _ = (2 : ℝ) ^ (-p) * ∑' m : ℕ, 1 / (m : ℝ) ^ p := by unfold wt; exact tsum_mul_left
    _ = _ := by
        rw [hsum.tsum_eq_zero_add]
        push_cast
        rw [Real.zero_rpow (by linarith), div_zero, zero_add]

lemma sum_dir_rpow_le (B D h0 : ℕ) (hB : 1 ≤ B) (hD : 1 ≤ D) (hh : h0 < D) (p : ℝ) (hp : 1 < p) :
    ∑ j ∈ range B, ‖dir B (B * D) (D * j + h0)‖ ^ p ≤ Cp p := by
  have h1 : ∑ j ∈ range B, ‖dir B (B * D) (D * j + h0)‖ ^ p
      ≤ ∑ j ∈ range B, ((if j = 0 then (1 : ℝ) else 0) + (if j = B - 1 then 1 else 0)
          + wt p j + wt p (B - 1 - j)) :=
    sum_le_sum (fun j hj => norm_dir_rpow_le B D j h0 hB hD (mem_range.1 hj) hh p (by linarith))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, Finset.sum_range_reflect (wt p) B,
    Finset.sum_ite_eq' (range B) 0 (fun _ => (1 : ℝ)), Finset.sum_ite_eq' (range B) (B - 1) (fun _ => (1 : ℝ)),
    ite_eq_left (mem_range.2 (by omega)), ite_eq_left (mem_range.2 (by omega))] at h1
  have h2 := sum_wt_le p hp B
  have h3 : (2 : ℝ) ^ (1 - p) = 2 * (2 : ℝ) ^ (-p) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  unfold Cp
  rw [h3]
  linarith

lemma sum_freq_reindex (b k0 k2 k3 : ℕ) (hb : 1 ≤ b) (φ : ℕ → ℝ)
    (hφ : ∀ h, ¬ b ^ k3 ∣ h → φ h = 0) :
    ∑ h ∈ range (b ^ (k0 + k2 + k3)), φ h
      = ∑ q ∈ range (b ^ k0), ∑ r ∈ range (b ^ k2), φ (b ^ k3 * (b ^ k2 * q + r)) := by
  rw [show b ^ (k0 + k2 + k3) = b ^ k3 * (b ^ k2 * b ^ k0) by rw [pow_add, pow_add]; ring,
    sum_range_mul_split, sum_range_mul_split]
  refine sum_congr rfl (fun q _ => sum_congr rfl (fun r _ => ?_))
  rw [Finset.sum_eq_single 0]
  · rw [add_zero]
  · intro v hv hv0
    apply hφ
    intro hd
    have hv' := mem_range.1 hv
    have : b ^ k3 ∣ v := (Nat.dvd_add_right (dvd_mul_right _ _)).1 hd
    have := Nat.le_of_dvd (by omega) this
    omega
  · intro h; exact absurd (mem_range.2 (Nat.one_le_pow _ _ (by omega))) h

lemma lp_reduce (b k0 k2 k3 : ℕ) (hb : 1 ≤ b) (G : ℕ → ℂ) (p : ℝ) (hp : 1 < p) :
    ∑ h ∈ range (b ^ (k0 + k2 + k3)), ‖coef (b ^ (k0 + k2 + k3)) (Fmid b k0 k2 G) h‖ ^ p
      ≤ Cp p * ∑ r ∈ range (b ^ k2), ‖ghat (b ^ k2) G r‖ ^ p := by
  have hB : 1 ≤ b ^ k0 := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ b ^ k2 := Nat.one_le_pow _ _ (by omega)
  rw [sum_freq_reindex b k0 k2 k3 hb _ (fun h hh => by
    rw [(midblock_dft_a b k0 k2 k3 hb G).1 h hh, norm_zero, Real.zero_rpow (by linarith)])]
  have hm : ∀ (y z : ℂ), ‖y * z‖ ^ p = ‖y‖ ^ p * ‖z‖ ^ p := fun y z => by
    rw [norm_mul, Real.mul_rpow (norm_nonneg y) (norm_nonneg z)]
  simp_rw [coef_Fmid_eq b k0 k2 k3 hb G, hm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_le_sum (fun r hr => ?_)
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (sum_dir_rpow_le (b ^ k0) (b ^ k2) r hB hD (mem_range.1 hr) p hp)
    (Real.rpow_nonneg (norm_nonneg (ghat (b ^ k2) G r)) _)

lemma ghat_lp_le (D : ℕ) (hD : 1 ≤ D) (G : ℕ → ℂ) (hG : ∀ u, u < D → ‖G u‖ ≤ 1)
    (p : ℝ) (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (∑ r ∈ range D, ‖ghat D G r‖ ^ p) ^ (1 / p) ≤ (D : ℝ) ^ (1 / p - 1 / 2) := by
  have hp0 : 0 < p := by linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hS2 : ∑ k ∈ range D, ‖ghat D G k‖ ^ 2 ≤ 1 := by
    rw [parseval_range D hD G]
    have : ∑ u ∈ range D, ‖G u‖ ^ 2 ≤ D := by
      calc ∑ u ∈ range D, ‖G u‖ ^ 2 ≤ ∑ u ∈ range D, (1 : ℝ) := sum_le_sum (fun u hu => by
              have := hG u (mem_range.1 hu); have := norm_nonneg (G u); nlinarith)
        _ = D := by simp
    rw [div_mul_eq_mul_div, one_mul, div_le_one hDr]; exact this
  set S := ∑ r ∈ range D, ‖ghat D G r‖ ^ p with hS
  have hS0 : 0 ≤ S := sum_nonneg (fun r _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hq : 1 ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
  have hH := Real.rpow_sum_le_const_mul_sum_rpow (range D) (fun r => ‖ghat D G r‖ ^ p) hq
  have habs : ∀ r, |‖ghat D G r‖ ^ p| = ‖ghat D G r‖ ^ p :=
    fun r => abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
  have hsq : ∀ r, (‖ghat D G r‖ ^ p) ^ (2 / p) = ‖ghat D G r‖ ^ 2 := by
    intro r
    rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne']
    exact Real.rpow_two _
  simp only [habs, hsq, card_range] at hH
  rw [← hS] at hH
  have h1 : S ^ (2 / p) ≤ (D : ℝ) ^ (2 / p - 1) := by
    calc S ^ (2 / p) ≤ (D : ℝ) ^ (2 / p - 1) * ∑ k ∈ range D, ‖ghat D G k‖ ^ 2 := hH
      _ ≤ (D : ℝ) ^ (2 / p - 1) * 1 :=
          mul_le_mul_of_nonneg_left hS2 (Real.rpow_nonneg hDr.le _)
      _ = _ := mul_one _
  calc S ^ (1 / p) = (S ^ (2 / p)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hS0]; congr 1; field_simp
    _ ≤ ((D : ℝ) ^ (2 / p - 1)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) h1 (by norm_num)
    _ = (D : ℝ) ^ (1 / p - 1 / 2) := by
        rw [← Real.rpow_mul hDr.le]; congr 1; ring

/-- **lem:midblock-dft (b).** With `C_p = 2 + 2^{1-p} ζ(p)`, `ζ(p) = ∑_{m ≥ 1} m^{-p}`:
`‖F̂_mid‖_p ≤ C_p^{1/p} ‖Ĝ‖_p ≤ C_p^{1/p} b^{(1/p - 1/2) k₂}`, `ℓ^p` norms over all
frequencies of `ℤ/b^Lℤ` resp. `ℤ/b^{k₂}ℤ`. -/
theorem midblock_dft_b (b k0 k2 k3 : ℕ) (hb : 1 ≤ b) (G : ℕ → ℂ)
    (hG : ∀ y, y < b ^ k2 → ‖G y‖ ≤ 1) (p : ℝ) (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (∑ h ∈ range (b ^ (k0 + k2 + k3)), ‖coef (b ^ (k0 + k2 + k3)) (Fmid b k0 k2 G) h‖ ^ p) ^ (1 / p)
        ≤ (2 + (2 : ℝ) ^ (1 - p) * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ p) ^ (1 / p) *
          (∑ r ∈ range (b ^ k2), ‖ghat (b ^ k2) G r‖ ^ p) ^ (1 / p) ∧
    (2 + (2 : ℝ) ^ (1 - p) * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ p) ^ (1 / p) *
          (∑ r ∈ range (b ^ k2), ‖ghat (b ^ k2) G r‖ ^ p) ^ (1 / p)
        ≤ (2 + (2 : ℝ) ^ (1 - p) * ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ p) ^ (1 / p) *
          (b : ℝ) ^ ((1 / p - 1 / 2) * k2) := by
  change _ ≤ Cp p ^ (1 / p) * _ ∧ Cp p ^ (1 / p) * _ ≤ Cp p ^ (1 / p) * _
  have hp0 : 0 < p := by linarith
  have hD : 1 ≤ b ^ k2 := Nat.one_le_pow _ _ (by omega)
  have hS0 : 0 ≤ ∑ r ∈ range (b ^ k2), ‖ghat (b ^ k2) G r‖ ^ p :=
    sum_nonneg (fun r _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hC0 : 0 ≤ Cp p := by
    unfold Cp
    have : 0 ≤ ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ p :=
      tsum_nonneg (fun m => by have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) p; positivity)
    have : 0 ≤ (2 : ℝ) ^ (1 - p) := Real.rpow_nonneg (by norm_num) _
    positivity
  refine ⟨?_, ?_⟩
  · rw [← Real.mul_rpow hC0 hS0]
    exact Real.rpow_le_rpow
      (sum_nonneg (fun h _ => Real.rpow_nonneg (norm_nonneg _) _))
      (lp_reduce b k0 k2 k3 hb G p hp1) (by positivity)
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC0 _)
    refine (ghat_lp_le (b ^ k2) hD G hG p hp1 hp2).trans (le_of_eq ?_)
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, mul_comm]

/-! ## Connection with part (c) (`V36aItem2.middle_block_low_height_vanishing`) -/

/-- The digit-block function `blockFn b j1 m Ψ` of the existing development is `F_mid` with
`k₀ = j1`, `k₂ = m` and `G(u) = Ψ(digits of u)`. -/
lemma blockFn_eq_Fmid (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) (n : ℕ) :
    blockFn b j1 m Ψ n = Fmid b j1 m (fun u => Ψ (digitsF b m u)) n := by
  unfold blockFn Fmid digitsF digitAt
  congr 1
  funext i
  have hi : (i : ℕ) < m := i.isLt
  rw [show b ^ m = b ^ (i : ℕ) * b ^ (m - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b (by omega)),
    Nat.div_div_eq_div_mul, ← pow_add]

/-- Part (c) lifted to `ℤ/b^Lℤ` for an arbitrary `G`: the frequencies
`h = b^{k₃} h'` with `b^{k₂} ∣ h'` and `1 ≤ h' < b^{k₀+k₂}` carry no mass. -/
theorem midblock_dft_c_lift (b k0 k2 k3 : ℕ) (hb : 1 ≤ b) (G : ℕ → ℂ) (h' : ℕ)
    (hd : b ^ k2 ∣ h') (hh1 : 1 ≤ h') (hhP : h' < b ^ k0 * b ^ k2) :
    coef (b ^ (k0 + k2 + k3)) (Fmid b k0 k2 G) (b ^ k3 * h') = 0 := by
  have hB : 1 ≤ b ^ k0 := Nat.one_le_pow _ _ (by omega)
  have hD : 1 ≤ b ^ k2 := Nat.one_le_pow _ _ (by omega)
  have hD3 : 1 ≤ b ^ k3 := Nat.one_le_pow _ _ (by omega)
  have hBD : 1 ≤ b ^ k0 * b ^ k2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [pow_add, pow_add, coef_lift_dvd (b ^ k0 * b ^ k2) (b ^ k3) hBD hD3 _
      (fun u v _ => Fmid_periodic b k0 k2 hb G u v),
    coef_factor (b ^ k0) (b ^ k2) hB hD _ (fun u => G (u % b ^ k2))
      (fun u v hv => Fmid_split b k0 k2 hb G u v hv),
    dir_eq_zero (b ^ k0) (b ^ k2) h' hB hD hd (fun hP => by
      have := Nat.le_of_dvd (by omega) hP; omega), mul_zero]

/-- The existing part (c) (`middle_block_low_height_vanishing`, stated on `ℤ/b^{j₁+m}ℤ`)
transported to `ℤ/b^Lℤ`, `L = j₁ + m + k₃`, for the digit-block function. -/
theorem midblock_dft_c_blockFn (b j1 m k3 : ℕ) (hb : 1 ≤ b) (Ψ : (Fin m → ℕ) → ℂ) (h' : ℕ)
    (hd : b ^ m ∣ h') (hh1 : 1 ≤ h') (hhP : h' < b ^ j1 * b ^ m) :
    coef (b ^ (j1 + m + k3)) (blockFn b j1 m Ψ) (b ^ k3 * h') = 0 := by
  have hD3 : 1 ≤ b ^ k3 := Nat.one_le_pow _ _ (by omega)
  have hBD : 1 ≤ b ^ j1 * b ^ m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hper : ∀ u v, v < b ^ j1 * b ^ m →
      blockFn b j1 m Ψ (b ^ j1 * b ^ m * u + v) = blockFn b j1 m Ψ v := by
    intro u v _
    rw [blockFn_eq_Fmid b j1 m, blockFn_eq_Fmid b j1 m, Fmid_periodic b j1 m hb]
  rw [pow_add, pow_add, coef_lift_dvd (b ^ j1 * b ^ m) (b ^ k3) hBD hD3 _ hper]
  exact V36aItem2.middle_block_low_height_vanishing b j1 m Ψ hb h' hd hh1 hhP

end DigitSums.H1.MidblockDFT

#print axioms DigitSums.H1.MidblockDFT.midblock_dft_a
#print axioms DigitSums.H1.MidblockDFT.midblock_dft_b
#print axioms DigitSums.H1.MidblockDFT.midblock_dft_c_lift
#print axioms DigitSums.H1.MidblockDFT.midblock_dft_c_blockFn
