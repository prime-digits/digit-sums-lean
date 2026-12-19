import Mathlib
import DigitSums.H1A.LetterRedMinorA
import DigitSums.H1A.VinogradovProgBlock
/-!
# Short-interval progression sums: Type II (for `MinorAPBound`)

For `b ≡ b' (mod q)` coprime to `q`, the correlation `Σ_a F(ab) conj F(ab')` (with
`F = 1_S e(θ·)`) is a geometric sum over a progression mod `q` in an interval of length
`≤ Y/B + 1`, with frequency `h·q²θ` (`b − b' = qh`), and vanishes unless `q h ≤ 8BY/N`
(short-interval pairing, v4.3 l. 948).  Cauchy–Schwarz then gives `typeII_block`.
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

/-- `1_S(m) e(θm)`. -/
def Fs (X Y q x : ℕ) (θ : ℝ) (m : ℕ) : ℂ := if m ∈ apS X Y q x then eC (θ * m) else 0

/-- The pair kernel. -/
def Gk (N X Y q B : ℕ) (θ : ℝ) (h : ℕ) : ℝ :=
  if (q : ℝ) * h ≤ 8 * B * Y / N then
    kern ((Y : ℝ) / (B * q) + 3) (distInt ((h : ℝ) * ((q : ℝ) ^ 2 * θ))) else 0

lemma Gk_nonneg (N X Y q B : ℕ) (θ : ℝ) (h : ℕ) : 0 ≤ Gk N X Y q B θ h := by
  unfold Gk; split_ifs
  · exact kern_nonneg (by positivity) (distInt_nonneg _)
  · exact le_rfl

/-- **Correlation bound.** -/
lemma corrII {N X Y q x B K b b' : ℕ} (hN1 : 1 ≤ N) (hX : 1 ≤ X) (hNX : N ≤ 4 * X) (hq : 1 ≤ q)
    (hx : Nat.Coprime x q) (hB : 1 ≤ B) (hb : b ∈ Ico B (2 * B)) (hb' : b' ∈ Ico B (2 * B))
    (θ : ℝ) :
    ‖∑ a ∈ Icc 1 K, Fs X Y q x θ (a * b) * conj (Fs X Y q x θ (a * b'))‖ ≤
      if b' % q = b % q then Gk N X Y q B θ (((b : ℤ) - b').natAbs / q) else 0 := by
  have hRHS : 0 ≤ (if b' % q = b % q then Gk N X Y q B θ (((b : ℤ) - b').natAbs / q) else 0) := by
    split_ifs
    · exact Gk_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  obtain ⟨hb1, hb2⟩ := mem_Ico.1 hb
  obtain ⟨hb1', hb2'⟩ := mem_Ico.1 hb'
  set T := (Icc 1 K).filter (fun a => a * b ∈ apS X Y q x ∧ a * b' ∈ apS X Y q x) with hT
  have hsum : ∑ a ∈ Icc 1 K, Fs X Y q x θ (a * b) * conj (Fs X Y q x θ (a * b')) =
      ∑ a ∈ T, eC (((b : ℝ) - b') * θ * a) := by
    rw [hT, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    unfold Fs
    by_cases h1 : a * b ∈ apS X Y q x <;> by_cases h2 : a * b' ∈ apS X Y q x <;>
      simp only [h1, h2, and_self, and_false, false_and, if_true, if_false, zero_mul, mul_zero, map_zero]
    rw [← eC_neg, ← eC_add]; congr 1; push_cast; ring
  rw [hsum]
  by_cases hne : T.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty, norm_zero]; exact hRHS
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨ha₀I, ha₀S, ha₀S'⟩ := by simpa only [hT, mem_filter] using ha₀
  simp only [apS, mem_filter, mem_Ico] at ha₀S ha₀S'
  -- coprimality and the congruence `b ≡ b'`
  have hcopb : Nat.Coprime b q := coprime_of_mul_mod hx (by rw [mul_comm]; exact ha₀S.2)
  have hcopa : Nat.Coprime a₀ q := coprime_of_mul_mod hx ha₀S.2
  have hbb : b' % q = b % q := by
    have h1 : a₀ * b' ≡ a₀ * b [MOD q] := ha₀S'.2.trans ha₀S.2.symm
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hcopa) h1
  rw [if_pos hbb]
  -- the pair is close
  have ha₀1 := (mem_Icc.1 ha₀I).1
  have hclose : (q : ℝ) * (((b : ℤ) - b').natAbs / q : ℕ) ≤ 8 * B * Y / N := by
    have hqd : q ∣ ((b : ℤ) - b').natAbs := by
      rcases le_total b' b with h | h
      · have : ((b : ℤ) - b').natAbs = b - b' := by omega
        rw [this]; exact (Nat.modEq_iff_dvd' h).1 hbb
      · have : ((b : ℤ) - b').natAbs = b' - b := by omega
        rw [this]; exact (Nat.modEq_iff_dvd' h).1 hbb.symm
    rw [show (q : ℝ) * ((((b : ℤ) - b').natAbs / q : ℕ) : ℝ) = (((b : ℤ) - b').natAbs : ℝ) by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hqd]]
    -- `a₀ |b − b'| < Y` and `a₀ ≥ N/(8B)`
    have h1 : a₀ * ((b : ℤ) - b').natAbs < Y := by
      rcases le_total b' b with h | h
      · have : ((b : ℤ) - b').natAbs = b - b' := by omega
        rw [this, Nat.mul_sub]
        have := Nat.mul_le_mul_left a₀ h
        generalize a₀ * b = P at *; generalize a₀ * b' = Q at *; omega
      · have : ((b : ℤ) - b').natAbs = b' - b := by omega
        rw [this, Nat.mul_sub]
        have := Nat.mul_le_mul_left a₀ h
        generalize a₀ * b = P at *; generalize a₀ * b' = Q at *; omega
    have h2 : N < 8 * B * a₀ := by
      have : a₀ * b < a₀ * (2 * B) := Nat.mul_lt_mul_of_pos_left hb2 (by omega)
      have : N ≤ 4 * (a₀ * b) := by omega
      nlinarith
    have hN : 0 < N := hN1
    · rw [le_div_iff₀ (by exact_mod_cast hN)]
      have h1' : ((a₀ : ℕ) : ℝ) * (((b : ℤ) - b').natAbs : ℕ) < Y := by exact_mod_cast h1
      have h2' : (N : ℝ) < 8 * B * a₀ := by exact_mod_cast h2
      have hd0 : (0 : ℝ) ≤ (((b : ℤ) - b').natAbs : ℕ) := by positivity
      push_cast at h1' ⊢
      nlinarith
  unfold Gk
  rw [if_pos hclose]
  -- the progression structure of `T`
  set lo := max (max ((X + b - 1) / b) ((X + b' - 1) / b')) 1
  set hi := min (min ((X + Y + b - 1) / b) ((X + Y + b' - 1) / b')) (K + 1)
  have hTeq : T = (Ico lo hi).filter (fun a => a % q = a₀ % q) := by
    ext a
    simp only [hT, mem_filter, mem_Icc, mem_Ico, apS, lo, hi]
    have hb0 : 1 ≤ b := by omega
    have hb0' : 1 ≤ b' := by omega
    have c1 : X ≤ a * b ↔ (X + b - 1) / b ≤ a := by rw [mul_comm]; exact ceil_le_iff hb0
    have c2 : X ≤ a * b' ↔ (X + b' - 1) / b' ≤ a := by rw [mul_comm]; exact ceil_le_iff hb0'
    have c3 : a * b < X + Y ↔ a < (X + Y + b - 1) / b := by rw [mul_comm]; exact lt_ceil_iff hb0
    have c4 : a * b' < X + Y ↔ a < (X + Y + b' - 1) / b' := by rw [mul_comm]; exact lt_ceil_iff hb0'
    have hcl : (a * b) % q = x % q ↔ a % q = a₀ % q := by
      rw [mul_comm]; exact mul_mod_class hcopb (by rw [mul_comm]; exact ha₀S.2) a
    have hcl' : (a * b') % q = x % q ↔ a % q = a₀ % q := by
      have hm : a * b' ≡ a * b [MOD q] := Nat.ModEq.mul_left a hbb
      constructor
      · intro h; rw [← hcl]; exact hm.symm.trans h
      · intro h; rw [← hcl] at h; exact hm.trans h
    rw [hcl', hcl]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩, ⟨h6, h7⟩, -⟩
      exact ⟨⟨by rw [c1] at h3; rw [c2] at h6; omega, by rw [c3] at h4; rw [c4] at h7; omega⟩, h5⟩
    · rintro ⟨⟨h1, h2⟩, h5⟩
      refine ⟨⟨by omega, by omega⟩, ⟨⟨(c1).2 (by omega), (c3).2 (by omega)⟩, h5⟩,
        ⟨(c2).2 (by omega), (c4).2 (by omega)⟩, h5⟩
  rw [hTeq]
  have hap := ap_exp_le lo hi q a₀ hq (((b : ℝ) - b') * θ)
  rw [H1AVinogradov.prog_pair_dist q b b' θ hbb] at hap
  refine le_trans hap (kern_mono ?_)
  -- length of the interval
  have hb0 : 1 ≤ b := by omega
  have hlen : hi - lo ≤ (X + Y + b - 1) / b - (X + b - 1) / b := by
    have : hi ≤ (X + Y + b - 1) / b := le_trans (min_le_left _ _) (min_le_left _ _)
    have : (X + b - 1) / b ≤ lo := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hblen : ((((X + Y + b - 1) / b - (X + b - 1) / b) : ℕ) : ℝ) ≤ (Y : ℝ) / b + 1 := by
    set hb' := (X + Y + b - 1) / b
    set lb := (X + b - 1) / b
    have halo : X ≤ b * lb := (ceil_le_iff hb0).2 le_rfl
    have hahi : b * hb' ≤ X + Y + b - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have h1 : b * (hb' - lb) < Y + b := by
      rw [Nat.mul_sub b hb' lb]
      generalize b * hb' = P at *; generalize b * lb = Q at *; omega
    have h2 : ((b * (hb' - lb) : ℕ) : ℝ) < (Y : ℝ) + b := by exact_mod_cast h1
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
    push_cast at h2
    rw [div_add_one hbR.ne', le_div_iff₀ hbR]; linarith
  have hBb : (Y : ℝ) / b ≤ (Y : ℝ) / B :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hB) (by exact_mod_cast hb1)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h1 : ((hi - lo : ℕ) : ℝ) ≤ (Y : ℝ) / B + 1 :=
    le_trans (Nat.cast_le.mpr hlen) (by linarith)
  have h2 : ((hi - lo : ℕ) : ℝ) / q ≤ ((Y : ℝ) / B + 1) / q := div_le_div_of_nonneg_right h1 (by positivity)
  have h3 : ((Y : ℝ) / B + 1) / q ≤ (Y : ℝ) / (B * q) + 1 := by
    rw [add_div, div_div]
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hqR
    linarith
  linarith

/-- **Type II block** on a short-interval progression. -/
lemma typeII_block {N X Y q x B K : ℕ} (hN1 : 1 ≤ N) (hX : 1 ≤ X) (hNX : N ≤ 4 * X) (hq : 1 ≤ q)
    (hx : Nat.Coprime x q) (hB : 1 ≤ B) (Bs : Finset ℕ) (hBs : Bs ⊆ Ico B (2 * B)) (θ : ℝ)
    (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |(q : ℝ) ^ 2 * θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (α β : ℕ → ℂ) :
    ‖∑ a ∈ Icc 1 K, α a * ∑ b ∈ Bs, β b * Fs X Y q x θ (a * b)‖ ^ 2 ≤
      (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * (∑ b ∈ Bs, ‖β b‖ ^ 2) *
        (((Y : ℝ) / (B * q) + 3) + 2 * ((((⌊8 * B * (Y : ℝ) / (N * q)⌋₊) / (v / 2) : ℕ) : ℝ) + 1) *
          (2 * ((Y : ℝ) / (B * q) + 3) + 4 * v * Hv v)) := by
  set U₀ : ℝ := (Y : ℝ) / (B * q) + 3 with hU₀
  set H₀ : ℕ := ⌊8 * B * (Y : ℝ) / (N * q)⌋₊ with hH₀
  have hU₀0 : 0 ≤ U₀ := by positivity
  set c : ℕ → ℕ → ℝ := fun b b' => if b' % q = b % q then Gk N X Y q B θ (((b : ℤ) - b').natAbs / q) else 0
  have hc0 : ∀ b b', 0 ≤ c b b' := by
    intro b b'; simp only [c]; split_ifs
    · exact Gk_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  have hcsym : ∀ b b', c b b' = c b' b := by
    intro b b'; simp only [c]
    have : ((b : ℤ) - b').natAbs = ((b' : ℤ) - b).natAbs := by omega
    rw [this]; split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)
  have hGk : ∑ h ∈ Icc 1 (2 * B / q), Gk N X Y q B θ h ≤
      (((H₀ / (v / 2)) : ℕ) + 1 : ℝ) * (2 * U₀ + 4 * v * Hv v) := by
    have h1 : ∑ h ∈ Icc 1 (2 * B / q), Gk N X Y q B θ h ≤
        ∑ h ∈ Icc 1 H₀, kern U₀ (distInt ((h : ℝ) * ((q : ℝ) ^ 2 * θ))) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 (2 * B / q)) (fun h => h ≤ H₀)]
      have hzero : ∑ h ∈ (Icc 1 (2 * B / q)).filter (fun h => ¬ h ≤ H₀), Gk N X Y q B θ h = 0 := by
        refine sum_eq_zero fun h hh => ?_
        have hh' := (mem_filter.1 hh).2
        unfold Gk; rw [if_neg]
        intro hle
        apply hh'
        apply Nat.le_floor
        have hqR : (0 : ℝ) < q := by exact_mod_cast hq
        have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hNR] at hle; nlinarith
      rw [hzero, add_zero]
      calc _ ≤ ∑ h ∈ (Icc 1 (2 * B / q)).filter (fun h => h ≤ H₀),
            kern U₀ (distInt ((h : ℝ) * ((q : ℝ) ^ 2 * θ))) := by
            refine sum_le_sum fun h _ => ?_
            unfold Gk; split_ifs
            · exact le_rfl
            · exact kern_nonneg hU₀0 (distInt_nonneg _)
        _ ≤ _ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro h hh; have := mem_filter.1 hh; have := mem_Icc.1 this.1
              exact mem_Icc.2 ⟨by omega, by omega⟩
            · intro h _ _; exact kern_nonneg hU₀0 (distInt_nonneg _)
    refine le_trans h1 ?_
    exact H1ASpacing.min_sum_dirichlet_gen ((q : ℝ) ^ 2 * θ) a₀ v hv hcop happ U₀ hU₀0 H₀ _
      (fun h _ => ⟨kern_le_U _ _, fun hd => kern_le_inv hd⟩)
  have hinner : ∀ b ∈ Bs, ∑ b' ∈ Bs, c b b' ≤
      U₀ + 2 * ((((H₀ / (v / 2)) : ℕ) + 1 : ℝ) * (2 * U₀ + 4 * v * Hv v)) := by
    intro b hb
    have e : ∑ b' ∈ Bs, c b b' = ∑ b' ∈ Bs.filter (fun b' => b' % q = b % q),
        Gk N X Y q B θ (((b : ℤ) - b').natAbs / q) := by
      rw [sum_filter]
    rw [e]
    refine le_trans (H1AVinogradov.partner_sum_prog B q hq Bs hBs b hb _ (Gk_nonneg _ _ _ _ _ _)) ?_
    have hG0 : Gk N X Y q B θ 0 ≤ U₀ := by
      unfold Gk; split_ifs
      · exact kern_le_U _ _
      · exact hU₀0
    linarith
  calc ‖∑ a ∈ Icc 1 K, α a * ∑ b ∈ Bs, β b * Fs X Y q x θ (a * b)‖ ^ 2
      ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) *
          ∑ a ∈ Icc 1 K, ‖∑ b ∈ Bs, β b * Fs X Y q x θ (a * b)‖ ^ 2 :=
        H1AVaughan.typeII_cauchy_schwarz (Icc 1 K) (fun _ => Bs) α
          (fun a b => β b * Fs X Y q x θ (a * b))
    _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b‖ * ‖β b'‖ * c b b' := by
        apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
        refine le_trans (H1AVaughan.typeII_correlation (Icc 1 K) Bs β
          (fun a b => Fs X Y q x θ (a * b))) ?_
        refine sum_le_sum fun b hb => sum_le_sum fun b' hb' => ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact corrII hN1 hX hNX hq hx hB (hBs hb) (hBs hb') θ
    _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ‖β b‖ ^ 2 * ∑ b' ∈ Bs, c b b' :=
        mul_le_mul_of_nonneg_left (H1AVinogradov.pair_amgm β c hc0 hcsym)
          (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ‖β b‖ ^ 2 *
          (U₀ + 2 * ((((H₀ / (v / 2)) : ℕ) + 1 : ℝ) * (2 * U₀ + 4 * v * Hv v))) := by
        apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
        exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hinner b hb) (sq_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

end

end LetterRed
