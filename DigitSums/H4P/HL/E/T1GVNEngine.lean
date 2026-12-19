import DigitSums.H4P.HL.E.R9f_CFZBox

/-!
# T1GVN (engine): the analytic steps of the weighted PET induction

The generalized von Neumann theorem for the pair-product majorants ([TZ18, Thm 4.4/4.5] =
arXiv 1603.07817v1 Theorems `l2`/`l3`, §4) is a finite sequence of van der Corput steps followed
by one weight-removal step. This file proves both steps in an abstract form (positions are
arbitrary integer-valued functions, the weights arbitrary nonnegative functions), with every
majorant input isolated as an explicit average of weights only:

* `vdc_step` : one weighted van der Corput step ([TZ18, §4.1], displays from (4.4) to the
  definition of `𝒮'`), including the replacement of `E_{m ∈ [M_0]}` by
  `E_{m ∈ [M_0]} E_{s ∈ S}` (`S ⊆ [-M, M]`), with the boundary error made explicit:
  `Λ² ≤ B₁ · (2 Λ' + 4 (2M/M₀)² (B₂(T₁) + B₂(T₂)))`.
* `weight_removal` : `|E Φ w| ≤ |κ| |E Φ| + √(E Ψ · |E w²Ψ - 2κ E wΨ + κ² E Ψ|)` for `|Φ| ≤ Ψ`
  (the final Cauchy–Schwarz of [TZ18, §4.3]).

No majorant, polynomial or Paper 4 object appears here.
-/

open Finset Real
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1GVN

/-! ## Averages -/

theorem avg_mul_const' {α : Type*} (S : Finset α) (f : α → ℝ) (c : ℝ) :
    avg S (fun x => f x * c) = avg S f * c := by
  unfold avg; rw [← Finset.sum_mul]; ring

theorem avg_congr' {α : Type*} {S : Finset α} {f g : α → ℝ} (h : ∀ x ∈ S, f x = g x) :
    avg S f = avg S g := by
  unfold avg; rw [Finset.sum_congr rfl h]

/-- Weighted Cauchy–Schwarz: `(E F Y)² ≤ E Hw · E (Hw Y²)` when `|F| ≤ Hw`. -/
theorem avg_wcs {α : Type*} (U : Finset α) (F Y Hw : α → ℝ)
    (hF : ∀ a ∈ U, |F a| ≤ Hw a) :
    (avg U (fun a => F a * Y a)) ^ 2 ≤ avg U Hw * avg U (fun a => Hw a * Y a ^ 2) := by
  have hH0 : ∀ a ∈ U, 0 ≤ Hw a := fun a ha => (abs_nonneg _).trans (hF a ha)
  have h1 : |avg U (fun a => F a * Y a)| ≤ avg U (fun a => Hw a * |Y a|) := by
    refine (abs_avg_le U _).trans (avg_le_avg fun a ha => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF a ha) (abs_nonneg _)
  have hcs := avg_cauchy_schwarz U (fun a => Real.sqrt (Hw a))
    (fun a => Real.sqrt (Hw a) * |Y a|)
  have e1 : avg U (fun a => Real.sqrt (Hw a) * (Real.sqrt (Hw a) * |Y a|)) =
      avg U (fun a => Hw a * |Y a|) := by
    refine avg_congr' fun a ha => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hH0 a ha)]
  have e2 : avg U (fun a => Real.sqrt (Hw a) ^ 2) = avg U Hw :=
    avg_congr' fun a ha => Real.sq_sqrt (hH0 a ha)
  have e3 : avg U (fun a => (Real.sqrt (Hw a) * |Y a|) ^ 2) = avg U (fun a => Hw a * Y a ^ 2) := by
    refine avg_congr' fun a ha => ?_
    rw [mul_pow, Real.sq_sqrt (hH0 a ha), sq_abs]
  rw [e1, e2, e3] at hcs
  calc (avg U (fun a => F a * Y a)) ^ 2 = |avg U (fun a => F a * Y a)| ^ 2 := (sq_abs _).symm
    _ ≤ (avg U (fun a => Hw a * |Y a|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := hcs

/-! ## The boundary estimate for shifting the `m`-range -/

/-- Sums over two intervals of the same length differ by at most the sum of `K` over the two
boundary windows. -/
theorem abs_sum_shift_le (G K : ℤ → ℝ) (hGK : ∀ m, |G m| ≤ K m) (M0 M : ℕ) (s : ℤ)
    (hs : |s| ≤ M) :
    |∑ m ∈ Icc (1 : ℤ) M0, G (m + s) - ∑ m ∈ Icc (1 : ℤ) M0, G m| ≤
      ∑ m ∈ Icc (1 - (M : ℤ)) M, K m + ∑ m ∈ Icc ((M0 : ℤ) + 1 - M) (M0 + M), K m := by
  have hK0 : ∀ m, 0 ≤ K m := fun m => (abs_nonneg _).trans (hGK m)
  set A : Finset ℤ := Icc (1 + s) (M0 + s)
  set B : Finset ℤ := Icc (1 : ℤ) M0
  have hA : ∑ m ∈ B, G (m + s) = ∑ m ∈ A, G m := by
    refine Finset.sum_nbij' (fun m => m + s) (fun m => m - s) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [B, A, mem_Icc] at hm ⊢; omega
    · intro m hm; simp only [B, A, mem_Icc] at hm ⊢; omega
    · intro m _; ring
    · intro m _; ring
    · intro m _; rfl
  rw [hA]
  have hsplit : ∑ m ∈ A, G m - ∑ m ∈ B, G m = ∑ m ∈ A \ B, G m - ∑ m ∈ B \ A, G m := by
    rw [← Finset.sum_sdiff_sub_sum_sdiff]
  rw [hsplit]
  have hsub : (A \ B) ∪ (B \ A) ⊆ Icc (1 - (M : ℤ)) M ∪ Icc ((M0 : ℤ) + 1 - M) (M0 + M) := by
    intro m hm
    have hs' := abs_le.mp hs
    simp only [A, B, mem_union, mem_sdiff, mem_Icc] at hm ⊢
    omega
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  calc |∑ m ∈ A \ B, G m - ∑ m ∈ B \ A, G m|
      ≤ |∑ m ∈ A \ B, G m| + |∑ m ∈ B \ A, G m| := abs_sub _ _
    _ ≤ ∑ m ∈ A \ B, K m + ∑ m ∈ B \ A, K m :=
        add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => hGK m))
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => hGK m))
    _ = ∑ m ∈ (A \ B) ∪ (B \ A), K m := (sum_union hdisj).symm
    _ ≤ ∑ m ∈ Icc (1 - (M : ℤ)) M ∪ Icc ((M0 : ℤ) + 1 - M) (M0 + M), K m :=
        sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hK0 m
    _ ≤ _ := by
        have h1 := Finset.sum_union_inter (s₁ := Icc (1 - (M : ℤ)) M)
          (s₂ := Icc ((M0 : ℤ) + 1 - M) (M0 + M)) (f := K)
        have h2 : 0 ≤ ∑ m ∈ Icc (1 - (M : ℤ)) M ∩ Icc ((M0 : ℤ) + 1 - M) (M0 + M), K m :=
          sum_nonneg fun m _ => hK0 m
        linarith

/-- The window `T₁ = [1 - M, M]` and `T₂ = [M₀ + 1 - M, M₀ + M]` (each of length `2M`). -/
def win1 (M : ℕ) : Finset ℤ := Icc (1 - (M : ℤ)) M
def win2 (M0 M : ℕ) : Finset ℤ := Icc ((M0 : ℤ) + 1 - M) (M0 + M)

theorem card_win1 (M : ℕ) : ((win1 M).card : ℝ) = 2 * M := by
  unfold win1; rw [Int.card_Icc]
  have : (M : ℤ) + 1 - (1 - M) = ((2 * M : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; push_cast; ring

theorem card_win2 (M0 M : ℕ) : ((win2 M0 M).card : ℝ) = 2 * M := by
  unfold win2; rw [Int.card_Icc]
  have : (M0 : ℤ) + M + 1 - (M0 + 1 - M) = ((2 * M : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; push_cast; ring

/-- **Boundary estimate.** For `S ⊆ [-M, M]` nonempty and `M₀ ≥ 1`,
`|E_{m ∈ [M₀]} G(m) - E_{m ∈ [M₀]} E_{s ∈ S} G(m + s)| ≤ (2M/M₀)(E_{T₁} K + E_{T₂} K)`. -/
theorem abs_avg_shift_le (G K : ℤ → ℝ) (hGK : ∀ m, |G m| ≤ K m) (M0 M : ℕ) (hM0 : 1 ≤ M0)
    (S : Finset ℤ) (hS : S.Nonempty) (hSM : ∀ s ∈ S, |s| ≤ M) :
    |avg (Icc (1 : ℤ) M0) G - avg (Icc (1 : ℤ) M0) (fun m => avg S (fun s => G (m + s)))| ≤
      (2 * M / M0) * (avg (win1 M) K + avg (win2 M0 M) K) := by
  have hcard : ((Icc (1 : ℤ) M0).card : ℝ) = M0 := by simp
  have hM0r : (0 : ℝ) < M0 := by exact_mod_cast hM0
  -- swap the averages
  have hswap : avg (Icc (1 : ℤ) M0) (fun m => avg S (fun s => G (m + s))) =
      avg S (fun s => avg (Icc (1 : ℤ) M0) (fun m => G (m + s))) := avg_comm _ _ _
  rw [hswap]
  have hconst : avg (Icc (1 : ℤ) M0) G = avg S (fun _ => avg (Icc (1 : ℤ) M0) G) :=
    (avg_const hS _).symm
  rw [hconst, ← avg_sub]
  refine (abs_avg_le _ _).trans ?_
  have hK0 : ∀ m, 0 ≤ K m := fun m => (abs_nonneg _).trans (hGK m)
  have hbound : ∀ s ∈ S, |avg (Icc (1 : ℤ) M0) G - avg (Icc (1 : ℤ) M0) (fun m => G (m + s))| ≤
      (2 * M / M0) * (avg (win1 M) K + avg (win2 M0 M) K) := by
    intro s hs
    unfold avg
    rw [hcard, ← mul_sub, abs_mul, abs_inv, abs_of_pos hM0r, abs_sub_comm]
    have h := abs_sum_shift_le G K hGK M0 M s (hSM s hs)
    rcases Nat.eq_zero_or_pos M with hM | hMpos
    · subst hM
      have e1 : Icc (1 - ((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = ∅ := by simp
      have e2 : Icc ((M0 : ℤ) + 1 - ((0 : ℕ) : ℤ)) (M0 + ((0 : ℕ) : ℤ)) = ∅ := by
        ext m; simp
      rw [e1, e2] at h
      simp only [sum_empty, add_zero] at h
      have : |∑ m ∈ Icc (1 : ℤ) M0, G (m + s) - ∑ m ∈ Icc (1 : ℤ) M0, G m| = 0 :=
        le_antisymm h (abs_nonneg _)
      rw [this, mul_zero]
      simp
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
      rw [card_win1, card_win2]
      have e : (2 * (M : ℝ) / M0) * ((2 * (M : ℝ))⁻¹ * ∑ m ∈ win1 M, K m +
          (2 * (M : ℝ))⁻¹ * ∑ m ∈ win2 M0 M, K m) =
          (M0 : ℝ)⁻¹ * (∑ m ∈ win1 M, K m + ∑ m ∈ win2 M0 M, K m) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left h (by positivity)
  calc avg S (fun s => |avg (Icc (1 : ℤ) M0) G - avg (Icc (1 : ℤ) M0) (fun m => G (m + s))|)
      ≤ avg S (fun _ => (2 * M / M0) * (avg (win1 M) K + avg (win2 M0 M) K)) :=
        avg_le_avg hbound
    _ = _ := avg_const hS _

/-! ## The van der Corput step -/

section VdC

variable {N : ℕ} [NeZero N] {τ : Type*}

/-- The system average `Λ = E_h E_x E_{m ∈ [M₀]} F_h(x) G_{m,h}(x)`. -/
noncomputable def lamAvg (Hs : Finset τ) (M0 : ℕ) (F : τ → ZMod N → ℝ)
    (Gf : ℤ → τ → ZMod N → ℝ) : ℝ :=
  avg Hs fun h => avg univ fun x => avg (Icc (1 : ℤ) M0) fun m => F h x * Gf m h x

/-- The differenced average `Λ' = E_h E_x E_m E_{s,s' ∈ S} H_h(x) G_{m+s,h}(x) G_{m+s',h}(x)`. -/
noncomputable def lamAvg' (Hs : Finset τ) (M0 : ℕ) (S : Finset ℤ) (Hw : τ → ZMod N → ℝ)
    (Gf : ℤ → τ → ZMod N → ℝ) : ℝ :=
  avg Hs fun h => avg univ fun x => avg (Icc (1 : ℤ) M0) fun m => avg (S ×ˢ S) fun ss =>
    Hw h x * Gf (m + ss.1) h x * Gf (m + ss.2) h x

/-- `B₁ = E_h E_x H_h(x)`. -/
noncomputable def bnd1 (Hs : Finset τ) (Hw : τ → ZMod N → ℝ) : ℝ :=
  avg Hs fun h => avg univ fun x => Hw h x

/-- `B₂(T) = E_h E_x H_h(x) (E_{m ∈ T} K_{m,h}(x))²`. -/
noncomputable def bnd2 (Hs : Finset τ) (T : Finset ℤ) (Hw : τ → ZMod N → ℝ)
    (K : ℤ → τ → ZMod N → ℝ) : ℝ :=
  avg Hs fun h => avg univ fun x => Hw h x * (avg T fun m => K m h x) ^ 2

theorem avg_prod_sq {α : Type*} (T : Finset α) (c : ℝ) (a : α → ℝ) :
    avg (T ×ˢ T) (fun mm => c * a mm.1 * a mm.2) = c * (avg T a) ^ 2 := by
  rw [avg_product, sq]
  have e : ∀ m1, avg T (fun m2 => c * a m1 * a m2) = (c * a m1) * avg T a :=
    fun m1 => avg_const_mul _ _ _
  simp only [e]
  rw [avg_mul_const', avg_const_mul]; ring

theorem bnd2_eq (Hs : Finset τ) (T : Finset ℤ) (Hw : τ → ZMod N → ℝ)
    (K : ℤ → τ → ZMod N → ℝ) :
    bnd2 Hs T Hw K = avg Hs fun h => avg univ fun x => avg (T ×ˢ T) fun mm =>
      Hw h x * K mm.1 h x * K mm.2 h x := by
  unfold bnd2
  refine avg_congr' fun h _ => avg_congr' fun x _ => ?_
  rw [avg_prod_sq T (Hw h x) (fun m => K m h x)]

/-- **One weighted van der Corput step** ([TZ18, §4.1]). For `|F| ≤ H`, `|G| ≤ K`,
`S ⊆ [-M, M]` nonempty and `M₀ ≥ 1`:
`Λ² ≤ B₁ · (2 Λ' + 4 (2M/M₀)² (B₂(T₁) + B₂(T₂)))`. -/
theorem vdc_step (Hs : Finset τ) (M0 M : ℕ) (hM0 : 1 ≤ M0) (S : Finset ℤ) (hS : S.Nonempty)
    (hSM : ∀ s ∈ S, |s| ≤ M) (F Hw : τ → ZMod N → ℝ) (Gf K : ℤ → τ → ZMod N → ℝ)
    (hF : ∀ h x, |F h x| ≤ Hw h x) (hG : ∀ m h x, |Gf m h x| ≤ K m h x) :
    (lamAvg Hs M0 F Gf) ^ 2 ≤
      bnd1 Hs Hw * (2 * lamAvg' Hs M0 S Hw Gf +
        4 * (2 * M / M0) ^ 2 * (bnd2 Hs (win1 M) Hw K + bnd2 Hs (win2 M0 M) Hw K)) := by
  set U : Finset (τ × ZMod N) := Hs ×ˢ univ
  set Y : τ × ZMod N → ℝ := fun hx => avg (Icc (1 : ℤ) M0) fun m => Gf m hx.1 hx.2
  set Y' : τ × ZMod N → ℝ := fun hx =>
    avg (Icc (1 : ℤ) M0) fun m => avg S fun s => Gf (m + s) hx.1 hx.2
  set F' : τ × ZMod N → ℝ := fun hx => F hx.1 hx.2
  set H' : τ × ZMod N → ℝ := fun hx => Hw hx.1 hx.2
  have hHw0 : ∀ a, 0 ≤ H' a := fun a => (abs_nonneg _).trans (hF a.1 a.2)
  have hL : lamAvg Hs M0 F Gf = avg U (fun a => F' a * Y a) := by
    unfold lamAvg; rw [avg_product]
    refine avg_congr' fun h _ => avg_congr' fun x _ => ?_
    simp only [F', Y]; rw [← avg_const_mul]
  have hB1 : bnd1 Hs Hw = avg U H' := by unfold bnd1; rw [avg_product]
  have hcs := avg_wcs U F' Y H' (fun a _ => hF a.1 a.2)
  rw [← hL, ← hB1] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (by rw [hB1]; exact avg_nonneg fun a _ => hHw0 a))
  have hsq : ∀ a, H' a * Y a ^ 2 ≤ 2 * (H' a * Y' a ^ 2) + 2 * (H' a * (Y a - Y' a) ^ 2) := by
    intro a
    have : Y a ^ 2 ≤ 2 * Y' a ^ 2 + 2 * (Y a - Y' a) ^ 2 := by nlinarith [sq_nonneg (Y a - 2 * Y' a)]
    nlinarith [hHw0 a]
  have hY' : avg U (fun a => H' a * Y' a ^ 2) ≤ lamAvg' Hs M0 S Hw Gf := by
    unfold lamAvg'; rw [avg_product]
    refine avg_le_avg fun h _ => avg_le_avg fun x _ => ?_
    simp only [H', Y']
    have hj := avg_sq_ge_sq_avg (Icc (1 : ℤ) M0) (fun m => avg S fun s => Gf (m + s) h x)
    have hexp : ∀ m, (avg S fun s => Gf (m + s) h x) ^ 2 =
        avg (S ×ˢ S) fun ss => Gf (m + ss.1) h x * Gf (m + ss.2) h x := by
      intro m
      rw [avg_product, sq]
      have : ∀ s1 : ℤ, avg S (fun s2 => Gf (m + s1) h x * Gf (m + s2) h x) =
          Gf (m + s1) h x * avg S (fun s2 => Gf (m + s2) h x) :=
        fun s1 => avg_const_mul _ _ _
      simp_rw [this]
      rw [avg_mul_const']
    calc Hw h x * (avg (Icc (1 : ℤ) M0) fun m => avg S fun s => Gf (m + s) h x) ^ 2
        ≤ Hw h x * avg (Icc (1 : ℤ) M0) (fun m => (avg S fun s => Gf (m + s) h x) ^ 2) :=
          mul_le_mul_of_nonneg_left hj (hHw0 (h, x))
      _ = _ := by
          rw [← avg_const_mul]
          refine avg_congr' fun m _ => ?_
          rw [hexp m, ← avg_const_mul]
          refine avg_congr' fun ss _ => ?_
          ring
  have hbd : ∀ a, (Y a - Y' a) ^ 2 ≤ 2 * (2 * M / M0) ^ 2 *
      ((avg (win1 M) fun m => K m a.1 a.2) ^ 2 + (avg (win2 M0 M) fun m => K m a.1 a.2) ^ 2) := by
    intro a
    have h := abs_avg_shift_le (fun m => Gf m a.1 a.2) (fun m => K m a.1 a.2)
      (fun m => hG m a.1 a.2) M0 M hM0 S hS hSM
    set u := avg (win1 M) fun m => K m a.1 a.2
    set v := avg (win2 M0 M) fun m => K m a.1 a.2
    set c := 2 * (M : ℝ) / M0
    have h2 : (Y a - Y' a) ^ 2 ≤ (c * (u + v)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (u - v), sq_nonneg c]
  have hB2 : avg U (fun a => H' a * (Y a - Y' a) ^ 2) ≤ 2 * (2 * M / M0) ^ 2 *
      (bnd2 Hs (win1 M) Hw K + bnd2 Hs (win2 M0 M) Hw K) := by
    have e : bnd2 Hs (win1 M) Hw K + bnd2 Hs (win2 M0 M) Hw K =
        avg U (fun a => H' a * ((avg (win1 M) fun m => K m a.1 a.2) ^ 2 +
          (avg (win2 M0 M) fun m => K m a.1 a.2) ^ 2)) := by
      unfold bnd2; rw [← avg_add, avg_product]
      refine avg_congr' fun h _ => ?_
      rw [← avg_add]
      refine avg_congr' fun x _ => ?_
      simp only [H']; ring
    rw [e, ← avg_const_mul]
    refine avg_le_avg fun a _ => ?_
    have := mul_le_mul_of_nonneg_left (hbd a) (hHw0 a)
    linarith
  calc avg U (fun a => H' a * Y a ^ 2)
      ≤ avg U (fun a => 2 * (H' a * Y' a ^ 2) + 2 * (H' a * (Y a - Y' a) ^ 2)) :=
        avg_le_avg fun a _ => hsq a
    _ = 2 * avg U (fun a => H' a * Y' a ^ 2) + 2 * avg U (fun a => H' a * (Y a - Y' a) ^ 2) := by
        rw [avg_add, avg_const_mul, avg_const_mul]
    _ ≤ 2 * lamAvg' Hs M0 S Hw Gf + 2 * (2 * (2 * M / M0) ^ 2 *
        (bnd2 Hs (win1 M) Hw K + bnd2 Hs (win2 M0 M) Hw K)) := by
        gcongr
    _ = _ := by ring

/-- `Λ' ≥ 0` (it is `E H (E_m (E_s G)²)` with `H ≥ 0`). -/
theorem lamAvg'_nonneg (Hs : Finset τ) (M0 : ℕ) (S : Finset ℤ) (Hw : τ → ZMod N → ℝ)
    (hHw : ∀ h x, 0 ≤ Hw h x) (Gf : ℤ → τ → ZMod N → ℝ) :
    0 ≤ lamAvg' Hs M0 S Hw Gf := by
  unfold lamAvg'
  refine avg_nonneg fun h _ => avg_nonneg fun x _ => avg_nonneg fun m _ => ?_
  have : avg (S ×ˢ S) (fun ss => Hw h x * Gf (m + ss.1) h x * Gf (m + ss.2) h x) =
      Hw h x * (avg S fun s => Gf (m + s) h x) ^ 2 :=
    avg_prod_sq S (Hw h x) (fun s => Gf (m + s) h x)
  rw [this]; exact mul_nonneg (hHw h x) (sq_nonneg _)

end VdC

/-! ## The weight-removal step -/

/-- **Weight removal** ([TZ18, §4.3]): for `|Φ| ≤ Ψ` and any `κ`,
`|E Φ w| ≤ |κ| |E Φ| + √(E Ψ · |E w² Ψ - 2κ E w Ψ + κ² E Ψ|)`. -/
theorem weight_removal {α : Type*} (U : Finset α) (Φ Ψ w : α → ℝ) (hΦ : ∀ a ∈ U, |Φ a| ≤ Ψ a)
    (κ : ℝ) :
    |avg U (fun a => Φ a * w a)| ≤ |κ| * |avg U Φ| +
      Real.sqrt (avg U Ψ * |avg U (fun a => w a ^ 2 * Ψ a) - 2 * κ * avg U (fun a => w a * Ψ a) +
        κ ^ 2 * avg U Ψ|) := by
  have hsplit : avg U (fun a => Φ a * w a) = κ * avg U Φ + avg U (fun a => Φ a * (w a - κ)) := by
    rw [← avg_const_mul, ← avg_add]; refine avg_congr' fun a _ => ?_; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
  have hcs := avg_wcs U Φ (fun a => w a - κ) Ψ hΦ
  have hexp : avg U (fun a => Ψ a * (w a - κ) ^ 2) =
      avg U (fun a => w a ^ 2 * Ψ a) - 2 * κ * avg U (fun a => w a * Ψ a) + κ ^ 2 * avg U Ψ := by
    rw [← avg_const_mul, ← avg_const_mul, ← avg_sub, ← avg_add]
    refine avg_congr' fun a _ => ?_; ring
  rw [hexp] at hcs
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt (hcs.trans ?_)
  have hΨ0 : 0 ≤ avg U Ψ := avg_nonneg fun a ha => (abs_nonneg _).trans (hΦ a ha)
  exact mul_le_mul_of_nonneg_left (le_abs_self _) hΨ0

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.vdc_step
#print axioms H4P.HL.E.T1GVN.weight_removal
