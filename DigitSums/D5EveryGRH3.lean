import DigitSums.D5EveryGRH2
import DigitSums.D3Carries

/-!
# D5 §13 (continued): Peak 0 of the error budget of `thm:e2a-every` (package B11, part 2)

Paper: `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/prime_plus_integer_every_n.tex`,
Section `sec:e2a-grh`. Builds on `D5EveryGRH` (B7) and `D5EveryGRH2` (B11 part 1).

Proved here (Lean-checked, statement fidelity not yet refereed):
* `class_char`, `class_Wt`, `Oset_Wt` — the conditional independence of the blocks given the carries:
  the character sum of `(D₀, D₁)` over a carry class, and `Σ_{u ≤ n odd} |e(αD₀)-1|²|e(αD₁)-1|²
  ≤ (2^L/2)(2πα)⁴(g+T)²`.
* `expansion`, `exc_bound`, `gap_FF`, `remainder_bound`, `csr2` — Proposition `prop:e2a-csr` with
  `r = 2` and `E_gap` from Proposition `prop:e2a-gap` (pointwise, for `|α| ≤ 1/4`).
* `peak0_rel`, `peak0Small_of_Pra` — `D5EveryGRH2.Peak0Small` from [Pra] alone.
* `theorem_e2a_every_of_peakHalf` — `thm:e2a-every` from [Pra], [RS] and `PeakHalfSmall`.
-/

namespace DigitSums.D5EveryGRH3

open Finset Real DigitSums DigitSums.D5EveryGRH2

theorem ee_sum' (s : Finset ℕ) (f : ℕ → ℝ) : ee (∑ i ∈ s, f i) = ∏ i ∈ s, ee (f i) := by
  unfold ee; rw [← Complex.exp_sum]; congr 1; push_cast; rw [mul_sum]

/-- Sum over the subsets `A ⊆ S` of `e(Σ_{j∈S} θ_j (2[j∈A] - 1))` is `Π_{j∈S} (e(θ_j) + e(-θ_j))`. -/
theorem subset_sum (S : Finset ℕ) (θ : ℕ → ℝ) :
    ∑ A ∈ S.powerset, ee (∑ j ∈ S, θ j * (2 * (if j ∈ A then 1 else 0) - 1)) =
      ∏ j ∈ S, (ee (θ j) + ee (-θ j)) := by
  rw [prod_add]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_powerset] at hA
  rw [ee_sum', ← prod_sdiff hA, mul_comm]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    simp [hj]; norm_num
  · refine prod_congr rfl fun j hj => ?_
    rw [mem_sdiff] at hj; simp [hj.2]

/-- `e(θ) + e(-θ) = 2 cos 2πθ`. -/
theorem ee_add_ee_neg (θ : ℝ) : ee θ + ee (-θ) = ((2 * Real.cos (2 * π * θ) : ℝ) : ℂ) := by
  unfold ee
  rw [show ((2 * Real.cos (2 * π * θ) : ℝ) : ℂ) = 2 * Complex.cos (2 * π * θ) by push_cast; ring,
    Complex.cos]
  push_cast
  ring_nf

variable {n L : ℕ}

/-- The block `G_i ∪ B_i = [a_i, a_i + g + T)`. -/
def blk (g T i : ℕ) : Finset ℕ := Ico (aW g T i) (aW g T i + g + T)

/-- On the class member `phi x A`, the digit difference is `2[j ∈ A] - 1` at a stuck position
`j ≥ 1` and `0` at a free one. -/
theorem dd_phi {x : ℕ} (hx : x % 2 = 1) (A : Finset ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjL : j < L) :
    dd n (phi n L x A) j =
      if j ∈ St' n L x then 2 * (if j ∈ A then (1 : ℤ) else 0) - 1 else 0 := by
  have hc := carry_phi (n := n) (L := L) hx A j hjL.le
  unfold dd ybit
  rw [hc, bit_phi n L x A hjL]
  unfold fdig
  rw [if_neg (by omega)]
  by_cases hf : carry n x j = bit n j
  · have : j ∉ St' n L x := by simp [St', St, hf]
    simp [hf, this]
  · have : j ∈ St' n L x := by simp [St', St, hf]; omega
    simp only [hf, if_false, this, if_true]
    split_ifs <;> simp

/-- `D_i(phi x A)` as a sum over the stuck positions. -/
theorem Di_phi {g T i x : ℕ} (hx : x % 2 = 1) (A : Finset ℕ) (hiL : aW g T i + g + T ≤ L) :
    Di n g T i (phi n L x A) =
      ∑ j ∈ St' n L x, if j ∈ blk g T i then 2 * (if j ∈ A then (1 : ℤ) else 0) - 1 else 0 := by
  unfold Di
  rw [sum_congr rfl fun j hj => dd_phi (n := n) (L := L) hx A
    (by simp [mem_Ico] at hj; unfold aW at hj; omega) (by simp [mem_Ico] at hj; omega)]
  rw [← sum_filter, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext j; rw [mem_filter, mem_filter]; simp only [blk]; tauto

theorem blk_disj {g T j : ℕ} (h0 : j ∈ blk g T 0) (h1 : j ∈ blk g T 1) : False := by
  have := aW_disj (g := g) (T := T) (i := 0) (i' := 1) (by norm_num)
  simp only [blk, mem_Ico] at h0 h1; omega

/-- The number of stuck positions of `x` in the block `i`. -/
def Mb (n L g T i x : ℕ) : ℕ := ((St' n L x).filter (fun j => j ∈ blk g T i)).card

theorem Mb_le (n L g T i x : ℕ) : Mb n L g T i x ≤ g + T := by
  unfold Mb
  calc _ ≤ (blk g T i).card := card_le_card (fun j hj => (mem_filter.1 hj).2)
    _ = g + T := by simp [blk]; omega

theorem phi_injOn (x : ℕ) : Set.InjOn (phi n L x) ((St' n L x).powerset : Set (Finset ℕ)) := by
  intro A hA B hB hAB
  rw [mem_coe, mem_powerset] at hA hB
  rw [← filter_phi (n := n) (L := L) hA, ← filter_phi (n := n) (L := L) hB, hAB]

/-- **The character sum over one carry class**, for the two blocks:
`Σ_{u in the class} e(β₀ D₀(u) + β₁ D₁(u)) = 2^k cos(2πβ₀)^{M₀} cos(2πβ₁)^{M₁}`
(the conditional independence of the blocks given the carries, in the proof of `prop:e2a-csr`). -/
theorem class_char {g T x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ D5EveryGRH2.Oset n)
    (h1L : aW g T 1 + g + T ≤ L) (β₀ β₁ : ℝ) :
    ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x),
        ee (β₀ * (Di n g T 0 u : ℝ) + β₁ * (Di n g T 1 u : ℝ)) =
      ((2 ^ kst n L x * Real.cos (2 * π * β₀) ^ Mb n L g T 0 x *
        Real.cos (2 * π * β₁) ^ Mb n L g T 1 x : ℝ) : ℂ) := by
  have h0L : aW g T 0 + g + T ≤ L := by
    have := aW_disj (g := g) (T := T) (i := 0) (i' := 1) (by norm_num); omega
  have hx' := hx
  simp only [D5EveryGRH2.Oset, mem_filter, mem_range] at hx'
  rw [Oclass_eq hnL hL hx, sum_image (phi_injOn x)]
  set θ : ℕ → ℝ := fun j => (if j ∈ blk g T 0 then β₀ else 0) + (if j ∈ blk g T 1 then β₁ else 0)
  have hterm : ∀ A ∈ (St' n L x).powerset,
      ee (β₀ * (Di n g T 0 (phi n L x A) : ℝ) + β₁ * (Di n g T 1 (phi n L x A) : ℝ)) =
      ee (∑ j ∈ St' n L x, θ j * (2 * (if j ∈ A then 1 else 0) - 1)) := by
    intro A _
    rw [Di_phi hx'.2 A h0L, Di_phi hx'.2 A h1L]
    congr 1
    push_cast
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [θ]
    split_ifs <;> push_cast <;> ring
  rw [sum_congr rfl hterm, subset_sum]
  simp_rw [ee_add_ee_neg]
  rw [← Complex.ofReal_prod]
  congr 1
  rw [prod_mul_distrib, prod_const]
  have hcos : ∀ j ∈ St' n L x, Real.cos (2 * π * θ j) =
      (if j ∈ blk g T 0 then Real.cos (2 * π * β₀) else 1) *
        (if j ∈ blk g T 1 then Real.cos (2 * π * β₁) else 1) := by
    intro j _
    simp only [θ]
    by_cases h0 : j ∈ blk g T 0 <;> by_cases h1 : j ∈ blk g T 1
    · exact (blk_disj h0 h1).elim
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
  rw [prod_congr rfl hcos, prod_mul_distrib, prod_ite, prod_ite]
  simp only [prod_const, one_pow, mul_one]
  unfold kst Mb
  ring

theorem normsq_ee_sub_one (x : ℝ) : ‖ee x - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * π * x) := by
  unfold ee
  rw [show (2 * (π : ℂ) * Complex.I * x) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * x)]

/-- The squared remainder `|e(αD₀) - 1|² |e(αD₁) - 1|²`. -/
noncomputable def Wt (n g T : ℕ) (α : ℝ) (u : ℕ) : ℝ :=
  ‖ee (α * (Di n g T 0 u : ℝ)) - 1‖ ^ 2 * ‖ee (α * (Di n g T 1 u : ℝ)) - 1‖ ^ 2

theorem one_sub_pow_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (M : ℕ) :
    0 ≤ 1 - c ^ M ∧ 1 - c ^ M ≤ M * (1 - c) := by
  refine ⟨by linarith [pow_le_one₀ h0 h1 (n := M)], ?_⟩
  have := one_add_mul_le_pow (a := c - 1) (by linarith) M
  rw [show 1 + (c - 1) = c by ring] at this
  linarith

/-- **One class**: `Σ_{u in the class} |e(αD₀)-1|²|e(αD₁)-1|² ≤ 2^k (2πα)⁴ (g+T)²` for `|α| ≤ 1/4`. -/
theorem class_Wt {g T x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ D5EveryGRH2.Oset n)
    (h1L : aW g T 1 + g + T ≤ L) {α : ℝ} (hα : |α| ≤ 1 / 4) :
    ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x), Wt n g T α u ≤
      2 ^ kst n L x * ((2 * π * α) ^ 4 * ((g + T : ℕ) : ℝ) ^ 2) := by
  set C := (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)
  have hre : ∀ β₀ β₁ : ℝ, ∑ u ∈ C, Real.cos (2 * π * (β₀ * (Di n g T 0 u : ℝ) + β₁ * (Di n g T 1 u : ℝ))) =
      2 ^ kst n L x * Real.cos (2 * π * β₀) ^ Mb n L g T 0 x * Real.cos (2 * π * β₁) ^ Mb n L g T 1 x := by
    intro β₀ β₁
    have h := congrArg Complex.re (class_char (g := g) (T := T) hnL hL hx h1L β₀ β₁)
    rw [Complex.re_sum, Complex.ofReal_re] at h
    rw [← h]
    exact sum_congr rfl fun u _ => (D5TheoremG.re_ee _).symm
  have hW : ∀ u, Wt n g T α u = 4 - 4 * Real.cos (2 * π * (α * (Di n g T 0 u : ℝ) + 0 * (Di n g T 1 u : ℝ)))
      - 4 * Real.cos (2 * π * (0 * (Di n g T 0 u : ℝ) + α * (Di n g T 1 u : ℝ)))
      + 2 * Real.cos (2 * π * (α * (Di n g T 0 u : ℝ) + α * (Di n g T 1 u : ℝ)))
      + 2 * Real.cos (2 * π * (α * (Di n g T 0 u : ℝ) + (-α) * (Di n g T 1 u : ℝ))) := by
    intro u
    unfold Wt
    rw [normsq_ee_sub_one, normsq_ee_sub_one]
    set a := 2 * π * (α * (Di n g T 0 u : ℝ))
    set b := 2 * π * (α * (Di n g T 1 u : ℝ))
    have e1 : 2 * π * (α * (Di n g T 0 u : ℝ) + 0 * (Di n g T 1 u : ℝ)) = a := by simp [a]
    have e2 : 2 * π * (0 * (Di n g T 0 u : ℝ) + α * (Di n g T 1 u : ℝ)) = b := by simp [b]
    have e3 : 2 * π * (α * (Di n g T 0 u : ℝ) + α * (Di n g T 1 u : ℝ)) = a + b := by simp [a, b]; ring
    have e4 : 2 * π * (α * (Di n g T 0 u : ℝ) + (-α) * (Di n g T 1 u : ℝ)) = a - b := by
      simp [a, b]; ring
    rw [e1, e2, e3, e4, Real.cos_add, Real.cos_sub]
    ring
  rw [sum_congr rfl fun u _ => hW u]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const]
  rw [hre, hre, hre, hre]
  have hcard : C.card = 2 ^ kst n L x := by
    simp only [C]
    rw [Oclass_eq hnL hL hx, card_image_of_injOn (phi_injOn x), card_powerset]; rfl
  rw [hcard]
  simp only [mul_zero, Real.cos_zero, one_pow, mul_one, mul_neg, Real.cos_neg]
  set c := Real.cos (2 * π * α)
  have hc0 : 0 ≤ c := by
    apply Real.cos_nonneg_of_mem_Icc; constructor <;>
      nlinarith [abs_le.1 hα, Real.pi_pos]
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hcc : 1 - c ≤ (2 * π * α) ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * π * α)]
  obtain ⟨p0, q0⟩ := one_sub_pow_le hc0 hc1 (Mb n L g T 0 x)
  obtain ⟨p1, q1⟩ := one_sub_pow_le hc0 hc1 (Mb n L g T 1 x)
  have hM0 : (Mb n L g T 0 x : ℝ) ≤ ((g + T : ℕ) : ℝ) := by exact_mod_cast Mb_le n L g T 0 x
  have hM1 : (Mb n L g T 1 x : ℝ) ≤ ((g + T : ℕ) : ℝ) := by exact_mod_cast Mb_le n L g T 1 x
  have h2k : (0 : ℝ) ≤ 2 ^ kst n L x := by positivity
  have hkey : 4 * ((1 - c ^ Mb n L g T 0 x) * (1 - c ^ Mb n L g T 1 x)) ≤
      (2 * π * α) ^ 4 * ((g + T : ℕ) : ℝ) ^ 2 := by
    have hs : 0 ≤ (2 * π * α) ^ 2 := sq_nonneg _
    have a0 : 1 - c ^ Mb n L g T 0 x ≤ ((g + T : ℕ) : ℝ) * ((2 * π * α) ^ 2 / 2) :=
      q0.trans (mul_le_mul hM0 hcc (by linarith) (by positivity))
    have a1 : 1 - c ^ Mb n L g T 1 x ≤ ((g + T : ℕ) : ℝ) * ((2 * π * α) ^ 2 / 2) :=
      q1.trans (mul_le_mul hM1 hcc (by linarith) (by positivity))
    have := mul_le_mul a0 a1 p1 (by positivity)
    nlinarith
  have : (2 : ℝ) ^ kst n L x * 4 - 4 * (2 ^ kst n L x * c ^ Mb n L g T 0 x) -
      4 * (2 ^ kst n L x * c ^ Mb n L g T 1 x) +
      2 * (2 ^ kst n L x * c ^ Mb n L g T 0 x * c ^ Mb n L g T 1 x) +
      2 * (2 ^ kst n L x * c ^ Mb n L g T 0 x * c ^ Mb n L g T 1 x) =
      2 ^ kst n L x * (4 * ((1 - c ^ Mb n L g T 0 x) * (1 - c ^ Mb n L g T 1 x))) := by ring
  rw [nsmul_eq_mul]
  push_cast at hkey this ⊢
  rw [this]
  exact mul_le_mul_of_nonneg_left hkey h2k

theorem card_Oset_le {n L : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) :
    ((D5EveryGRH2.Oset n).card : ℝ) ≤ 2 ^ L / 2 := by
  have h : (D5EveryGRH2.Oset n).card ≤ 2 ^ (L - 1) := by
    have := card_le_card_of_injOn (fun u => u / 2) (s := D5EveryGRH2.Oset n) (t := range (2 ^ (L - 1)))
      (fun u hu => by
        have hu' := mem_filter.1 (mem_coe.1 hu)
        rw [mem_range] at hu'
        rw [mem_coe, mem_range]
        show u / 2 < _
        have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
        omega)
      (fun u hu v hv huv => by
        have hu' := mem_filter.1 (mem_coe.1 hu)
        have hv' := mem_filter.1 (mem_coe.1 hv)
        simp only at huv; omega)
    simpa using this
  have h2 : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h2]
  have : ((D5EveryGRH2.Oset n).card : ℝ) ≤ 2 ^ (L - 1) := by exact_mod_cast h
  linarith

/-- **All odd `u ≤ n`**: `Σ |e(αD₀)-1|²|e(αD₁)-1|² ≤ (2^L/2) (2πα)⁴ (g+T)²`. -/
theorem Oset_Wt {g T : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (h1L : aW g T 1 + g + T ≤ L) {α : ℝ}
    (hα : |α| ≤ 1 / 4) :
    ∑ u ∈ D5EveryGRH2.Oset n, Wt n g T α u ≤ 2 ^ L / 2 * ((2 * π * α) ^ 4 * ((g + T : ℕ) : ℝ) ^ 2) := by
  classical
  set K := (2 * π * α) ^ 4 * ((g + T : ℕ) : ℝ) ^ 2
  have hK : 0 ≤ K := by positivity
  rw [← sum_fiberwise_of_maps_to (g := ckey n L) (t := (D5EveryGRH2.Oset n).image (ckey n L))
      (fun u hu => mem_image_of_mem _ hu)]
  have hcl : ∀ b ∈ (D5EveryGRH2.Oset n).image (ckey n L),
      ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = b), Wt n g T α u ≤
        ((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = b)).card * K := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    have hcard : ((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)).card =
        2 ^ kst n L x := by
      rw [Oclass_eq hnL hL hx, card_image_of_injOn (phi_injOn x), card_powerset]; rfl
    rw [hcard]; push_cast
    exact class_Wt hnL hL hx h1L hα
  refine (sum_le_sum hcl).trans ?_
  rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise (fun u hu => mem_image_of_mem _ hu)]
  exact mul_le_mul_of_nonneg_right (card_Oset_le hnL hL) hK

/-! ### `Ψ` and the four functions of the expansion (`r = 2`) -/

open Classical in
theorem PsiC_eq (n L g T u : ℕ) :
    PsiC n L 2 g T u = if ¬ InE n 2 g T u ∧ carry n u L = 0 then 1 else 0 := by
  unfold PsiC; congr

theorem PsiC_01 (n L g T u : ℕ) : PsiC n L 2 g T u = 0 ∨ PsiC n L 2 g T u = 1 := by
  classical
  rw [PsiC_eq]; split_ifs <;> simp

theorem norm_PsiC_le (n L g T u : ℕ) : ‖PsiC n L 2 g T u‖ ≤ 1 := by
  rcases PsiC_01 n L g T u with h | h <;> rw [h] <;> simp

/-- With `Ψ ∈ {0, 1}`: `Ψ e(α(D_out + D_x)) = Ψ e(α(Re(ΨD_out) + Re(ΨD_x)))`. -/
theorem PsiC_mul_ee (n L g T u : ℕ) (α : ℝ) (a b : ℤ) :
    PsiC n L 2 g T u * ee (α * ((a : ℝ) + b)) =
      PsiC n L 2 g T u * ee (α * ((PsiC n L 2 g T u * (a : ℂ)).re + (PsiC n L 2 g T u * (b : ℂ)).re)) := by
  rcases PsiC_01 n L g T u with h | h <;> rw [h] <;> simp

/-- A function of `Ψ`, `ΨD_out`, `ΨD_x` ignores a window when these do. -/
theorem ign_comb {L a g : ℕ} {P Q R : ℕ → ℂ} (α : ℝ) (hP : D5EveryGRH.IgnoresWindow L a g P)
    (hQ : D5EveryGRH.IgnoresWindow L a g Q) (hR : D5EveryGRH.IgnoresWindow L a g R) :
    D5EveryGRH.IgnoresWindow L a g (fun u => P u * ee (α * ((Q u).re + (R u).re))) := by
  intro u u' hu hu' h1 h2
  simp only [hP u u' hu hu' h1 h2, hQ u u' hu hu' h1 h2, hR u u' hu hu' h1 h2]

theorem ign_const_zero {L a g : ℕ} : D5EveryGRH.IgnoresWindow L a g (fun _ => (0 : ℂ)) :=
  fun _ _ _ _ _ _ => rfl

open ArithmeticFunction

/-- `Δ(H) = Σ_{u<2^L} Λ(u) H(u) - 2 Σ_{u<2^L odd} H(u)`. -/
noncomputable def Delta (L : ℕ) (H : ℕ → ℂ) : ℂ :=
  ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * H u - 2 * ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), H u

theorem Delta_congr {L : ℕ} {H H' : ℕ → ℂ} (h : ∀ u < 2 ^ L, H u = H' u) : Delta L H = Delta L H' := by
  unfold Delta
  rw [sum_congr rfl fun u hu => by rw [h u (mem_range.1 hu)],
    sum_congr rfl fun u hu => h u (mem_range.1 (mem_filter.1 hu).1)]

theorem Delta_comb (L : ℕ) (A B C G : ℕ → ℂ) :
    Delta L (fun u => A u + B u - C u + G u) = Delta L A + Delta L B - Delta L C + Delta L G := by
  unfold Delta
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

/-- The function `Ψ e(α(Re Q + Re R))` of the expansion. -/
noncomputable def FF (n L g T : ℕ) (α : ℝ) (Q R : ℕ → ℂ) (u : ℕ) : ℂ :=
  PsiC n L 2 g T u * ee (α * ((Q u).re + (R u).re))

/-- `ΨD_out`, `ΨD_i` as complex functions. -/
noncomputable def PQ (n L g T : ℕ) : ℕ → ℂ := fun u => PsiC n L 2 g T u * (Dout n L 2 g T u : ℂ)
noncomputable def PR (n L g T i : ℕ) : ℕ → ℂ := fun u => PsiC n L 2 g T u * (Di n g T i u : ℂ)

/-- The remainder `G = Ψ e(αD_out) (e(αD₀) - 1)(e(αD₁) - 1)`. -/
noncomputable def Gr (n L g T : ℕ) (α : ℝ) (u : ℕ) : ℂ :=
  PsiC n L 2 g T u * ee (α * (Dout n L 2 g T u : ℝ)) * (ee (α * (Di n g T 0 u : ℝ)) - 1) *
    (ee (α * (Di n g T 1 u : ℝ)) - 1)

/-- **The expansion** (proof of `prop:e2a-csr`, `r = 2`): for `u < 2^L`,
`Ψ e(αD) = F_{0} + F_{1} - F_∅ + G`. -/
theorem expansion {n L g T : ℕ} (hnL : n < 2 ^ L) (hL : 1 + 2 * (g + T) ≤ L) (α : ℝ) {u : ℕ}
    (hu : u < 2 ^ L) :
    PsiC n L 2 g T u * ee (α * (D5TheoremG.Dz n u : ℝ)) =
      FF n L g T α (PQ n L g T) (PR n L g T 0) u + FF n L g T α (PQ n L g T) (PR n L g T 1) u -
        FF n L g T α (PQ n L g T) (fun _ => 0) u + Gr n L g T α u := by
  classical
  unfold FF PQ PR Gr
  rcases PsiC_01 n L g T u with h | h
  · rw [h]; simp
  · rw [h]
    have h' := h
    rw [PsiC_eq] at h'
    split_ifs at h' with hc
    · have hun : u ≤ n := (chain_a_le_iff hu hnL).2 hc.2
      rw [coalesce_c_decomp hnL hun hL, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
      simp only [one_mul, Complex.intCast_re, Complex.zero_re, add_zero]
      push_cast
      simp only [mul_add, ee_add]
      ring
    · exact absurd h' (by norm_num)

open Classical in
theorem PsiC_ite {n L g T u : ℕ} (hnL : n < 2 ^ L) (hL : 1 + 2 * (g + T) ≤ L) (hu : u < 2 ^ L) :
    PsiC n L 2 g T u = if u < n ∧ ¬ InE n 2 g T u then 1 else 0 := by
  classical
  rw [PsiC_eq]
  have hnE : InE n 2 g T n := (coalesce_a n L 2 g T (by norm_num) hL).2
  have hc : carry n u L = 0 ↔ u ≤ n := (chain_a_le_iff hu hnL).symm
  by_cases h1 : u < n
  · by_cases h2 : InE n 2 g T u
    · simp [h2]
    · simp [h1, h2, hc.2 h1.le]
  · by_cases h3 : u = n
    · subst h3; simp [hnE]
    · have : ¬ carry n u L = 0 := fun h => by have := hc.1 h; omega
      simp [h1, this]

/-- `#E(n)` among `u < 2^L` (`r = 2`). -/
noncomputable def Ecard (n L g T : ℕ) : ℕ :=
  by classical exact ((range (2 ^ L)).filter (fun u => InE n 2 g T u)).card

theorem Dz_cast (n u : ℕ) : ((D5TheoremG.Dz n u : ℤ) : ℝ) = (s u : ℝ) - s (n - u) := by
  simp [D5TheoremG.Dz]

/-- **The exceptional set** (proof of `prop:e2a-csr`, first sentence): replacing `S_n - S_{n,odd}`
by `Δ(Ψ e(αD))` costs at most `(L + 2) #E(n)`. -/
theorem exc_bound {n L g T : ℕ} (hnL : n < 2 ^ L) (hL : 1 + 2 * (g + T) ≤ L) (α : ℝ) :
    ‖(Sn n α - D5EveryGRH.Sodd n α) -
        Delta L (fun u => PsiC n L 2 g T u * ee (α * (D5TheoremG.Dz n u : ℝ)))‖ ≤
      ((L : ℝ) + 2) * Ecard n L g T := by
  classical
  set eD : ℕ → ℂ := fun u => ee (α * (D5TheoremG.Dz n u : ℝ))
  have hnX : n ≤ 2 ^ L := hnL.le
  -- the two sums with `Ψ`
  have hP : ∀ f : ℕ → ℂ, ∀ p : ℕ → Prop, [DecidablePred p] →
      ∑ u ∈ (range (2 ^ L)).filter p, f u * PsiC n L 2 g T u =
        ∑ u ∈ ((range n).filter p).filter (fun u => ¬ InE n 2 g T u), f u := by
    intro f p _
    rw [sum_congr rfl fun u hu => by
      rw [PsiC_ite hnL hL (mem_range.1 (mem_filter.1 hu).1), mul_ite, mul_one, mul_zero]]
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext u; simp only [mem_filter, mem_range]; constructor
    · rintro ⟨⟨-, hp⟩, h1, h2⟩; exact ⟨⟨h1, hp⟩, h2⟩
    · rintro ⟨⟨h1, hp⟩, h2⟩; exact ⟨⟨by omega, hp⟩, h1, h2⟩
  have hS : Sn n α = ∑ u ∈ range n, (Λ u : ℂ) * eD u := by
    unfold Sn; simp only [eD, Dz_cast]
  have hO : D5EveryGRH.Sodd n α = 2 * ∑ u ∈ (range n).filter (fun u => u % 2 = 1), eD u := by
    unfold D5EveryGRH.Sodd; simp only [eD, Dz_cast]
  have hD : Delta L (fun u => PsiC n L 2 g T u * eD u) =
      ∑ u ∈ ((range n).filter (fun _ => True)).filter (fun u => ¬ InE n 2 g T u), (Λ u : ℂ) * eD u -
        2 * ∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ InE n 2 g T u), eD u := by
    unfold Delta
    have h1 := hP (fun u => (Λ u : ℂ) * eD u) (fun _ => True)
    have h2 := hP eD (fun u => u % 2 = 1)
    have hT : (range (2 ^ L)).filter (fun _ => True) = range (2 ^ L) :=
      filter_true_of_mem (fun _ _ => trivial)
    rw [hT] at h1
    have e1 : ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * (PsiC n L 2 g T u * eD u) =
        ∑ u ∈ range (2 ^ L), (Λ u : ℂ) * eD u * PsiC n L 2 g T u :=
      sum_congr rfl fun u _ => by ring
    have e2 : ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), PsiC n L 2 g T u * eD u =
        ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), eD u * PsiC n L 2 g T u :=
      sum_congr rfl fun u _ => by ring
    rw [e1, e2, h1, h2]
  have hTn : (range n).filter (fun _ => True) = range n := filter_true_of_mem (fun _ _ => trivial)
  rw [hD, hS, hO, hTn]
  rw [← sum_filter_add_sum_filter_not (range n) (fun u => ¬ InE n 2 g T u),
    ← sum_filter_add_sum_filter_not ((range n).filter (fun u => u % 2 = 1)) (fun u => ¬ InE n 2 g T u)]
  set E := (range (2 ^ L)).filter (fun u => InE n 2 g T u)
  have hEc : (Ecard n L g T : ℝ) = E.card := by unfold Ecard; congr
  rw [hEc]
  have hE1 : (range n).filter (fun u => ¬ ¬ InE n 2 g T u) ⊆ E := by
    intro u hu; simp only [mem_filter, mem_range, not_not, E] at hu ⊢; exact ⟨by omega, hu.2⟩
  have hE2 : ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ ¬ InE n 2 g T u) ⊆ E := by
    intro u hu; simp only [mem_filter, mem_range, not_not, E] at hu ⊢; exact ⟨by omega, hu.2⟩
  have hb1 : ‖∑ u ∈ (range n).filter (fun u => ¬ ¬ InE n 2 g T u), (Λ u : ℂ) * eD u‖ ≤ L * E.card := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ u ∈ (range n).filter (fun u => ¬ ¬ InE n 2 g T u), ‖(Λ u : ℂ) * eD u‖ ≤ L := by
      intro u hu
      rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg]
      have hu' : u < 2 ^ L := by simp at hu; omega
      refine (D5EveryGRH.vonMangoldt_le_logB hu').trans ?_
      push_cast; rw [Real.log_pow]
      have := Real.log_two_lt_d9
      have : (0 : ℝ) ≤ L := by positivity
      nlinarith
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hE1) (by positivity)
  have hb2 : ‖∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ ¬ InE n 2 g T u), eD u‖
      ≤ E.card := by
    refine (norm_sum_le _ _).trans ?_
    simp only [eD, norm_ee, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card hE2
  set a := ∑ u ∈ (range n).filter (fun u => ¬ InE n 2 g T u), (Λ u : ℂ) * eD u
  set b := ∑ u ∈ (range n).filter (fun u => ¬ ¬ InE n 2 g T u), (Λ u : ℂ) * eD u
  set c := ∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ InE n 2 g T u), eD u
  set d := ∑ u ∈ ((range n).filter (fun u => u % 2 = 1)).filter (fun u => ¬ ¬ InE n 2 g T u), eD u
  have : a + b - 2 * (c + d) - (a - 2 * c) = b - 2 * d := by ring
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith

/-- **The three proper-subset terms**, by Proposition `prop:e2a-gap` (`D5EveryGRH.prop_gap`). -/
theorem gap_FF {C_P : ℝ} (hP : D5EveryGRH.Pra2 C_P) {n L g T : ℕ} (hL2 : 2 ≤ L) (hg : 1 ≤ g)
    (hL : 1 + 2 * (g + T) ≤ L) (α : ℝ) {i : ℕ} (hi : i < 2) {R : ℕ → ℂ}
    (hR : D5EveryGRH.IgnoresWindow L (aW g T i) g R) :
    ‖Delta L (FF n L g T α (PQ n L g T) R)‖ ≤
      2 * D5EveryGRH.CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3) := by
  obtain ⟨hΨ, hQ, -⟩ := coalesce_b (n := n) hi hL
  have hign := ign_comb α hΨ hQ hR
  have hiL : aW g T i + g ≤ L := by
    have := aW_disj (g := g) (T := T) (i := i) (i' := 2) hi
    have h2 : aW g T 2 = 1 + 2 * (g + T) := rfl
    omega
  have h1 : 1 ≤ aW g T i := by unfold aW; omega
  exact D5EveryGRH.prop_gap hP hL2 h1 hg hiL _ (fun u _ => by
    unfold FF; rw [norm_mul, norm_ee, mul_one]; exact norm_PsiC_le n L g T u) hign

theorem normsq_Gr_le (n L g T : ℕ) (α : ℝ) (u : ℕ) : ‖Gr n L g T α u‖ ^ 2 ≤ Wt n g T α u := by
  unfold Gr Wt
  rw [norm_mul, norm_mul, norm_mul, norm_ee, mul_one]
  have h := norm_PsiC_le n L g T u
  have h0 := norm_nonneg (PsiC n L 2 g T u)
  have a := norm_nonneg (ee (α * (Di n g T 0 u : ℝ)) - 1)
  have b := norm_nonneg (ee (α * (Di n g T 1 u : ℝ)) - 1)
  have : ‖PsiC n L 2 g T u‖ ^ 2 ≤ 1 := by nlinarith
  calc (‖PsiC n L 2 g T u‖ * ‖ee (α * (Di n g T 0 u : ℝ)) - 1‖ * ‖ee (α * (Di n g T 1 u : ℝ)) - 1‖) ^ 2
      = ‖PsiC n L 2 g T u‖ ^ 2 * (‖ee (α * (Di n g T 0 u : ℝ)) - 1‖ ^ 2 *
          ‖ee (α * (Di n g T 1 u : ℝ)) - 1‖ ^ 2) := by ring
    _ ≤ 1 * (‖ee (α * (Di n g T 0 u : ℝ)) - 1‖ ^ 2 * ‖ee (α * (Di n g T 1 u : ℝ)) - 1‖ ^ 2) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := one_mul _

theorem norm_Gr_le (n L g T : ℕ) (α : ℝ) (u : ℕ) : ‖Gr n L g T α u‖ ≤ 4 := by
  unfold Gr
  rw [norm_mul, norm_mul, norm_mul, norm_ee, mul_one]
  have h := norm_PsiC_le n L g T u
  have a : ‖ee (α * (Di n g T 0 u : ℝ)) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_ee]; norm_num)
  have b : ‖ee (α * (Di n g T 1 u : ℝ)) - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [norm_ee]; norm_num)
  have := norm_nonneg (PsiC n L 2 g T u)
  have := norm_nonneg (ee (α * (Di n g T 0 u : ℝ)) - 1)
  have := norm_nonneg (ee (α * (Di n g T 1 u : ℝ)) - 1)
  calc _ ≤ 1 * 2 * 2 := mul_le_mul (mul_le_mul h a (by positivity) (by norm_num)) b (by positivity)
        (by norm_num)
    _ = 4 := by norm_num

theorem Gr_zero {n L g T : ℕ} (hnL : n < 2 ^ L) (hL : 1 + 2 * (g + T) ≤ L) (α : ℝ) {u : ℕ}
    (hu : u < 2 ^ L) (hun : n ≤ u) : Gr n L g T α u = 0 := by
  classical
  unfold Gr; rw [PsiC_ite hnL hL hu, if_neg (by omega)]; simp

theorem le_of_sq_le {P B : ℝ} (hB : 0 ≤ B) (h : P ^ 2 ≤ B ^ 2) : P ≤ B := by
  nlinarith [sq_nonneg (P - B), sq_nonneg (P + B)]

/-- **The remainder term** of `prop:e2a-csr` (`r = 2`): by Cauchy–Schwarz on the primes and on the
odd integers, with `Σ_{odd u ≤ n} |G|² ≤ (2^L/2)(2πα)⁴(g+T)²` (`Oset_Wt`, the conditional
independence of the blocks), and the even prime powers. -/
theorem remainder_bound {n L g T : ℕ} (hnL : n < 2 ^ L) (hL : 1 + 2 * (g + T) ≤ L) (hL13 : 13 ≤ L)
    {α : ℝ} (hα : |α| ≤ 1 / 4) :
    ‖Delta L (Gr n L g T α)‖ ≤
      2 ^ L * Real.sqrt L * ((2 * π * α) ^ 2 * ((g + T : ℕ) : ℝ)) +
        2 ^ L * ((2 * π * α) ^ 2 * ((g + T : ℕ) : ℝ)) + 4 * (L + 1) := by
  classical
  set O := D5EveryGRH2.Oset n
  set κ := (2 * π * α) ^ 2 * ((g + T : ℕ) : ℝ)
  have hκ : 0 ≤ κ := by positivity
  set X : ℝ := 2 ^ L
  have hX : 0 ≤ X := by positivity
  have h1L : aW g T 1 + g + T ≤ L := by
    have := aW_disj (g := g) (T := T) (i := 1) (i' := 2) (by norm_num)
    have h2 : aW g T 2 = 1 + 2 * (g + T) := rfl
    omega
  have hSW : ∑ u ∈ O, ‖Gr n L g T α u‖ ^ 2 ≤ X / 2 * κ ^ 2 := by
    have := Oset_Wt (g := g) (T := T) hnL (by omega) h1L hα
    have hk : (2 * π * α) ^ 4 * ((g + T : ℕ) : ℝ) ^ 2 = κ ^ 2 := by simp only [κ]; ring
    rw [hk] at this
    exact (sum_le_sum fun u _ => normsq_Gr_le n L g T α u).trans this
  have hO : O ⊆ (range (2 ^ L)).filter (fun u => u % 2 = 1) := by
    intro u hu; simp only [O, D5EveryGRH2.Oset, mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, hu.2⟩
  have hout : ∀ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), u ∉ O → Gr n L g T α u = 0 := by
    intro u hu hnO
    simp only [O, D5EveryGRH2.Oset, mem_filter, mem_range, not_and] at hu hnO
    exact Gr_zero hnL hL α hu.1 (by by_contra h; exact hnO (by omega) hu.2)
  have hodd : ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), Gr n L g T α u =
      ∑ u ∈ O, Gr n L g T α u := (sum_subset hO hout).symm
  have hoddΛ : ∑ u ∈ (range (2 ^ L)).filter (fun u => u % 2 = 1), (Λ u : ℂ) * Gr n L g T α u =
      ∑ u ∈ O, (Λ u : ℂ) * Gr n L g T α u :=
    (sum_subset hO fun u hu hnO => by rw [hout u hu hnO, mul_zero]).symm
  -- (c) primes
  set P := ∑ u ∈ O, Λ u * ‖Gr n L g T α u‖
  have hP0 : 0 ≤ P := sum_nonneg fun u _ => mul_nonneg vonMangoldt_nonneg (norm_nonneg _)
  have hΛsq : ∑ u ∈ O, (Λ u) ^ 2 ≤ 7 / 6 * (2 ^ L * L) := by
    refine le_trans ?_ (D3Carries.sum_vonMangoldt_sq_le_seven_sixths hL13)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro u hu; simp only [O, D5EveryGRH2.Oset, mem_filter, mem_range, mem_Icc] at hu ⊢
    constructor <;> omega
  have hPsq : P ^ 2 ≤ (X * Real.sqrt L * κ) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq O (fun u => Λ u) (fun u => ‖Gr n L g T α u‖)
    have hL0 : (0 : ℝ) ≤ L := by positivity
    calc P ^ 2 ≤ (∑ u ∈ O, Λ u ^ 2) * ∑ u ∈ O, ‖Gr n L g T α u‖ ^ 2 := h
      _ ≤ (7 / 6 * (X * L)) * (X / 2 * κ ^ 2) :=
          mul_le_mul hΛsq hSW (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ ≤ X ^ 2 * L * κ ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg (sq_nonneg X) hL0) (sq_nonneg κ)]
      _ = (X * Real.sqrt L * κ) ^ 2 := by
          rw [show (X * Real.sqrt L * κ) ^ 2 = X ^ 2 * (Real.sqrt L) ^ 2 * κ ^ 2 by ring,
            Real.sq_sqrt hL0]
  have hP := le_of_sq_le (by positivity) hPsq
  -- (d) odd integers
  set Q := ∑ u ∈ O, ‖Gr n L g T α u‖
  have hQsq : Q ^ 2 ≤ (X / 2 * κ) ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℝ)) (fun u => ‖Gr n L g T α u‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    have hc := card_Oset_le (n := n) (L := L) hnL (by omega)
    calc Q ^ 2 ≤ (O.card : ℝ) * ∑ u ∈ O, ‖Gr n L g T α u‖ ^ 2 := h
      _ ≤ (X / 2) * (X / 2 * κ ^ 2) := mul_le_mul hc hSW (sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)
      _ = (X / 2 * κ) ^ 2 := by ring
  have hQ := le_of_sq_le (by positivity) hQsq
  -- (e) even
  have heven : ‖∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), (Λ u : ℂ) * Gr n L g T α u‖ ≤
      4 * (L + 1) := by
    refine (norm_sum_le _ _).trans ?_
    have hs : ∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), ‖(Λ u : ℂ) * Gr n L g T α u‖ ≤
        ∑ u ∈ (range (2 * 2 ^ L)).filter (fun u => u % 2 = 0), 4 * Λ u := by
      refine (sum_le_sum fun u _ => ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ =>
        mul_nonneg (by norm_num) vonMangoldt_nonneg)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
        nlinarith [norm_Gr_le n L g T α u, vonMangoldt_nonneg (n := u)]
      · intro u hu; simp only [mem_filter, mem_range] at hu ⊢; omega
    refine hs.trans ?_
    rw [← mul_sum]
    have := D5EveryGRH.even_vonMangoldt_sum L
    have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ L := by positivity
    nlinarith
  -- assemble
  unfold Delta
  rw [← sum_filter_add_sum_filter_not (range (2 ^ L)) (fun u => u % 2 = 1), hoddΛ, hodd]
  have hnP : ‖∑ u ∈ O, (Λ u : ℂ) * Gr n L g T α u‖ ≤ P := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  have hnQ : ‖∑ u ∈ O, Gr n L g T α u‖ ≤ Q := norm_sum_le _ _
  calc _ ≤ ‖∑ u ∈ O, (Λ u : ℂ) * Gr n L g T α u +
          ∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), (Λ u : ℂ) * Gr n L g T α u‖ +
        ‖2 * ∑ u ∈ O, Gr n L g T α u‖ := norm_sub_le _ _
    _ ≤ (P + 4 * (L + 1)) + 2 * Q := by
        rw [norm_mul, Complex.norm_ofNat]
        have := norm_add_le (∑ u ∈ O, (Λ u : ℂ) * Gr n L g T α u)
          (∑ u ∈ (range (2 ^ L)).filter (fun u => ¬ u % 2 = 1), (Λ u : ℂ) * Gr n L g T α u)
        linarith
    _ ≤ _ := by simp only [X] at hP hQ; nlinarith

/-- **Proposition `prop:e2a-csr` with `r = 2`, `E_gap` from Proposition `prop:e2a-gap`** (D5 §13):
for `n < 2^L`, `L ≥ 13`, `g ≥ 1`, `1 + 2(g+T) ≤ L`, `|α| ≤ 1/4`,
`|S_n(α) - S_{n,odd}(α)| ≤ 3·2C_G L 2^L 2^{-g/3} + 2^L(√L + 1)(2πα)²(g+T) + 4(L+1) + 2(L+2)2^{L-T}`.
The paper's form has `(2^r - 1)E_gap`, `(0.61√L + 1)X(2π|α|√(g+T))^r`, `r(L ln 2 + 2)X2^{-T}` and
`(2^r+2)L ln 2`; the constants here are slightly different (`√L` for `0.61√L`, `L + 2` for
`L ln 2 + 2`, `4(L+1)` for `6L ln 2`), which does not matter for an existential `L₀`. -/
theorem csr2 {C_P : ℝ} (hP : D5EveryGRH.Pra2 C_P) {n L g T : ℕ} (hnL : n < 2 ^ L) (hL13 : 13 ≤ L)
    (hg : 1 ≤ g) (hL : 1 + 2 * (g + T) ≤ L) {α : ℝ} (hα : |α| ≤ 1 / 4) :
    ‖Sn n α - D5EveryGRH.Sodd n α‖ ≤
      3 * (2 * D5EveryGRH.CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3)) +
      (2 ^ L * Real.sqrt L * ((2 * π * α) ^ 2 * ((g + T : ℕ) : ℝ)) +
        2 ^ L * ((2 * π * α) ^ 2 * ((g + T : ℕ) : ℝ)) + 4 * (L + 1)) +
      ((L : ℝ) + 2) * (2 * 2 ^ (L - T)) := by
  have hexc := exc_bound (g := g) (T := T) hnL hL α
  have hE : (Ecard n L g T : ℝ) ≤ 2 * 2 ^ (L - T) := by
    have := (coalesce_a n L 2 g T (by norm_num) hL).1
    unfold Ecard; exact_mod_cast this
  have hD : Delta L (fun u => PsiC n L 2 g T u * ee (α * (D5TheoremG.Dz n u : ℝ))) =
      Delta L (FF n L g T α (PQ n L g T) (PR n L g T 0)) +
        Delta L (FF n L g T α (PQ n L g T) (PR n L g T 1)) -
        Delta L (FF n L g T α (PQ n L g T) (fun _ => 0)) + Delta L (Gr n L g T α) := by
    rw [← Delta_comb]; exact Delta_congr fun u hu => expansion hnL hL α hu
  obtain ⟨-, -, h3⟩ := coalesce_b (n := n) (L := L) (i := 1) (by norm_num) hL
  obtain ⟨-, -, h3'⟩ := coalesce_b (n := n) (L := L) (i := 0) (by norm_num) hL
  have g1 := gap_FF hP (n := n) (by omega) hg hL α (i := 1) (by norm_num) (R := PR n L g T 0) (h3 0 (by norm_num))
  have g2 := gap_FF hP (n := n) (by omega) hg hL α (i := 0) (by norm_num) (R := PR n L g T 1) (h3' 1 (by norm_num))
  have g3 := gap_FF hP (n := n) (by omega) hg hL α (i := 0) (by norm_num) (R := fun _ => 0)
    ign_const_zero
  have hR := remainder_bound (g := g) (T := T) hnL hL hL13 hα
  have hL0 : (0 : ℝ) ≤ L + 2 := by positivity
  have hEx := mul_le_mul_of_nonneg_left hE hL0
  set Z := Delta L (fun u => PsiC n L 2 g T u * ee (α * (D5TheoremG.Dz n u : ℝ)))
  have : Sn n α - D5EveryGRH.Sodd n α = ((Sn n α - D5EveryGRH.Sodd n α) - Z) + Z := by ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have hZ : ‖Z‖ ≤ 3 * (2 * D5EveryGRH.CG C_P * L * (2 ^ L : ℝ) * (2 : ℝ) ^ (-(g : ℝ) / 3)) +
      (2 ^ L * Real.sqrt L * ((2 * π * α) ^ 2 * ((g + T : ℕ) : ℝ)) +
        2 ^ L * ((2 * π * α) ^ 2 * ((g + T : ℕ) : ℝ)) + 4 * (L + 1)) := by
    rw [hD]
    have t1 := norm_add_le (Delta L (FF n L g T α (PQ n L g T) (PR n L g T 0)) +
        Delta L (FF n L g T α (PQ n L g T) (PR n L g T 1)) -
        Delta L (FF n L g T α (PQ n L g T) (fun _ => 0))) (Delta L (Gr n L g T α))
    have t2 := norm_sub_le (Delta L (FF n L g T α (PQ n L g T) (PR n L g T 0)) +
        Delta L (FF n L g T α (PQ n L g T) (PR n L g T 1)))
        (Delta L (FF n L g T α (PQ n L g T) (fun _ => 0)))
    have t3 := norm_add_le (Delta L (FF n L g T α (PQ n L g T) (PR n L g T 0)))
        (Delta L (FF n L g T α (PQ n L g T) (PR n L g T 1)))
    linarith
  linarith

theorem CG_nonneg (C_P : ℝ) : 0 ≤ D5EveryGRH.CG C_P := by
  unfold D5EveryGRH.CG; positivity

-- A long chain of real inequalities in one declaration: the default heartbeat budget is too small.
set_option maxHeartbeats 2000000 in
/-- **Peak 0, pointwise in relative form**: with `ℓ = ⌊log₂ L⌋`, `g = 9ℓ`, `T = 2ℓ`, `r = 2`, for
`L` large in the explicit sense below and `|α| ≤ η = 210 (ln L / L)^{1/2}`,
`840 ln L · |S_n(α) - S_{n,odd}(α)| ≤ ε 2^L`. -/
theorem peak0_rel {C_P : ℝ} (hP : D5EveryGRH.Pra2 C_P) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (h7 : 10 ^ 7 ≤ n.size) (hlog : Real.log n.size / n.size < min 1e-7 (ε / 80640))
    (hpow : (n.size : ℝ) ^ 3 / 2 ^ n.size < min (1 / 8) (ε / 26880))
    (hlog6 : Real.log n.size ^ 6 / n.size < (ε / (4 * 65197440000)) ^ 2)
    (hbig : 161280 * D5EveryGRH.CG C_P / ε ≤ n.size)
    {α : ℝ} (hα : |α| ≤ D5TheoremG.eta 210 n.size) :
    840 * Real.log n.size * ‖Sn n α - D5EveryGRH.Sodd n α‖ ≤ ε * 2 ^ n.size := by
  set L := n.size with hLdef
  set ℓ := Nat.log 2 L with hℓdef
  set c := D5EveryGRH.CG C_P
  have hc0 : 0 ≤ c := CG_nonneg C_P
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog1 : Real.log L / L < 1e-7 := lt_of_lt_of_le hlog (min_le_left _ _)
  have hlog2 : Real.log L / L < ε / 80640 := lt_of_lt_of_le hlog (min_le_right _ _)
  have hpow1 : (L : ℝ) ^ 3 / 2 ^ L < 1 / 8 := lt_of_lt_of_le hpow (min_le_left _ _)
  have hpow2 : (L : ℝ) ^ 3 / 2 ^ L < ε / 26880 := lt_of_lt_of_le hpow (min_le_right _ _)
  obtain ⟨hη1, -, -⟩ := D5EveryGRH2.middle_large h7 hlog1 hpow1
  set η := D5TheoremG.eta 210 L
  have hη0 : 0 ≤ η := D5TheoremG.eta_nonneg L
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hα4 : |α| ≤ 1 / 4 := by nlinarith
  -- logarithms
  set lg := Real.log L
  have hl1 : 1 ≤ lg := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlL : lg ≤ L := by linarith [Real.log_le_sub_one_of_pos hLpos]
  -- `ℓ`
  have hL0 : L ≠ 0 := by omega
  have h2ℓ : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 hL0
  have h2ℓ' : L < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have h2ℓR : (L : ℝ) / 2 ≤ 2 ^ ℓ := by
    have : (L : ℝ) < 2 ^ (ℓ + 1) := by exact_mod_cast h2ℓ'
    rw [pow_succ] at this; linarith
  have hℓl : (ℓ : ℝ) ≤ 2 * lg := by
    have h := Real.log_le_log (by positivity) (show ((2 ^ ℓ : ℕ) : ℝ) ≤ L by exact_mod_cast h2ℓ)
    push_cast at h; rw [Real.log_pow] at h
    have := Real.log_two_gt_d9
    nlinarith
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlsmall : lg ≤ 1e-7 * L := by rw [div_lt_iff₀ hLpos] at hlog1; linarith
  have hgT : 1 + 2 * (9 * ℓ + 2 * ℓ) ≤ L := by
    have : (1 : ℝ) + 2 * (9 * ℓ + 2 * ℓ) ≤ L := by nlinarith
    exact_mod_cast this
  -- the pointwise bound of `prop:e2a-csr`
  have hcsr := csr2 hP (Nat.lt_size_self n) (by omega) (by omega : 1 ≤ 9 * ℓ) hgT hα4
  set X : ℝ := 2 ^ L
  have hXpos : 0 < X := by positivity
  -- term 1
  have hrp : (2 : ℝ) ^ (-((9 * ℓ : ℕ) : ℝ) / 3) = 1 / ((2 : ℝ) ^ ℓ) ^ 3 := by
    rw [show -((9 * ℓ : ℕ) : ℝ) / 3 = -((3 * ℓ : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, ← pow_mul, one_div]; ring_nf
  have hL3 : (L : ℝ) ^ 3 / 8 ≤ ((2 : ℝ) ^ ℓ) ^ 3 := by
    have hL2 : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
    have := pow_le_pow_left₀ hL2 h2ℓR 3
    rw [div_pow] at this; norm_num at this; linarith
  have ht1 : 3 * (2 * c * L * X * (2 : ℝ) ^ (-((9 * ℓ : ℕ) : ℝ) / 3)) ≤ 48 * c * X / L ^ 2 := by
    rw [hrp]
    have hp : 0 < ((2 : ℝ) ^ ℓ) ^ 3 := by positivity
    rw [show 3 * (2 * c * L * X * (1 / ((2 : ℝ) ^ ℓ) ^ 3)) = 6 * c * L * X / ((2 : ℝ) ^ ℓ) ^ 3 by ring,
      div_le_div_iff₀ hp (by positivity)]
    have : 6 * c * L * X * L ^ 2 * 8 ≤ 48 * c * X * (L ^ 3) := by nlinarith [mul_nonneg hc0 hXpos.le]
    nlinarith [mul_le_mul_of_nonneg_left hL3 (by positivity : (0 : ℝ) ≤ 48 * c * X)]
  -- term 2
  have hηsq : η ^ 2 = 210 ^ 2 * (lg / L) := D5TheoremG.eta_sq L
  have hα2 : (2 * π * α) ^ 2 ≤ 4 * π ^ 2 * η ^ 2 := by
    have : α ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    have e : (2 * π * α) ^ 2 = 4 * π ^ 2 * α ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have hκ : (2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ) ≤ 40 * 44100 * 22 * lg ^ 2 / L := by
    push_cast
    have h1 : (2 * π * α) ^ 2 ≤ 40 * 44100 * lg / L := by
      rw [hηsq] at hα2
      have : π ^ 2 ≤ 10 := by
        have hp := Real.pi_lt_d2; have hp0 := Real.pi_pos
        calc π ^ 2 = π * π := sq π
          _ ≤ 3.15 * 3.15 := mul_le_mul hp.le hp.le hp0.le (by norm_num)
          _ ≤ 10 := by norm_num
      calc (2 * π * α) ^ 2 ≤ 4 * π ^ 2 * (210 ^ 2 * (lg / L)) := hα2
        _ ≤ 4 * 10 * (210 ^ 2 * (lg / L)) := by
            have : 0 ≤ 210 ^ 2 * (lg / L) := by positivity
            nlinarith
        _ = 40 * 44100 * lg / L := by ring
    have h2 : (9 * (ℓ : ℝ) + 2 * ℓ) ≤ 22 * lg := by linarith
    calc (2 * π * α) ^ 2 * (9 * (ℓ : ℝ) + 2 * ℓ) ≤ (40 * 44100 * lg / L) * (22 * lg) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 40 * 44100 * 22 * lg ^ 2 / L := by ring
  have hsq1 : 1 ≤ Real.sqrt L := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hκ0 : 0 ≤ (2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ) := by positivity
  have ht2 : X * Real.sqrt L * ((2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ)) +
      X * ((2 * π * α) ^ 2 * (((9 * ℓ + 2 * ℓ : ℕ)) : ℝ)) ≤
      2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L) := by
    have h1 := mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ X * Real.sqrt L)
    have h2 := mul_le_mul_of_nonneg_left hsq1 (mul_nonneg hXpos.le hκ0)
    linarith
  -- term 4
  have hT : (2 : ℝ) ^ (L - 2 * ℓ) ≤ 4 * X / L ^ 2 := by
    have hTL : 2 * ℓ ≤ L := by omega
    have he : (2 : ℝ) ^ (L - 2 * ℓ) * ((2 : ℝ) ^ ℓ) ^ 2 = X := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hL2 : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
    have hsq : ((L : ℝ) / 2) ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ hL2 h2ℓR 2
    rw [le_div_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (L - 2 * ℓ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsq h0
    rw [he] at h1
    have e2 : (2 : ℝ) ^ (L - 2 * ℓ) * ((L : ℝ) / 2) ^ 2 = (2 : ℝ) ^ (L - 2 * ℓ) * (L : ℝ) ^ 2 / 4 := by ring
    rw [e2] at h1
    linarith
  have ht4 : ((L : ℝ) + 2) * (2 * (2 : ℝ) ^ (L - 2 * ℓ)) ≤ 24 * X / L := by
    have := mul_le_mul_of_nonneg_left hT (by positivity : (0 : ℝ) ≤ 2 * ((L : ℝ) + 2))
    have h3 : 2 * ((L : ℝ) + 2) * (4 * X / L ^ 2) ≤ 24 * X / L := by
      rw [show 2 * ((L : ℝ) + 2) * (4 * X / L ^ 2) = 8 * ((L : ℝ) + 2) * X / L ^ 2 by ring,
        div_le_div_iff₀ (by positivity) hLpos]
      have hh : (L : ℝ) + 2 ≤ 3 * L := by linarith
      have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 8 * X * L)
      have e : 24 * X * (L : ℝ) ^ 2 = 8 * X * L * (3 * L) := by ring
      rw [e]; linarith
    linarith
  -- assemble the pointwise bound
  have hB : ‖Sn n α - D5EveryGRH.Sodd n α‖ ≤ 48 * c * X / L ^ 2 +
      2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L) + 4 * (L + 1) + 24 * X / L := by
    push_cast at hcsr
    push_cast at ht1 ht2 ht4
    linarith [hcsr]
  have hlg0 : 0 ≤ lg := by linarith
  have hρ : 0 ≤ 840 * lg := by positivity
  -- each term against `ε X / 4`
  have e1 : 840 * lg * (48 * c * X / L ^ 2) ≤ ε * X / 4 := by
    have hcL : 161280 * c ≤ ε * L := by rw [div_le_iff₀ hε] at hbig; linarith
    have a : 840 * lg * (48 * c * X / L ^ 2) = 40320 * c * X * lg / L ^ 2 := by ring
    rw [a, div_le_iff₀ (by positivity)]
    have b : 40320 * c * X * lg ≤ 40320 * c * X * L := mul_le_mul_of_nonneg_left hlL (by positivity)
    have b2 : 40320 * c * X * L * 4 ≤ ε * L * X * L := by
      have := mul_le_mul_of_nonneg_right hcL (by positivity : (0 : ℝ) ≤ X * L)
      linarith
    have e : ε * X / 4 * (L : ℝ) ^ 2 = ε * L * X * L / 4 := by ring
    rw [e]; linarith
  have e2 : 840 * lg * (2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L)) ≤ ε * X / 4 := by
    set k := ε / (4 * 65197440000)
    have hk : 0 < k := by positivity
    have h6 : lg ^ 6 ≤ (k * Real.sqrt L) ^ 2 := by
      rw [div_lt_iff₀ hLpos] at hlog6
      rw [mul_pow, Real.sq_sqrt hLpos.le]; linarith
    have h3 : lg ^ 3 ≤ k * Real.sqrt L := by
      apply le_of_sq_le (by positivity); rw [← pow_mul]; exact h6
    have hs : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
    have a : 840 * lg * (2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L)) =
        65197440000 * X * (lg ^ 3 * Real.sqrt L) / L := by ring
    rw [a, div_le_iff₀ hLpos]
    have b : lg ^ 3 * Real.sqrt L ≤ k * Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
    rw [mul_assoc k, hs] at b
    have b2 := mul_le_mul_of_nonneg_left b (by positivity : (0 : ℝ) ≤ 65197440000 * X)
    have e : 65197440000 * X * (k * L) = ε * X / 4 * L := by simp only [k]; field_simp
    linarith
  have e3 : 840 * lg * (4 * ((L : ℝ) + 1)) ≤ ε * X / 4 := by
    have h1 : 26880 * (L : ℝ) ^ 3 ≤ ε * X := by
      rw [div_lt_iff₀ hXpos] at hpow2; linarith
    have h2 : 840 * lg * (4 * ((L : ℝ) + 1)) ≤ 6720 * (L : ℝ) ^ 3 := by
      have a : lg * ((L : ℝ) + 1) ≤ L * (2 * L) := mul_le_mul hlL (by linarith) (by positivity) (by positivity)
      have b : (L : ℝ) * (2 * L) * 1 ≤ L * (2 * L) * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
  have e4 : 840 * lg * (24 * X / L) ≤ ε * X / 4 := by
    rw [div_lt_iff₀ hLpos] at hlog2
    have a : 840 * lg * (24 * X / L) = 20160 * X * lg / L := by ring
    rw [a, div_le_iff₀ hLpos]
    have := mul_le_mul_of_nonneg_left hlog2.le (by positivity : (0 : ℝ) ≤ 20160 * X)
    have e : 20160 * X * (ε / 80640 * L) = ε * X / 4 * L := by ring
    linarith
  have hBm := mul_le_mul_of_nonneg_left hB hρ
  have : 840 * lg * (48 * c * X / L ^ 2 + 2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L) +
      4 * (L + 1) + 24 * X / L) = 840 * lg * (48 * c * X / L ^ 2) +
      840 * lg * (2 * X * Real.sqrt L * (40 * 44100 * 22 * lg ^ 2 / L)) +
      840 * lg * (4 * ((L : ℝ) + 1)) + 840 * lg * (24 * X / L) := by ring
  linarith

/-- **Peak 0 of the error budget, from [Pra]** (D5 §13, proof of `thm:e2a-every`, item 1: Proposition
`prop:e2a-csr`, here with `r = 2` and Proposition `prop:e2a-gap` in place of `prop:e2a-ramp`,
integrated over `|α| ≤ η`). This is `D5EveryGRH2.Peak0Small`. -/
theorem peak0Small_of_Pra (hPra : D5EveryGRH.Pra) : D5EveryGRH2.Peak0Small := by
  obtain ⟨C_P, hP⟩ := D5EveryGRH.pra2_of_pra hPra
  intro ε hε
  have ev : ∀ᶠ L : ℕ in Filter.atTop, 10 ^ 7 ≤ L ∧ Real.log L / L < min 1e-7 (ε / 80640) ∧
      (L : ℝ) ^ 3 / 2 ^ L < min (1 / 8) (ε / 26880) ∧
      Real.log L ^ 6 / L < (ε / (4 * 65197440000)) ^ 2 ∧
      ⌈161280 * D5EveryGRH.CG C_P / ε⌉₊ ≤ L := by
    filter_upwards [Filter.eventually_ge_atTop (10 ^ 7),
      D5TheoremG.eventually_log_pow_div 1 (lt_min (by norm_num : (0 : ℝ) < 1e-7) (by positivity : (0 : ℝ) < ε / 80640)),
      D5TheoremG.eventually_pow_div_two_pow (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (by positivity : (0 : ℝ) < ε / 26880)),
      D5TheoremG.eventually_log_pow_div 6 (by positivity : (0 : ℝ) < (ε / (4 * 65197440000)) ^ 2),
      Filter.eventually_ge_atTop ⌈161280 * D5EveryGRH.CG C_P / ε⌉₊] with L h1 h2 h3 h4 h5
    exact ⟨h1, by simpa only [pow_one] using h2, h3, h4, h5⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn => ?_⟩
  obtain ⟨h7, hlog, hpow, hlog6, hbig⟩ := hL₀ _ hn
  have hbig' : 161280 * D5EveryGRH.CG C_P / ε ≤ n.size := (Nat.le_ceil _).trans (by exact_mod_cast hbig)
  set L := n.size with hLdef
  set η := D5TheoremG.eta 210 L
  set lg := Real.log L
  have hLr : (10 : ℝ) ^ 7 ≤ L := by exact_mod_cast h7
  have hLpos : (0 : ℝ) < L := by linarith
  have hlg1 : 1 ≤ lg := by
    rw [show (1 : ℝ) = Real.log (Real.exp 1) by simp]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hX : (0 : ℝ) < 2 ^ L := by positivity
  have hC : ∀ α ∈ Set.uIoc (-η) η, ‖D5EveryGRH2.fErr n α‖ ≤ ε * 2 ^ L / (840 * lg) := by
    intro α hα
    have hη0 : 0 ≤ η := D5TheoremG.eta_nonneg L
    rw [Set.uIoc_of_le (by linarith)] at hα
    have habs : |α| ≤ η := abs_le.2 ⟨hα.1.le, hα.2⟩
    have h := peak0_rel hP hε h7 hlog hpow hlog6 hbig' habs
    rw [le_div_iff₀ (by positivity)]
    have hf : ‖D5EveryGRH2.fErr n α‖ ≤ ‖Sn n α - D5EveryGRH.Sodd n α‖ := by
      unfold D5EveryGRH2.fErr
      rw [Real.norm_eq_abs, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
    nlinarith [mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ 840 * lg)]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hC
  rw [Real.norm_eq_abs] at hI
  refine hI.trans ?_
  -- `2η / (840 lg) ≤ 1/(2√L)` and `2^L ≤ 2n`
  have hη : η ≤ 210 * lg / Real.sqrt L := by
    simp only [η, D5TheoremG.eta]
    rw [Real.sqrt_div' _ hLpos.le, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc Real.sqrt lg ≤ Real.sqrt (lg ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = lg := Real.sqrt_sq (by linarith)
  have hη0 : 0 ≤ η := D5TheoremG.eta_nonneg L
  have hlen : |η - -η| = 2 * η := by rw [abs_of_nonneg (by linarith)]; ring
  rw [hlen]
  have hn2 : (2 : ℝ) ^ L ≤ 2 * n := by
    have : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast D5TheoremG.two_pow_pred_le_size (by omega)
    have e : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    linarith
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have key : ε * 2 ^ L / (840 * lg) * (2 * η) ≤ ε * 2 ^ L / (840 * lg) * (2 * (210 * lg / Real.sqrt L)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : ε * 2 ^ L / (840 * lg) * (2 * (210 * lg / Real.sqrt L)) = ε * 2 ^ L / (2 * Real.sqrt L) := by
    field_simp; ring
  rw [e] at key
  refine key.trans ?_
  rw [div_le_div_iff₀ (by positivity) hsL]
  nlinarith [mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ ε * Real.sqrt L)]

/-- **Theorem `thm:e2a-every` from [Pra], [RS] and the Peak-½ budget**: `OddCount`, the middle
band and Peak 0 are proved; only `PeakHalfSmall` (Case 1 by Proposition B′ and Lemma A′, Case 2 by
Proposition `prop:e2a-cs1`) remains a hypothesis. -/
theorem theorem_e2a_every_of_peakHalf (hPra : D5EveryGRH.Pra) (hh : D5EveryGRH2.PeakHalfSmall)
    (hRS : D5TheoremJ.RSpsiTheta) : D5EveryGRH.TheoremE2aEvery :=
  D5EveryGRH2.theorem_e2a_every_of_peaks (peak0Small_of_Pra hPra) hh hRS

end DigitSums.D5EveryGRH3

#print axioms DigitSums.D5EveryGRH3.class_char
#print axioms DigitSums.D5EveryGRH3.Oset_Wt
#print axioms DigitSums.D5EveryGRH3.exc_bound
#print axioms DigitSums.D5EveryGRH3.remainder_bound
#print axioms DigitSums.D5EveryGRH3.csr2
#print axioms DigitSums.D5EveryGRH3.peak0_rel
#print axioms DigitSums.D5EveryGRH3.peak0Small_of_Pra
#print axioms DigitSums.D5EveryGRH3.theorem_e2a_every_of_peakHalf
