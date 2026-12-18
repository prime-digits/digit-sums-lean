import DigitSums.H4P.HL.C_T7b
import DigitSums.H4P.HL.C_L1b
import DigitSums.H4P.HL.C_U6

/-!
# Node T7c (Duet C): the minor-arc piece against a decaying kernel

Blueprint node **T7c** (paper v3, line 353; `BLUEPRINT.md` §1c), first bullet of the proof of
`lem:parseval-collapse`: "Integrating `β` first using `eq:all-center-L2` at scale `V`
(… the rapid decay of `K_{N'}` reduces to a rapidly decaying sum of arcs of length `1/V`) gives
`sup_α ∫_{𝔪} |f̂(β)|² K_{N'}(β − α) dβ ≪ X L^{-A}`."

Formalized here:
* `kernel_weighted_le` (abstract core): if `G ≥ 0` is continuous, `E` measurable,
  `∫_{[t, t+1/V] ∩ E} G ≤ ε` for **every** arc of length `1/V` (`V ≥ 1`), and
  `0 ≤ K(ξ) ≤ C (1 + V‖ξ‖)^{-2}` is continuous, then for every `α`
  `∫_{[α-1/2, α+1/2] ∩ E} G(β) K(β − α) dβ ≤ 4 C ε`
  (a unit period around `α`; the arcs `[α + j/V, α + (j+1)/V)` carry weight `(1+|j|)^{-2}`);
* `measurableSet_majorArcs`, `measurableSet_minorArcs`: the arcs of `SpecHL` are Borel;
* `minor_kernel_bound`: **T7c** for `S(α) = ∑_{X<n≤2X} Λ(n) e(nα)` (`SpecHL.S`) and the kernel
  `K_{N'}` of node T7b (`C.kernel`, any smooth `ψ` vanishing off `[-2,2]`): under
  `AllCenterL2 θ` (`θ ≥ 0`), for every `A, δ > 0` there are `b, D > 0` and `C` with
  `∫_{[α-1/2, α+1/2] ∩ 𝔪_{b,D}} |S(β)|² K_{N'}(β − α) dβ ≤ C X (log X)^{-A}`
  for all `X ≥ 2`, all `N' ∈ [X^{θ+δ}, X]` and all `α`.

Round 2:
* `W_rescale`: the exact `W`-rescaling identity
  `∑_{m∈s, m≡b (W)} c(m) e(((m−b)/W)β) = W^{-1} ∑_{j<W} e(−b(β+j)/W) ∑_{m∈s} c(m) e(m(β+j)/W)`
  (so `∑_n Λ(Wn+b) e(nβ)` is a combination of `S((β+j)/W)`, `j < W`: the rescaled arcs);
* `W_rescale_sq_le`: `|…|² ≤ W^{-1} ∑_{j<W} |∑_m c(m) e(m(β+j)/W)|²` (Cauchy–Schwarz in `j`);
* `parseval_shift`: `∫_0^1 |∑ a(n) e(n(α−γ))|² = ∑|a(n)|²`;
* `minor_double_bound`: the final multiplication: under `AllCenterL2 θ`,
  `∫_0^1 |f̂(α−γ)|² (∫_{[α−½,α+½]∩𝔪} |S(β)|² K_{N'}(β−α) dβ) dα ≤ C X (log X)^{-A} ∑|a(n)|²`
  for every trigonometric polynomial `f̂` and shift `γ`.
* `W_rescale_arc`: the integrated form with the change of variables `β ↦ (β+j)/W`: an arc
  `[t, t+ℓ]` of the rescaled torus is controlled by the `W` arcs `[(t+j)/W, (t+ℓ+j)/W]` of
  length `ℓ/W` of the original sum (`∫_t^{t+ℓ} |f̂_W|² ≤ ∑_{j<W} ∫_{(t+j)/W}^{(t+ℓ+j)/W} |S|²`).
Still not formalized: the replacement of the paper's `𝔪'_{b,D}` (not defined in `SpecHL`) by the
preimages of `𝔪_{b,D}` inside these arcs (only whole arcs are treated).
-/

open Finset MeasureTheory

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

/-! ### Measurability of the arcs -/

lemma measurable_distZ : Measurable distZ := by
  have h1 : Measurable (fun t : ℝ => ((round t : ℤ) : ℝ)) := by
    simp_rw [round_eq]
    exact measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.add_const _))
  unfold distZ
  exact continuous_abs.measurable.comp (measurable_id.sub h1)

theorem measurableSet_majorArcs (X b D : ℝ) : MeasurableSet (majorArcs X b D) := by
  have : majorArcs X b D = ⋃ q : ℕ, ⋃ a : ℤ,
      ({_α : ℝ | 1 ≤ q ∧ (q : ℝ) ≤ Real.log X ^ b ∧ Int.gcd a q = 1} ∩
        {α : ℝ | distZ (α - a / q) ≤ Real.log X ^ D / X}) := by
    ext α; simp only [majorArcs, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨q, h1, h2, a, h3, h4⟩; exact ⟨q, a, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨q, a, ⟨h1, h2, h3⟩, h4⟩; exact ⟨q, h1, h2, a, h3, h4⟩
  rw [this]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_le (measurable_distZ.comp (measurable_id.sub_const _)) measurable_const)

theorem measurableSet_minorArcs (X b D : ℝ) : MeasurableSet (minorArcs X b D) :=
  (measurableSet_majorArcs X b D).compl

/-! ### The weights -/

lemma distZ_eq_abs (x : ℝ) (hx : |x| ≤ 1 / 2) : distZ x = |x| := by
  unfold distZ
  apply le_antisymm
  · simpa using round_le x 0
  · by_cases h : round x = 0
    · rw [h]; simp
    · have h1 : (1 : ℝ) ≤ |((round x : ℤ) : ℝ)| := by
        have : (1 : ℤ) ≤ |round x| := Int.one_le_abs h
        exact_mod_cast this
      have h2 : |((round x : ℤ) : ℝ)| ≤ |x - round x| + |x| := by
        calc |((round x : ℤ) : ℝ)| = |-(x - round x) + x| := by ring_nf
          _ ≤ |-(x - round x)| + |x| := abs_add_le _ _
          _ = |x - round x| + |x| := by rw [abs_neg]
      linarith

/-- The weight of the arc `[α + j/V, α + (j+1)/V)`. -/
noncomputable def wt (j : ℤ) : ℝ := ((1 + (if 0 ≤ j then (j : ℝ) else -(j : ℝ) - 1)) ^ 2)⁻¹

lemma wt_nonneg (j : ℤ) : 0 ≤ wt j := by
  unfold wt; split_ifs with h
  · have : (0 : ℝ) ≤ j := by exact_mod_cast h
    positivity
  · have : (j : ℝ) ≤ -1 := by
      have : j ≤ -1 := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ -(j : ℝ) - 1 := by linarith
    positivity

lemma sum_wt_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Ico (-(M : ℤ)) M, wt j + 2 / (M : ℝ) ≤ 4 := by
  induction M, hM using Nat.le_induction with
  | base => 
    have : Ico (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0} := by decide
    rw [this, sum_pair (by decide)]
    simp [wt]; norm_num
  | succ M hM ih =>
    have hset : Ico (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M : ℤ) + 1)) (insert (M : ℤ) (Ico (-(M : ℤ)) M)) := by
      ext j; simp only [mem_Ico, mem_insert]; push_cast; omega
    rw [hset, sum_insert (by simp), sum_insert (by simp)]
    have h1 : wt (-((M : ℤ) + 1)) = (((M : ℝ) + 1) ^ 2)⁻¹ := by
      unfold wt; rw [if_neg (by omega)]; push_cast; ring_nf
    have h2 : wt (M : ℤ) = (((M : ℝ) + 1) ^ 2)⁻¹ := by
      unfold wt; rw [if_pos (by omega)]; push_cast; ring_nf
    rw [h1, h2]
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have e1 : 2 / (M : ℝ) - 2 / ((M : ℝ) + 1) = 2 / ((M : ℝ) * ((M : ℝ) + 1)) := by
      field_simp; ring
    have e2 : 2 * (((M : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / ((M : ℝ) * ((M : ℝ) + 1)) := by
      rw [← div_eq_mul_inv]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    push_cast
    linarith

/-! ### The abstract lemma -/

/-- **T7c, abstract core.** -/
theorem kernel_weighted_le (G K : ℝ → ℝ) (E : Set ℝ) (hE : MeasurableSet E)
    (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x) (hK : Continuous K) (V C ε : ℝ) (hV : 1 ≤ V)
    (hC : 0 ≤ C) (hKd : ∀ ξ, K ξ ≤ C * ((1 + V * distZ ξ) ^ 2)⁻¹)
    (harc : ∀ t, ∫ β in Set.Icc t (t + 1 / V) ∩ E, G β ≤ ε) (α : ℝ) :
    ∫ β in Set.Icc (α - 1 / 2) (α + 1 / 2) ∩ E, G β * K (β - α) ≤ 4 * C * ε := by
  have hV0 : 0 < V := by linarith
  set M : ℕ := ⌈V / 2⌉₊ + 1 with hM
  set Ω := Set.Icc (α - 1 / 2) (α + 1 / 2) ∩ E with hΩ
  set P : ℤ → Set ℝ := fun j => Set.Ico (α + j / V) (α + (j + 1) / V) ∩ Ω with hP
  have hΩm : MeasurableSet Ω := measurableSet_Icc.inter hE
  have hPm : ∀ j, MeasurableSet (P j) := fun j => measurableSet_Ico.inter hΩm
  have hGK : Continuous (fun β => G β * K (β - α)) := hG.mul (hK.comp (continuous_sub_right α))
  have hint : ∀ S ⊆ Set.Icc (α - 1 / 2) (α + 1 / 2), IntegrableOn (fun β => G β * K (β - α)) S :=
    fun S hS => hGK.integrableOn_Icc.mono_set hS
  have hintG : ∀ S ⊆ Set.Icc (α - 1 / 2) (α + 1 / 2), IntegrableOn G S :=
    fun S hS => hG.integrableOn_Icc.mono_set hS
  have hPsub : ∀ j, P j ⊆ Set.Icc (α - 1 / 2) (α + 1 / 2) :=
    fun j β hβ => hβ.2.1
  -- floor index
  have hfloor : ∀ j : ℤ, ∀ β ∈ Set.Ico (α + j / V) (α + (j + 1) / V), ⌊(β - α) * V⌋ = j := by
    intro j β hβ
    rw [Int.floor_eq_iff]
    obtain ⟨h1, h2⟩ := hβ
    constructor
    · have : (j : ℝ) / V ≤ β - α := by linarith
      rwa [div_le_iff₀ hV0] at this
    · have : β - α < ((j : ℝ) + 1) / V := by linarith
      rwa [lt_div_iff₀ hV0] at this
  have hunion : Ω = ⋃ j ∈ Ico (-(M : ℤ)) M, P j := by
    ext β
    simp only [Set.mem_iUnion, mem_Ico, hP, Set.mem_inter_iff, exists_prop]
    constructor
    · intro hβ
      refine ⟨⌊(β - α) * V⌋, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hβ⟩
      · have hb : -(V / 2) ≤ (β - α) * V := by
          have := hβ.1.1; nlinarith
        have hc : -(⌈V / 2⌉₊ : ℝ) ≤ (β - α) * V := le_trans (by linarith [Nat.le_ceil (V / 2)]) hb
        have : (-(M : ℤ) : ℝ) ≤ (β - α) * V := by
          rw [hM]; push_cast; linarith
        exact Int.le_floor.mpr (by exact_mod_cast this)
      · have hb : (β - α) * V ≤ V / 2 := by
          have := hβ.1.2; nlinarith
        have : (β - α) * V < ((M : ℤ) : ℝ) := by
          rw [hM]; push_cast; linarith [Nat.le_ceil (V / 2)]
        exact Int.floor_lt.mpr this
      · have := Int.floor_le ((β - α) * V)
        have h' : (⌊(β - α) * V⌋ : ℝ) / V ≤ β - α := by rw [div_le_iff₀ hV0]; exact this
        linarith
      · have := Int.lt_floor_add_one ((β - α) * V)
        have : β - α < ((⌊(β - α) * V⌋ : ℝ) + 1) / V := by rwa [lt_div_iff₀ hV0]
        linarith
    · rintro ⟨j, _, _, hβ⟩; exact hβ
  have hdisj : Set.Pairwise (↑(Ico (-(M : ℤ)) M)) (Function.onFun Disjoint P) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro β hβi hβj
    exact hij ((hfloor i β hβi.1).symm.trans (hfloor j β hβj.1))
  rw [hunion, integral_biUnion_finset _ (fun j _ => hPm j) hdisj
    (fun j _ => hint _ (hPsub j))]
  -- each piece
  have hpiece : ∀ j : ℤ, ∫ β in P j, G β * K (β - α) ≤ C * wt j * ε := by
    intro j
    have hKb : ∀ β ∈ P j, G β * K (β - α) ≤ G β * (C * wt j) := by
      intro β hβ
      apply mul_le_mul_of_nonneg_left _ (hG0 β)
      refine (hKd (β - α)).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC
      have habs : |β - α| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hβ.2.1.1, hβ.2.1.2]
      rw [distZ_eq_abs _ habs]
      unfold wt
      have hm0 : 0 ≤ (if 0 ≤ j then (j : ℝ) else -(j : ℝ) - 1) := by
        split_ifs with h
        · exact_mod_cast h
        · have : (j : ℝ) ≤ -1 := by
            have : j ≤ -1 := by omega
            exact_mod_cast this
          linarith
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have hβ1 := hβ.1.1
      have hβ2 := hβ.1.2
      split_ifs with h
      · have hj : (0 : ℝ) ≤ j := by exact_mod_cast h
        have : (j : ℝ) / V ≤ β - α := by linarith
        rw [div_le_iff₀ hV0] at this
        rw [abs_of_nonneg (by nlinarith)]; nlinarith
      · have hj : (j : ℝ) ≤ -1 := by
          have : j ≤ -1 := by omega
          exact_mod_cast this
        have : β - α < ((j : ℝ) + 1) / V := by linarith
        rw [lt_div_iff₀ hV0] at this
        rw [abs_of_neg (by nlinarith)]; nlinarith
    calc ∫ β in P j, G β * K (β - α) ≤ ∫ β in P j, G β * (C * wt j) :=
          setIntegral_mono_on (hint _ (hPsub j)) ((hintG _ (hPsub j)).mul_const _) (hPm j) hKb
      _ = C * wt j * ∫ β in P j, G β := by rw [integral_mul_const]; ring
      _ ≤ C * wt j * ε := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (wt_nonneg j))
          refine le_trans ?_ (harc (α + j / V))
          apply setIntegral_mono_set
          · exact (hG.integrableOn_Icc).mono_set Set.inter_subset_left
          · exact Filter.Eventually.of_forall (fun β => hG0 β)
          · apply Filter.Eventually.of_forall
            intro β hβ
            refine ⟨⟨hβ.1.1, ?_⟩, hβ.2.2⟩
            have := hβ.1.2
            have : α + ((j : ℝ) + 1) / V = α + j / V + 1 / V := by ring
            linarith
  have hε : 0 ≤ ε := le_trans (setIntegral_nonneg (measurableSet_Icc.inter hE)
    (fun β _ => hG0 β)) (harc 0)
  have hM1 : 1 ≤ M := by omega
  calc ∑ j ∈ Ico (-(M : ℤ)) M, ∫ β in P j, G β * K (β - α)
      ≤ ∑ j ∈ Ico (-(M : ℤ)) M, C * wt j * ε := sum_le_sum (fun j _ => hpiece j)
    _ = C * ε * ∑ j ∈ Ico (-(M : ℤ)) M, wt j := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ C * ε * 4 := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hε)
        have := sum_wt_le M hM1
        have : 0 ≤ 2 / (M : ℝ) := by positivity
        linarith
    _ = 4 * C * ε := by ring

/-! ### Instantiation: `S` and the kernel of T7b -/

lemma continuous_S (X : ℝ) : Continuous (fun α => S X α) := by
  unfold S
  exact continuous_finsetSum _ (fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))

lemma continuous_kernel (ψ : ℝ → ℝ) (N' : ℝ) : Continuous (kernel ψ N') := by
  unfold kernel kerSum kerSumW
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_const.mul
  exact continuous_finsetSum _ (fun m _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))

/-- **T7c.** Under `AllCenterL2 θ` (`θ ≥ 0`), for a smooth `ψ` vanishing off `[-2,2]` and every
`A, δ > 0`, there are `b, D > 0` and `C` such that for all `X ≥ 2`, `N' ∈ [X^{θ+δ}, X]` and `α`:
`∫_{[α-1/2, α+1/2] ∩ 𝔪_{b,D}} |S(β)|² K_{N'}(β − α) dβ ≤ C X (log X)^{-A}`. -/
theorem minor_kernel_bound (θ : ℝ) (hθ : 0 ≤ θ) (hL2 : AllCenterL2 θ) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : ∀ x, 2 < |x| → ψ x = 0)
    (A : ℝ) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ N' : ℝ, X ^ (θ + δ) ≤ N' →
      N' ≤ X → ∀ α : ℝ,
        ∫ β in Set.Icc (α - 1 / 2) (α + 1 / 2) ∩ minorArcs X b D,
            ‖S X β‖ ^ 2 * kernel ψ N' (β - α)
          ≤ C * X * Real.log X ^ (-A) := by
  obtain ⟨b, D, hb, hD, C₀, hC₀⟩ := hL2 A hA δ hδ
  obtain ⟨Cψ, hCψ⟩ := kernel_decay ψ hψ hsupp 2
  set Cψ' := max Cψ 0 with hCψ'
  refine ⟨b, D, hb, hD, 4 * Cψ' * C₀, ?_⟩
  intro X hX N' hN1 hN2 α
  have hN' : 1 ≤ N' := by
    have : (1 : ℝ) ≤ X ^ (θ + δ) := Real.one_le_rpow (by linarith) (by linarith)
    linarith
  have key := kernel_weighted_le (fun β => ‖S X β‖ ^ 2) (kernel ψ N') (minorArcs X b D)
    (measurableSet_minorArcs X b D) ((continuous_S X).norm.pow 2) (fun _ => by positivity)
    (continuous_kernel ψ N') N' Cψ' (C₀ * X * Real.log X ^ (-A)) hN' (le_max_right _ _)
    (fun ξ => (hCψ N' hN' ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by
        have : 0 ≤ distZ ξ := abs_nonneg _
        positivity)))
    (fun t => hC₀ X hX N' hN1 hN2 t) α
  calc _ ≤ 4 * Cψ' * (C₀ * X * Real.log X ^ (-A)) := key
    _ = 4 * Cψ' * C₀ * X * Real.log X ^ (-A) := by ring

/-! ### Round 2: `W`-rescaling and the final Parseval multiplication -/

/-- **T7c, `W`-rescaling (exact).** For coefficients `c` on a finite set `s`, `W ≥ 1` and a
residue `b`, the sum over the progression `m ≡ b (mod W)` in the rescaled variable
`n = (m − b)/W`,
`∑_{m ∈ s, m ≡ b} c(m) e(((m − b)/W) β)`, equals
`W^{-1} ∑_{j<W} e(−b(β+j)/W) ∑_{m∈s} c(m) e(m(β+j)/W)`.
With `c = Λ`, `s = (X, 2X]` this writes `∑_n Λ(Wn+b) e(nβ)` through `S((β + j)/W)`: a point `β`
of the rescaled torus corresponds to the `W` points `(β + j)/W` of the original one. -/
theorem W_rescale (c : ℕ → ℂ) (s : Finset ℕ) (W : ℕ) (hW : 1 ≤ W) (b : ℕ) (β : ℝ) :
    ∑ m ∈ s, (if m % W = b % W then c m * e (((m : ℝ) - b) / W * β) else 0) =
      (1 / (W : ℂ)) * ∑ j ∈ range W, e (-(b : ℝ) * (β + j) / W) *
        ∑ m ∈ s, c m * e ((m : ℝ) * (β + j) / W) := by
  have hW0 : (W : ℝ) ≠ 0 := by positivity
  have hstep : ∀ j : ℕ, e (-(b : ℝ) * (β + j) / W) * ∑ m ∈ s, c m * e ((m : ℝ) * (β + j) / W) =
      ∑ m ∈ s, c m * e (((m : ℝ) - b) / W * β) * e ((j : ℝ) * ((m : ℝ) - b) / W) := by
    intro j
    rw [mul_sum]; apply sum_congr rfl; intro m _
    rw [mul_assoc, ← e_add, mul_comm (e _), mul_assoc, ← e_add]
    congr 2; field_simp; ring
  simp_rw [hstep]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro m _
  have := indicator_char_sum W hW m b
  rw [← mul_sum, ← mul_assoc, mul_comm (1 / (W : ℂ)), mul_assoc, ← this]
  split_ifs <;> simp

/-- **T7c, `W`-rescaled square bound.** By Cauchy–Schwarz over `j`,
`|∑_{m≡b} c(m) e(((m−b)/W)β)|² ≤ W^{-1} ∑_{j<W} |∑_m c(m) e(m(β+j)/W)|²`. Integrating `β` over
the rescaled minor arcs therefore reduces to `S` on the `W` preimages `(β+j)/W`. -/
theorem W_rescale_sq_le (c : ℕ → ℂ) (s : Finset ℕ) (W : ℕ) (hW : 1 ≤ W) (b : ℕ) (β : ℝ) :
    ‖∑ m ∈ s, (if m % W = b % W then c m * e (((m : ℝ) - b) / W * β) else 0)‖ ^ 2 ≤
      (1 / (W : ℝ)) * ∑ j ∈ range W, ‖∑ m ∈ s, c m * e ((m : ℝ) * (β + j) / W)‖ ^ 2 := by
  rw [W_rescale c s W hW b β]
  set u : ℕ → ℂ := fun j => ∑ m ∈ s, c m * e ((m : ℝ) * (β + j) / W) with hu
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have h1 : ‖(1 / (W : ℂ)) * ∑ j ∈ range W, e (-(b : ℝ) * (β + j) / W) * u j‖ ≤
      (1 / (W : ℝ)) * ∑ j ∈ range W, 1 * ‖u j‖ := by
    rw [norm_mul]
    have : ‖(1 / (W : ℂ))‖ = 1 / (W : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl; intro j _; rw [norm_mul, norm_e]
  have h2 : (∑ j ∈ range W, 1 * ‖u j‖) ^ 2 ≤
      (∑ _j ∈ range W, (1 : ℝ) ^ 2) * ∑ j ∈ range W, ‖u j‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, one_mul] at h2
  simp only [one_mul] at h1
  calc ‖(1 / (W : ℂ)) * ∑ j ∈ range W, e (-(b : ℝ) * (β + j) / W) * u j‖ ^ 2
      ≤ ((1 / (W : ℝ)) * ∑ j ∈ range W, ‖u j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (1 / (W : ℝ)) ^ 2 * (∑ j ∈ range W, ‖u j‖) ^ 2 := by ring
    _ ≤ (1 / (W : ℝ)) ^ 2 * ((W : ℝ) * ∑ j ∈ range W, ‖u j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / (W : ℝ)) * ∑ j ∈ range W, ‖u j‖ ^ 2 := by field_simp

/-- Parseval with a shift: `∫_0^1 |∑_{n∈s} a(n) e(n(α − γ))|² dα = ∑ |a(n)|²`. -/
lemma parseval_shift (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℝ) :
    ∫ α in (0 : ℝ)..1, ‖∑ n ∈ s, a n * e (n * (α - γ))‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  have h : ∀ α : ℝ, ∑ n ∈ s, a n * e (n * (α - γ)) =
      ∑ n ∈ s, (a n * e (-(n * γ))) * e (n * α) := by
    intro α; apply sum_congr rfl; intro n _
    rw [mul_assoc, ← e_add]; congr 2; ring
  simp_rw [h]
  have := parseval_torus s (fun n => a n * e (-(n * γ))) 0
  rw [zero_add] at this
  rw [this]
  apply sum_congr rfl; intro n _
  rw [norm_mul, norm_e, mul_one]

/-- **T7c, final multiplication by Parseval.** Under `AllCenterL2 θ` (`θ ≥ 0`): for every
`A, δ > 0` there are `b, D > 0` and `C` such that for all `X ≥ 2`, `N' ∈ [X^{θ+δ}, X]`, every
finite trigonometric polynomial `f̂(α) = ∑_{n∈s} a(n) e(nα)` and every shift `γ` (the paper's
`a/q`),
`∫_0^1 |f̂(α − γ)|² (∫_{[α−1/2, α+1/2] ∩ 𝔪_{b,D}} |S(β)|² K_{N'}(β − α) dβ) dα
   ≤ C X (log X)^{-A} ∑ |a(n)|²`.
This is the bullet "multiplying by `(X')^{-1}∫_𝕋 |f̂(α − a/q)|² = (X')^{-1}∑|f|²`" of the
paper, for the minor-arc variable `β`. -/
theorem minor_double_bound (θ : ℝ) (hθ : 0 ≤ θ) (hL2 : AllCenterL2 θ) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : ∀ x, 2 < |x| → ψ x = 0)
    (A : ℝ) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ N' : ℝ, X ^ (θ + δ) ≤ N' →
      N' ≤ X → ∀ (s : Finset ℕ) (a : ℕ → ℂ) (γ : ℝ),
        ∫ α in (0 : ℝ)..1, ‖∑ n ∈ s, a n * e (n * (α - γ))‖ ^ 2 *
            ∫ β in Set.Icc (α - 1 / 2) (α + 1 / 2) ∩ minorArcs X b D,
              ‖S X β‖ ^ 2 * kernel ψ N' (β - α)
          ≤ C * X * Real.log X ^ (-A) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  obtain ⟨b, D, hb, hD, C, hC⟩ := minor_kernel_bound θ hθ hL2 ψ hψ hsupp A hA δ hδ
  refine ⟨b, D, hb, hD, C, ?_⟩
  intro X hX N' hN1 hN2 s a γ
  set M := C * X * Real.log X ^ (-A) with hM
  set P : ℝ → ℝ := fun α => ‖∑ n ∈ s, a n * e (n * (α - γ))‖ ^ 2 with hP
  have hPc : Continuous P := by
    apply Continuous.pow; apply Continuous.norm
    apply continuous_finsetSum _; intro n _
    exact continuous_const.mul (continuous_e.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))
  have hkern0 : ∀ ξ, 0 ≤ kernel ψ N' ξ := fun ξ => by unfold kernel; positivity
  have hle : ∫ α in (0 : ℝ)..1, P α *
      (∫ β in Set.Icc (α - 1 / 2) (α + 1 / 2) ∩ minorArcs X b D,
        ‖S X β‖ ^ 2 * kernel ψ N' (β - α)) ≤ ∫ α in (0 : ℝ)..1, P α * M := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun α => mul_nonneg (by positivity)
        (integral_nonneg (fun β => mul_nonneg (by positivity) (hkern0 _))))
    · exact (hPc.mul continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun α => mul_le_mul_of_nonneg_left
        (hC X hX N' hN1 hN2 α) (by positivity))
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_mul_const, parseval_shift]
  ring

/-- **T7c, rescaled arcs (integrated form).** For an arc `[t, t + ℓ]` (`ℓ ≥ 0`) of the rescaled
torus, `∫_t^{t+ℓ} |∑_{m≡b (W)} c(m) e(((m−b)/W)β)|² dβ ≤ ∑_{j<W} ∫_{(t+j)/W}^{(t+ℓ+j)/W}
|∑_m c(m) e(mγ)|² dγ`: an arc of length `ℓ` in the `W`-rescaled variable is controlled by `W`
arcs of length `ℓ/W` of the original exponential sum (for `c = Λ` on `(X, 2X]`: of `S`). -/
theorem W_rescale_arc (c : ℕ → ℂ) (s : Finset ℕ) (W : ℕ) (hW : 1 ≤ W) (b : ℕ) (t ℓ : ℝ)
    (hℓ : 0 ≤ ℓ) :
    ∫ β in t..t + ℓ,
        ‖∑ m ∈ s, (if m % W = b % W then c m * e (((m : ℝ) - b) / W * β) else 0)‖ ^ 2 ≤
      ∑ j ∈ range W, ∫ γ in (t + j) / W..(t + ℓ + j) / W, ‖∑ m ∈ s, c m * e (m * γ)‖ ^ 2 := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  set g : ℝ → ℝ := fun γ => ‖∑ m ∈ s, c m * e (m * γ)‖ ^ 2 with hg
  have hgc : Continuous g := by
    apply Continuous.pow; apply Continuous.norm
    exact continuous_finsetSum _ (fun m _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))
  clear_value g
  have hLc : Continuous (fun β : ℝ =>
      ‖∑ m ∈ s, (if m % W = b % W then c m * e (((m : ℝ) - b) / W * β) else 0)‖ ^ 2) := by
    apply Continuous.pow; apply Continuous.norm
    refine continuous_finsetSum _ (fun m _ => ?_)
    split_ifs
    · exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
    · exact continuous_const
  have hpt : ∀ β : ℝ,
      ‖∑ m ∈ s, (if m % W = b % W then c m * e (((m : ℝ) - b) / W * β) else 0)‖ ^ 2 ≤
        (1 / (W : ℝ)) * ∑ j ∈ range W, g (j / W + β / W) := by
    intro β
    have key := W_rescale_sq_le c s W hW b β
    have hr : ∀ j m : ℕ, (m : ℝ) * (β + j) / W = m * (j / W + β / W) := by
      intro j m; field_simp; ring
    simp_rw [hr] at key
    rw [hg]; exact key
  have hcj : ∀ j : ℕ, Continuous (fun β : ℝ => g ((j : ℝ) / W + β / W)) := fun j => by
    fun_prop
  have hRc : Continuous (fun β : ℝ => (1 / (W : ℝ)) * ∑ j ∈ range W, g (j / W + β / W)) := by
    fun_prop
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
    (hLc.intervalIntegrable t (t + ℓ))
    (hRc.intervalIntegrable t (t + ℓ)) (fun β _ => hpt β)
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun j _ => (hcj j).intervalIntegrable _ _),
    mul_sum]
  apply sum_congr rfl; intro j _
  rw [intervalIntegral.integral_comp_add_div (f := g) hWr.ne' ((j : ℝ) / W), smul_eq_mul]
  have e1 : (j : ℝ) / W + t / W = (t + j) / W := by ring
  have e2 : (j : ℝ) / W + (t + ℓ) / W = (t + ℓ + j) / W := by ring
  rw [e1, e2]; field_simp

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.measurableSet_minorArcs
#print axioms DigitSums.H4P.HL.C.kernel_weighted_le
#print axioms DigitSums.H4P.HL.C.minor_kernel_bound
#print axioms DigitSums.H4P.HL.C.W_rescale
#print axioms DigitSums.H4P.HL.C.W_rescale_sq_le
#print axioms DigitSums.H4P.HL.C.parseval_shift
#print axioms DigitSums.H4P.HL.C.minor_double_bound
#print axioms DigitSums.H4P.HL.C.W_rescale_arc
