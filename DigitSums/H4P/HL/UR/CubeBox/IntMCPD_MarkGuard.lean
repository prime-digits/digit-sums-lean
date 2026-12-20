import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_MarkBack
import DigitSums.H4.IntPUniformGuard
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_ModeFinal
import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabFinal

/-!
# App. G, pairs (`d ≥ 3`): the per-label guard node (port of `claimP_guard_main`, `guardPU_holds`)

* `guardMainPP` (PROVED): `claimP_guard_main` for the pair corner family — law `jwPP`, weight
  `WextPP/ZPP`, label value `valPP = P(k_i (n + ρ ι))`;
* `count_shift` (PROVED): `#{n < N : f(n + r)} ≤ #{n < N : f n} + |r|`;
* `GuardNodeMCPP` (closed `Prop`, `PRegimeUP`): the model-law marked mass `PH.GdPP` of every
  label at every admissible lower edge is power-small;
* **`guardNodeMCPP_of : MargMCPP → StabilityMCPP → GuardNodeMCPP`** (PROVED) and
  `guardNodeMCPP_holds` (from `eq4MCPP_holds`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

set_option maxHeartbeats 4000000 in
/-- the pair-corner guard estimate at one scale (`claimP_guard_main` with `jwPP`, `valPP`). -/
theorem guardMainPP (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (lb : Bool × (Fin q → Bool)) (l : ℕ) (θ Bm Bs Bc : ℝ)
    (hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN,
      |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| ≤ Bm)
    (hstab : ∀ u ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
        |PMC.WextPP pc ρ 1 (pc.base.pos x M u y) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 /
          ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2) ≤ Bs)
    (hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
        dist1 (((PH.valPP pc ρ k1 k2 lb (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) *
          ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ Bc)
    (hB : 0 ≤ Bc + Bm + Bs) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 *
      (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 (((PH.valPP pc ρ k1 k2 lb (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) /
      ((∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ Bc + Bm + Bs := by
  set D : ℝ := (∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y with hD
  set mk : ℕ → ℕ → ℤ → ℝ := fun k1 k2 n =>
    if dist1 (((PH.valPP pc ρ k1 k2 lb n : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ then 1 else 0 with hmk
  have hmk01 : ∀ k1 k2 n, 0 ≤ mk k1 k2 n ∧ mk k1 k2 n ≤ 1 := by
    intro k1 k2 n; simp only [hmk]; split_ifs <;> norm_num
  set den : ℝ := (pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2 with hden
  have hden0 : 0 ≤ den := by positivity
  have hZ0 : 0 ≤ PMC.ZPP pc 1 := ZPP_nonneg pc 1
  set κ : ℝ := ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ with hκ
  set box := pc.base.ubox ×ˢ range pc.base.Y with hbox
  set F : (Fin pc.base.H → ℕ) × ℕ → ℝ := fun uy =>
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 * mk k1 k2 (pc.base.pos x M uy.1 uy.2) with hF
  have hcardF : ∀ (k1 k2 x M : ℕ), (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 (((PH.valPP pc ρ k1 k2 lb (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ)
      = ∑ uy ∈ box, mk k1 k2 (pc.base.pos x M uy.1 uy.2) := by
    intro k1 k2 x M
    rw [Finset.natCast_card_filter]
  have e : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
      PMC.jwPP pc ρ x M k1 k2 * (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 (((PH.valPP pc ρ k1 k2 lb (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) / D
      = ∑ uy ∈ box, F uy / D := by
    calc _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset, ∑ uy ∈ box,
          PMC.jwPP pc ρ x M k1 k2 * mk k1 k2 (pc.base.pos x M uy.1 uy.2) / D := by
          refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ =>
            sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
          rw [hcardF, mul_sum, sum_div]
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ uy ∈ box, ∑ M ∈ pc.base.Mset,
          PMC.jwPP pc ρ x M k1 k2 * mk k1 k2 (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => sum_congr rfl fun x _ => sum_comm
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ uy ∈ box, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          PMC.jwPP pc ρ x M k1 k2 * mk k1 k2 (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => sum_comm
      _ = ∑ k1 ∈ pc.kbox, ∑ uy ∈ box, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          PMC.jwPP pc ρ x M k1 k2 * mk k1 k2 (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_comm
      _ = ∑ uy ∈ box, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          PMC.jwPP pc ρ x M k1 k2 * mk k1 k2 (pc.base.pos x M uy.1 uy.2) / D := sum_comm
      _ = _ := by
          refine sum_congr rfl fun uy _ => ?_
          simp only [hF, sum_div]
  rw [e]
  have hFb : ∀ uy ∈ box, F uy ≤ Bc + Bm + Bs := by
    rintro ⟨u, y⟩ huy
    rw [hbox, mem_product, mem_range] at huy
    obtain ⟨hu, hy⟩ := huy
    set S : ℕ → ℤ := fun M => (∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ)) +
      (pc.base.Q : ℤ) * y with hS
    have hpos : ∀ (x : ℤ) M, pc.base.pos x M u y = x + S M := by
      intro x M; simp only [Ctx.pos, hS]; ring
    have hper : ∀ k1 k2, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
        PMC.jwPP pc ρ x M k1 k2 * mk k1 k2 (pc.base.pos x M u y) ≤
        ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
          |PMC.WextPP pc ρ 1 (pc.base.pos x M u y) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / den +
        (∑ x ∈ range pc.xN, mk k1 k2 x * κ +
          ∑ x ∈ range pc.xN, |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - κ|) := by
      intro k1 k2
      have h := claimP_guard_shiftavg pc.xN pc.base.Mset (fun x M => PMC.jwPP pc ρ x M k1 k2)
        (mk k1 k2) S κ (fun x M => jwPP_nonneg pc ρ x M k1 k2)
        (fun x hx M => by
          simp only [PMC.jwPP, PMC.WextPP]
          rw [if_neg (by exact hx)]
          simp)
        (hmk01 k1 k2)
      simp only [hpos]
      refine h.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
      simp only [PMC.jwPP]
      rw [← hden, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_nonneg hZ0,
        abs_of_nonneg hden0]
    -- stability part
    have hB2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
        |PMC.WextPP pc ρ 1 (pc.base.pos x M u y) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / den ≤ Bs := by
      refine le_trans ?_ (hstab u hu y hy)
      refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => ?_
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) (range pc.xN) := by
        intro a _ c _ h; simpa using h
      rw [← Finset.sum_image (f := fun x : ℤ => ∑ M ∈ pc.base.Mset,
        |PMC.WextPP pc ρ 1 (pc.base.pos x M u y) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / den) hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        rw [mem_range] at hx
        rw [mem_Ico]
        constructor <;> push_cast <;> omega
      · intro _ _ _; exact sum_nonneg fun _ _ => by positivity
    have hcnt : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, mk k1 k2 x * κ
        ≤ Bc := by
      refine le_trans (le_of_eq ?_) hcount
      refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
      rw [← sum_mul, Finset.natCast_card_filter]
    calc F (u, y) ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          (∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
            |PMC.WextPP pc ρ 1 (pc.base.pos x M u y) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / den +
          (∑ x ∈ range pc.xN, mk k1 k2 x * κ +
            ∑ x ∈ range pc.xN, |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - κ|)) :=
          sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => hper k1 k2
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ pc.base.Mset,
            |PMC.WextPP pc ρ 1 (pc.base.pos x M u y) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / den +
          (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, mk k1 k2 x * κ +
            ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN,
              |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - κ|) := by
          simp only [sum_add_distrib]
      _ ≤ Bs + (Bc + Bm) := add_le_add hB2 (add_le_add hcnt hmass)
      _ = Bc + Bm + Bs := by ring
  have hcardbox : (box.card : ℝ) = D := by
    simp only [hbox, Ctx.ubox, card_product, Fintype.card_piFinset, card_range, hD]
    push_cast
    rfl
  have hD0 : 0 ≤ D := by rw [← hcardbox]; positivity
  calc ∑ uy ∈ box, F uy / D ≤ ∑ uy ∈ box, (Bc + Bm + Bs) / D :=
        sum_le_sum fun uy huy => div_le_div_of_nonneg_right (hFb uy huy) hD0
    _ = D * (Bc + Bm + Bs) / D := by
        rw [sum_const, nsmul_eq_mul, hcardbox, mul_div_assoc]
    _ ≤ Bc + Bm + Bs := by
        rcases hD0.lt_or_eq with h | h
        · rw [mul_div_cancel_left₀ _ h.ne']
        · rw [← h]; simpa using hB


/-- `#{n < N : f(n + r)} ≤ #{n < N : f n} + |r|`. -/
theorem count_shift (N : ℕ) (r : ℤ) (f : ℤ → Prop) [DecidablePred f] :
    (((range N).filter (fun n : ℕ => f ((n : ℤ) + r))).card : ℝ) ≤
      ((range N).filter (fun n : ℕ => f (n : ℤ))).card + |(r : ℝ)| := by
  set A := (range N).filter (fun n : ℕ => f ((n : ℤ) + r)) with hA
  set B := (range N).filter (fun n : ℕ => f (n : ℤ)) with hB
  have hinj : Set.InjOn (fun n : ℕ => (n : ℤ) + r) A := by
    intro a _ c _ h; simpa using h
  have hinj2 : Set.InjOn (fun n : ℕ => (n : ℤ)) B := by
    intro a _ c _ h; simpa using h
  have h1 : (A.image (fun n : ℕ => (n : ℤ) + r)).card = A.card := card_image_of_injOn hinj
  have h2 : (B.image (fun n : ℕ => (n : ℤ))).card = B.card := card_image_of_injOn hinj2
  have hsub : A.image (fun n : ℕ => (n : ℤ) + r) ⊆
      B.image (fun n : ℕ => (n : ℤ)) ∪ (Ico r (r + N) \ Ico 0 (N : ℤ)) := by
    intro z hz
    rw [mem_image] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    rw [hA, mem_filter, mem_range] at hn
    by_cases h0 : (0 : ℤ) ≤ (n : ℤ) + r ∧ (n : ℤ) + r < N
    · refine mem_union_left _ (mem_image.2 ⟨((n : ℤ) + r).toNat, ?_, ?_⟩)
      · rw [hB, mem_filter, mem_range, Int.toNat_of_nonneg h0.1]
        exact ⟨by omega, hn.2⟩
      · exact Int.toNat_of_nonneg h0.1
    · refine mem_union_right _ ?_
      rw [mem_sdiff, mem_Ico, mem_Ico]
      exact ⟨⟨by omega, by omega⟩, h0⟩
  have hcard3 : ((Ico r (r + N) \ Ico 0 (N : ℤ)).card : ℝ) ≤ |(r : ℝ)| := by
    rcases le_or_gt 0 r with hr | hr
    · have hs : Ico r (r + N) \ Ico 0 (N : ℤ) ⊆ Ico (N : ℤ) (N + r) := by
        intro z hz; simp only [mem_sdiff, mem_Ico] at hz ⊢; omega
      have h3 := card_le_card hs
      rw [Int.card_Ico, show (N : ℤ) + r - N = r by ring] at h3
      have h4 : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr
      rw [abs_of_nonneg (by exact_mod_cast hr)]
      calc _ ≤ ((r.toNat : ℕ) : ℝ) := by exact_mod_cast h3
        _ = _ := h4
    · have hs : Ico r (r + N) \ Ico 0 (N : ℤ) ⊆ Ico r 0 := by
        intro z hz; simp only [mem_sdiff, mem_Ico] at hz ⊢; omega
      have h3 := card_le_card hs
      rw [Int.card_Ico, show (0 : ℤ) - r = -r by ring] at h3
      have h4 : (((-r).toNat : ℕ) : ℝ) = -(r : ℝ) := by
        have := Int.toNat_of_nonneg (show 0 ≤ -r by omega)
        exact_mod_cast this
      rw [abs_of_neg (by exact_mod_cast hr)]
      calc _ ≤ (((-r).toNat : ℕ) : ℝ) := by exact_mod_cast h3
        _ = _ := h4
  calc (A.card : ℝ) = ((A.image (fun n : ℕ => (n : ℤ) + r)).card : ℝ) := by rw [h1]
    _ ≤ ((B.image (fun n : ℕ => (n : ℤ)) ∪ (Ico r (r + N) \ Ico 0 (N : ℤ))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ((B.image (fun n : ℕ => (n : ℤ))).card : ℝ) +
          ((Ico r (r + N) \ Ico 0 (N : ℤ)).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ _ := by rw [h2]; linarith

/-- **the per-label guard node** (pair corner family, `S⁺` law): the model-law marked mass
`PH.GdPP` of every label `(i, ι)` at every lower edge `l ∈ [1.79ν, top − w_{H−1}]` is
power-small; `c40`, the saving and `η` before `P`. -/
def GuardNodeMCPP (b d q : ℕ) (u : ℝ) : Prop :=
  PRegimeUP d (fun pp => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 → c4 < c40 → ∃ c : ℝ, 0 < c ∧
    ∃ η : ℝ, 0 < η ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ ρ : (Fin q → Bool) → ℤ, FamOKP b ν η ρ →
      ∀ lb : Bool × (Fin q → Bool), ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
        (l : ℝ) + (pcs ν K).base.wd ((pcs ν K).H - 1) ≤ (pcs ν K).top →
        PH.GdPP (pcs ν K) ρ lb l c4 ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

theorem count_alg (K A S Xh B E : ℝ) (hK : 0 < K) (hA : 0 < A) (hS : S ≤ K * A * B)
    (hE : Xh / A ≤ E) : K * ((S + K * Xh) * (A * K ^ 2)⁻¹) ≤ B + E := by
  have e : K * ((S + K * Xh) * (A * K ^ 2)⁻¹) = S / (K * A) + Xh / A := by
    field_simp
  rw [e]
  have : S / (K * A) ≤ B := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

set_option maxHeartbeats 8000000 in
/-- **`GuardNodeMCPP` PROVED** from the `S⁺` pair marginal and stability (the `guardPU_holds`
proof with `jwPP`, the corner shift absorbed in the box count at cost `|ρ|/(4bX) ≤ X^{-1/2}`). -/
theorem guardNodeMCPP_of (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd3 : 3 ≤ d) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (hMg : MargMCPP b d q u) (hSt : StabilityMCPP b d q u) : GuardNodeMCPP b d q u := by
  have hms := pregimeUP_and hMg hSt
  intro m E hE a0 c0 l' ha hc0
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha hc0
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Δk : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, ηm, hηm, Gm⟩, ⟨c2, hc2, ηs, hηs, Gs⟩⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δk⌉₊ with hHmax
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ, hτ, Hg0⟩ := guard_boxcountPU b hb d (by omega) ε hε0 u hu
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min (min c4 τ) (min cm c2)) (1 / 2) with hc
  have hc0' : 0 < c := lt_min (lt_min (lt_min hc4 hτ) (lt_min hcm hc2)) (by norm_num)
  refine ⟨c, hc0', min (min ηm ηs) (1 / 2), lt_min (lt_min hηm hηs) (by norm_num), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd3
  dsimp only [pwithCP] at hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := Gm P rfl hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, νs, Hs⟩ := Gs P rfl hlead CP hCP ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δk := fun ν K => rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δk * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δk * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δk := by
      rw [le_div_iff₀ hΔk0]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  obtain ⟨Cg, hCg, νg, Hg⟩ := Hg0 P rfl hlead (CP + 1)
  refine ⟨2 + Cg + Cm + C2 + 1, by positivity,
    max (max ν1 (CP + 1)) (max νg (max νm νs)), fun ν hν K hK ρ hρ lb l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hFm : FamOKP b ν ηm ρ :=
    famOKP_mono (by omega) (le_trans (min_le_left _ _) (min_le_left _ _)) hρ
  have hFs : FamOKP b ν ηs ρ :=
    famOKP_mono (by omega) (le_trans (min_le_left _ _) (min_le_right _ _)) hρ
  have hρh : ∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ X ^ (1 / 2 : ℝ) := fun ω =>
    (hρ.2 ω).trans (Real.rpow_le_rpow_of_exponent_le hX1 (min_le_right _ _))
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  -- box coordinates within the stability range
  have hRb : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : pc.base.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (pc.base.R h : ℝ) ≤ X ^ pc.base.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ uu ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
      |PMC.WextPP pc ρ 1 (pc.base.pos x M uu y) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 /
        ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2) ≤ C2 * X ^ (-c2) := by
    intro uu huu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at huu
    refine Hs ν hνs K hK ρ hFs (fun h _ _ _ => (uu h : ℤ)) (fun _ _ _ => (y : ℤ))
      (fun h _ _ _ => ?_) (fun _ _ _ => ?_)
    · have h1 : ((uu h : ℤ) : ℝ) ≤ pc.base.R h := by
        have := Finset.mem_range.1 (huu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ pc.base.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm K hK ρ hFm).2
  -- the lower edge is at distance `≥ εν` below the top
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hwd : ε * ν ≤ pc.base.wd (pc.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν K).H - 1)) * η1) * ν
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν K).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  obtain ⟨ht0, -⟩ := tv_bounds hb (by omega) hK1 hK.2
  have htop := claimP_guard_top b ν K l CP P.natDegree hb (by omega) hK1 ε ht0 (by
    have h2 : (l : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := hl2
    have h3 : (pc.top : ℝ) = (⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℝ) + CP := by
      show ((topP P.natDegree ν (tv b ν K) CP : ℕ) : ℝ) = _
      unfold topP; push_cast; ring
    linarith)
  have hθ0 : (0 : ℝ) ≤ X ^ (-c4) := by positivity
  have hbox := Hg ν hνg K hK.1 l hl1' (by
    have : (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree =
      (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree := rfl
    exact htop) (X ^ (-c4)) hθ0
  set θ : ℝ := X ^ (-c4) with hθ
  set Xh : ℝ := X ^ (1 / 2 : ℝ) with hXh
  have hshift : ∀ k1 k2 : ℕ, (((range pc.xN).filter (fun n : ℕ =>
      dist1 (((PH.valPP pc ρ k1 k2 lb (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) ≤
      (((range pc.xN).filter (fun n : ℕ =>
        dist1 ((((Pk pc.P (kOf k1 k2 lb.1)).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ)
        + Xh := by
    intro k1 k2
    have e : ∀ n : ℤ, PH.valPP pc ρ k1 k2 lb n = (Pk pc.P (kOf k1 k2 lb.1)).eval (n + ρ lb.2) := by
      intro n; rw [claimP_guard_Pk_eval]; rfl
    have h := count_shift pc.xN (ρ lb.2)
      (fun z : ℤ => dist1 ((((Pk pc.P (kOf k1 k2 lb.1)).eval z : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)
    simp only [e]
    refine h.trans (add_le_add le_rfl ?_)
    have := hρh lb.2
    push_cast at this
    exact this
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  have hred : ∀ f : ℕ → ℝ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, f (kOf k1 k2 lb.1) =
      K * ∑ k ∈ pc.kbox, f k := by
    intro f
    rcases lb with ⟨ii, ι⟩
    cases ii
    · simp only [kOf, Bool.false_eq_true, if_false, Finset.sum_const, hkc, nsmul_eq_mul]
      rw [Finset.mul_sum]
    · simp only [kOf, if_true]
      rw [Finset.sum_const, hkc, nsmul_eq_mul]
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = _
    push_cast; rfl
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKK : (pc.K : ℝ) = K := rfl
  have hbox' : ∑ k ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ)
        ≤ K * (4 * b * X) * (2 * θ + Cg * X ^ (-τ)) := hbox
  have hXh : Xh / (pc.xN : ℝ) ≤ X ^ (-(1 / 2 : ℝ)) := by
    rw [hxN]
    have h4 : X ≤ 4 * b * X := by
      have : (1 : ℝ) ≤ 4 * b := by
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb
        linarith
      nlinarith
    have e : Xh / X = X ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_iff hX0.ne', ← Real.rpow_add_one hX0.ne', hXh]
      norm_num
    rw [← e]
    exact div_le_div_of_nonneg_left (by positivity) hX0 h4
  have hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 (((PH.valPP pc ρ k1 k2 lb (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ 2 * θ + Cg * X ^ (-τ) + X ^ (-(1 / 2 : ℝ)) := by
    have hκ0 : (0 : ℝ) ≤ ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ := by positivity
    set cf : ℕ → ℝ := fun k => (((range pc.xN).filter (fun n : ℕ =>
          dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) with hcf
    have hxN0 : (0 : ℝ) < pc.xN := by rw [hxN]; positivity
    have hS : ∑ k ∈ pc.kbox, cf k ≤ K * (pc.xN : ℝ) * (2 * θ + Cg * X ^ (-τ)) := by
      rw [hxN]; exact hbox'
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (cf (kOf k1 k2 lb.1) + Xh) *
            ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
            mul_le_mul_of_nonneg_right (hshift k1 k2) hκ0
      _ = K * ∑ k ∈ pc.kbox, (cf k + Xh) * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ :=
          hred (fun k => (cf k + Xh) * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹)
      _ = K * ((∑ k ∈ pc.kbox, cf k + K * Xh) * ((pc.xN : ℝ) * (K : ℝ) ^ 2)⁻¹) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, hkc, nsmul_eq_mul]
      _ ≤ _ := count_alg (K : ℝ) (pc.xN : ℝ) _ Xh _ _ hKr hxN0 hS hXh
  have hmain := guardMainPP pc ρ lb l θ (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * θ + Cg * X ^ (-τ) + X ^ (-(1 / 2 : ℝ))) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  have e2 := hpow τ (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  have e3 := hpow cm (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have e4 := hpow c2 (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have e5 := hpow (1 / 2) (min_le_right _ _)
  have f2 := mul_le_mul_of_nonneg_left e2 hCg
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith


theorem guardNodeMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd3 : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : GuardNodeMCPP b d q u :=
  guardNodeMCPP_of b hb d hd3 q u hu (margMCPP_of_eq4 b hb d q u hu (eq4MCPP_holds b hb d hd3 q u hu))
    (stabilityMCPP_of_eq4 b hb d hd3 q u hu (eq4MCPP_holds b hb d hd3 q u hu))

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.guardMainPP
#print axioms H4P.HL.UR.DC.IntMCPD.count_shift
#print axioms H4P.HL.UR.DC.IntMCPD.guardNodeMCPP_of
#print axioms H4P.HL.UR.DC.IntMCPD.guardNodeMCPP_holds
