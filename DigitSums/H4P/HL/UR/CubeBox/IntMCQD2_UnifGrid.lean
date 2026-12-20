import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_BlockCarry

/-!
# App. G, d = 2, §8 (c): the AP-to-grid step for the label-product base (PROVED)

* `apGridGen`: the proof of `H4.Int.claim_block_deletion_ap_grid` for an arbitrary bounded,
  `1`-periodic `G : ℝ → ℂ` whose number of non-constant grid cells (`cellG`) is at most `Bc`;
* `gUQ` facts: `cubeQ_int` (periodicity), `badcellsQ` (at most `2^K 2^q L` bad cells: every vertex
  factor and every label jumps at `L` points), `PhiQ_flat`;
* **`apGridQ`**: the average of the label-product cube along a progression `θ0 + yβ` is within
  `L²·Dsc + 2^{K+q+1}/L` of `PhiQ` (`Dsc = 8/(H+1) + (1 + log H)/(Yδ)`, `‖hβ‖ ≥ δ` for `h ≤ H`).
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int
open scoped Classical

/-- a grid cell of width `1/L²` on which `G` is constant. -/
def cellG (L : ℕ) (G : ℝ → ℂ) (w : ℕ) : Prop :=
  ∀ θ : ℝ, (w : ℝ) / (L : ℝ) ^ 2 ≤ θ → θ < ((w : ℝ) + 1) / (L : ℝ) ^ 2 →
    G θ = G ((w : ℝ) / (L : ℝ) ^ 2)

/-- **AP-to-grid** (PROVED, port of `claim_block_deletion_ap_grid` for an abstract `G`). -/
theorem apGridGen (L : ℕ) (hL1 : 1 ≤ L) (G : ℝ → ℂ) (hGn : ∀ θ, ‖G θ‖ ≤ 1)
    (hGper : ∀ (x : ℝ) (n : ℤ), G (x + n) = G x) (Bc : ℝ)
    (hbc : (((Finset.range (L ^ 2)).filter (fun w => ¬ cellG L G w)).card : ℝ) ≤ Bc)
    (Y : ℕ) (hY : 1 ≤ Y) (θ0 β : ℝ) (H : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ H4.dist1 ((h : ℝ) * β)) :
    ‖((Y : ℂ))⁻¹ * ∑ y ∈ Finset.range Y, G (θ0 + (y : ℝ) * β)
      - (((L ^ 2 : ℕ) : ℂ))⁻¹ * ∑ w ∈ Finset.range (L ^ 2), G ((w : ℝ) / (L : ℝ) ^ 2)‖
      ≤ (L : ℝ) ^ 2 * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Y * δ)) + Bc * (2 / (L : ℝ) ^ 2) := by
  set Q : ℕ := L ^ 2 with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hL1
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQL : (Q : ℝ) = (L : ℝ) ^ 2 := by rw [hQ]; push_cast; ring
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  set Dsc : ℝ := 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Y * δ) with hDsc
  have hlogH : 0 ≤ Real.log H := Real.log_natCast_nonneg H
  have hDsc0 : 0 ≤ Dsc := by positivity
  -- the cell of a sample
  set cidx : ℕ → ℕ := fun y => (⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋).toNat with hcidx
  have hcell : ∀ y, cidx y < Q := by
    intro y
    have h1 : (Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β) < Q := by
      have := Int.fract_lt_one (θ0 + (y : ℝ) * β); nlinarith
    have h2 : ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ < Q := by
      rw [Int.floor_lt]; exact_mod_cast h1
    simp only [hcidx]; omega
  -- fibre counts by Erdős–Turán
  set Nw : ℕ → ℕ := fun w => ((Finset.range Y).filter (fun y => cidx y = w)).card with hNw
  have hcount : ∀ w < Q, |(Nw w : ℝ) / Y - 1 / Q| ≤ Dsc := by
    intro w hw
    have hET := DigitSums.ErdosTuran.erdos_turan_AP Y β θ0 ((w : ℝ) / Q) (1 / Q) (by positivity)
      (by rw [div_le_one hQr]; exact_mod_cast hQ1) H (fun h hh => by
        have := htest h (Finset.mem_Icc.1 hh).1 (Finset.mem_Icc.1 hh).2
        intro h0; unfold H4.dist1 at this; rw [h0, abs_zero] at this; linarith)
    have hrc : (DigitSums.ErdosTuran.rcount (fun t : Fin Y => (t : ℝ) * β + θ0) ((w : ℝ) / Q) (1 / Q) : ℝ)
        = Nw w := by
      unfold DigitSums.ErdosTuran.rcount
      congr 1
      rw [hNw]
      refine Finset.card_bij (fun t _ => (t : ℕ)) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 t.2, ?_⟩
        have := (claim_block_deletion_cell_iff Q hQ1 w hw (θ0 + (t : ℝ) * β)).1 (by
          rw [show θ0 + (t : ℝ) * β = (t : ℝ) * β + θ0 by ring]; exact ht)
        simp only [hcidx, this, Int.toNat_natCast]
      · intro a _ b' _ h; exact Fin.ext h
      · intro y hy
        obtain ⟨hyY, hyc⟩ := Finset.mem_filter.1 hy
        refine ⟨⟨y, Finset.mem_range.1 hyY⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfl : ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ = w := by
          have h0 : 0 ≤ ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ :=
            Int.floor_nonneg.2 (mul_nonneg hQr.le (Int.fract_nonneg _))
          simp only [hcidx] at hyc; omega
        have := (claim_block_deletion_cell_iff Q hQ1 w hw (θ0 + (y : ℝ) * β)).2 hfl
        rw [show (y : ℝ) * β + θ0 = θ0 + (y : ℝ) * β by ring]; exact this
    rw [hrc] at hET
    have hsum : ∑ h ∈ Finset.Icc 1 H, 1 / ((h : ℝ) * |(h : ℝ) * β - round ((h : ℝ) * β)|)
        ≤ (1 + Real.log H) / δ := by
      calc _ ≤ ∑ h ∈ Finset.Icc 1 H, (1 / δ) * (1 / (h : ℝ)) := by
            refine Finset.sum_le_sum fun h hh => ?_
            obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
            have hp : (0 : ℝ) < h := by exact_mod_cast h1
            have := htest h h1 h2
            unfold H4.dist1 at this
            have hpos : 0 < |(h : ℝ) * β - round ((h : ℝ) * β)| := lt_of_lt_of_le hδ this
            rw [one_div_mul_one_div, one_div_le_one_div (mul_pos hp hpos) (mul_pos hδ hp)]
            nlinarith
        _ = (1 / δ) * ∑ i ∈ Finset.range H, (1 : ℝ) / ((i : ℝ) + 1) := by
            rw [← Finset.mul_sum]
            congr 1
            have hI : Finset.Icc 1 H = (Finset.range H).image (· + 1) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨i - 1, by omega, by omega⟩
              · rintro ⟨a, ha, rfl⟩; omega
            rw [hI, Finset.sum_image (fun a _ b _ h => by simpa using h)]
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast; ring
        _ ≤ (1 / δ) * (1 + Real.log H) := mul_le_mul_of_nonneg_left (H4.harm_real H) (by positivity)
        _ = _ := by ring
    have e : (Nw w : ℝ) / Y - 1 / Q = ((Nw w : ℝ) - Y * (1 / Q)) / Y := by field_simp
    rw [e, abs_div, abs_of_pos hYr, div_le_iff₀ hYr]
    have : 8 * (Y : ℝ) / (H + 1) + (1 + Real.log H) / δ = Dsc * Y := by
      rw [hDsc]; field_simp
    linarith
  -- decomposition of the average
  have hsplit : ((Y : ℂ))⁻¹ * ∑ y ∈ Finset.range Y, G (θ0 + (y : ℝ) * β)
      - ((Q : ℂ))⁻¹ * ∑ w ∈ Finset.range Q, G ((w : ℝ) / (L : ℝ) ^ 2) = ∑ w ∈ Finset.range Q,
        (((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w), G (θ0 + (y : ℝ) * β)
          - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    exact (Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_range.2 (hcell y)) _).symm
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  -- each cell
  have hper : ∀ y, G (θ0 + (y : ℝ) * β) = G (Int.fract (θ0 + (y : ℝ) * β)) := by
    intro y
    have := hGper (Int.fract (θ0 + (y : ℝ) * β)) ⌊θ0 + (y : ℝ) * β⌋
    rw [Int.fract_add_floor] at this
    exact this
  have hgood : ∀ w ∈ Finset.range Q, cellG L G w →
      ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w), G (θ0 + (y : ℝ) * β)
        - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖ ≤ Dsc := by
    intro w hw hgw
    have hconst : ∀ y ∈ (Finset.range Y).filter (fun y => cidx y = w),
        G (θ0 + (y : ℝ) * β) = G ((w : ℝ) / (L : ℝ) ^ 2) := by
      intro y hy
      have hyc := (Finset.mem_filter.1 hy).2
      have hfl : ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ = w := by
        have h0 : 0 ≤ ⌊(Q : ℝ) * Int.fract (θ0 + (y : ℝ) * β)⌋ :=
          Int.floor_nonneg.2 (mul_nonneg hQr.le (Int.fract_nonneg _))
        simp only [hcidx] at hyc; omega
      obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 hfl
      push_cast at h1 h2
      rw [hper]
      refine hgw _ ?_ ?_
      · rw [← hQL, div_le_iff₀ hQr]; linarith
      · rw [← hQL, lt_div_iff₀ hQr]; linarith
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have e : ((Y : ℂ))⁻¹ * ((Nw w : ℕ) * G ((w : ℝ) / (L : ℝ) ^ 2)) - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)
        = ((((Nw w : ℝ) / Y - 1 / Q : ℝ)) : ℂ) * G ((w : ℝ) / (L : ℝ) ^ 2) := by
      push_cast; ring
    rw [show ((Finset.range Y).filter (fun y => cidx y = w)).card = Nw w from rfl, e, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hGn _)).trans (hcount w (Finset.mem_range.1 hw))
  have hbad : ∀ w ∈ Finset.range Q,
      ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w), G (θ0 + (y : ℝ) * β)
        - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖ ≤ Dsc + 2 / Q := by
    intro w hw
    have h1 : ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w),
        G (θ0 + (y : ℝ) * β)‖ ≤ (Nw w : ℝ) / Y := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have := norm_sum_le_of_le ((Finset.range Y).filter (fun y => cidx y = w))
        (fun y _ => hGn (θ0 + (y : ℝ) * β))
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [hNw] using this) (by positivity)
    have h2 : ‖((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖ ≤ 1 / Q := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, one_div]
      exact mul_le_of_le_one_right (by positivity) (hGn _)
    have h3 := (abs_le.1 (hcount w (Finset.mem_range.1 hw))).2
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ (Nw w : ℝ) / Y + 1 / Q := add_le_add h1 h2
      _ ≤ Dsc + 2 / Q := by
          have : (2 : ℝ) / Q = 1 / Q + 1 / Q := by ring
          linarith
  set Bad := (Finset.range Q).filter (fun w => ¬ cellG L G w) with hBad
  calc ∑ w ∈ Finset.range Q, ‖((Y : ℂ))⁻¹ * ∑ y ∈ (Finset.range Y).filter (fun y => cidx y = w),
        G (θ0 + (y : ℝ) * β) - ((Q : ℂ))⁻¹ * G ((w : ℝ) / (L : ℝ) ^ 2)‖
      ≤ ∑ w ∈ Finset.range Q, (Dsc + if w ∈ Bad then (2 : ℝ) / Q else 0) := by
        refine Finset.sum_le_sum fun w hw => ?_
        by_cases hg : cellG L G w
        · have : w ∉ Bad := by simp [hBad, hg]
          rw [if_neg this, add_zero]; exact hgood w hw hg
        · have : w ∈ Bad := by simp [hBad, Finset.mem_range.1 hw, hg]
          rw [if_pos this]; exact hbad w hw
    _ = Q * Dsc + Bad.card * (2 / Q) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (Finset.filter_subset _ _), Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) ^ 2 * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Y * δ)) + Bc * (2 / (L : ℝ) ^ 2) := by
        rw [hQL]
        have hb2 : (Bad.card : ℝ) * (2 / (L : ℝ) ^ 2) ≤ Bc * (2 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hbc (by positivity)
        linarith

/-! ### The label-product base -/

theorem norm_gUQ (b : ℕ) (γ : ℝ) (Lx : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ θ : ℝ) : ‖gUQ b γ Lx σ ε φ θ‖ ≤ 1 := by
  unfold gUQ claim_block_deletion_gU
  rw [norm_prod]
  exact le_of_eq (Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, H4.norm_e])

theorem cubeQ_int (b : ℕ) (γ : ℝ) (Lx K : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (α : Fin K → ℝ) (x : ℝ) (n : ℤ) :
    claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ) (x + n) =
      claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ) x := by
  rw [claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
  refine Finset.prod_congr rfl fun S _ => ?_
  have hS : gUQ b γ Lx σ ε φ (x + n + ∑ i, if S i then α i else 0)
      = gUQ b γ Lx σ ε φ (x + ∑ i, if S i then α i else 0) := by
    unfold gUQ
    refine Finset.prod_congr rfl fun ι _ => ?_
    unfold claim_block_deletion_gU
    rw [show x + (n : ℝ) + (∑ i, if S i then α i else 0) + (σ ι : ℝ) * φ / ((b ^ Lx : ℕ) : ℝ)
        = (x + (∑ i, if S i then α i else 0) + (σ ι : ℝ) * φ / ((b ^ Lx : ℕ) : ℝ)) + n by ring,
      Int.fract_add_intCast]
  rw [hS]

/-- (PROVED) at most `2^K 2^q L` grid cells contain a jump of the label-product cube. -/
theorem badcellsQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (α : Fin K → ℝ) :
    (((Finset.range ((b ^ Lx) ^ 2)).filter
      (fun w => ¬ cellG (b ^ Lx) (claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ)) w)).card : ℝ)
      ≤ 2 ^ K * 2 ^ q * ((b ^ Lx : ℕ) : ℝ) := by
  have hL1 : 1 ≤ b ^ Lx := Nat.one_le_pow _ _ (by omega)
  set L := b ^ Lx with hLdef
  set sh : (Fin K → Bool) × (Fin q → Bool) → ℝ := fun p =>
    (∑ i, if p.1 i then α i else 0) + (σ p.2 : ℝ) * φ / (L : ℝ) with hsh
  have hsub : (Finset.range (L ^ 2)).filter
      (fun w => ¬ cellG L (claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ)) w)
      ⊆ (Finset.univ : Finset ((Fin K → Bool) × (Fin q → Bool))).biUnion (fun p =>
        (Finset.range (L ^ 2)).filter (fun w : ℕ => ∃ j : ℤ,
          (L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + sh p) < j ∧
          (j : ℝ) < (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + sh p))) := by
    intro w hw
    obtain ⟨hwr, hng⟩ := Finset.mem_filter.1 hw
    by_contra hnot
    apply hng
    intro θ h1 h2
    rw [claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
    refine Finset.prod_congr rfl fun S _ => ?_
    suffices hS : gUQ b γ Lx σ ε φ (θ + ∑ i, if S i then α i else 0)
        = gUQ b γ Lx σ ε φ ((w : ℝ) / (L : ℝ) ^ 2 + ∑ i, if S i then α i else 0) by rw [hS]
    unfold gUQ
    refine Finset.prod_congr rfl fun ι _ => ?_
    have hno : ¬ ∃ j : ℤ, (L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + sh (S, ι)) < j ∧
        (j : ℝ) < (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + sh (S, ι)) := fun hS =>
      hnot (Finset.mem_biUnion.2 ⟨(S, ι), Finset.mem_univ _, Finset.mem_filter.2 ⟨hwr, hS⟩⟩)
    have hfs := claim_block_deletion_floor_stable L hL1 _ (θ + sh (S, ι)) _
      (by linarith) (by linarith) hno
    have hbL : (b : ℝ) ^ Lx = (L : ℝ) := by rw [hLdef]; push_cast; ring
    have e1 : θ + (∑ i, if S i then α i else 0) + (σ ι : ℝ) * φ / ((b ^ Lx : ℕ) : ℝ)
        = θ + sh (S, ι) := by rw [hsh]; ring
    have e2 : (w : ℝ) / (L : ℝ) ^ 2 + (∑ i, if S i then α i else 0)
        + (σ ι : ℝ) * φ / ((b ^ Lx : ℕ) : ℝ) = (w : ℝ) / (L : ℝ) ^ 2 + sh (S, ι) := by
      rw [hsh]; ring
    unfold claim_block_deletion_gU
    rw [e1, e2, hbL, hfs]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le
    (s := (Finset.univ : Finset ((Fin K → Bool) × (Fin q → Bool)))) (t := fun p =>
        (Finset.range (L ^ 2)).filter (fun w : ℕ => ∃ j : ℤ,
          (L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + sh p) < j ∧
          (j : ℝ) < (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + sh p)))
  have h3 : ∑ p : (Fin K → Bool) × (Fin q → Bool), ((Finset.range (L ^ 2)).filter
      (fun w : ℕ => ∃ j : ℤ, (L : ℝ) * ((w : ℝ) / (L : ℝ) ^ 2 + sh p) < j ∧
          (j : ℝ) < (L : ℝ) * (((w : ℝ) + 1) / (L : ℝ) ^ 2 + sh p))).card ≤ 2 ^ K * 2 ^ q * L := by
    calc _ ≤ ∑ _p : (Fin K → Bool) × (Fin q → Bool), L :=
          Finset.sum_le_sum fun p _ => claim_block_deletion_jump_card L hL1 _
      _ = 2 ^ K * 2 ^ q * L := by
          simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  have : ((Finset.range (L ^ 2)).filter
      (fun w => ¬ cellG L (claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ)) w)).card
        ≤ 2 ^ K * 2 ^ q * L := by omega
  exact_mod_cast this

theorem PhiQ_flat (b : ℕ) (γ : ℝ) (Lx K : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (α : Fin K → ℝ) :
    PhiQ b γ Lx K σ ε φ α = (((b ^ Lx) ^ 2 : ℕ) : ℂ)⁻¹ * ∑ w ∈ Finset.range ((b ^ Lx) ^ 2),
      claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ) ((w : ℝ) / ((b ^ Lx : ℕ) : ℝ) ^ 2) := by
  unfold PhiQ
  set L := b ^ Lx with hL
  set f : ℝ → ℂ := claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ)
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  have hc : ((L ^ 2 : ℕ) : ℂ)⁻¹ = ((L : ℂ))⁻¹ * ((L : ℂ))⁻¹ := by push_cast; ring
  rw [hc, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => p.2 * L + p.1) (fun w => (w % L, w / L)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    nlinarith
  · intro w hw
    simp only [Finset.mem_product, Finset.mem_range] at hw ⊢
    have hL0 : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h] at hw; simp at hw
      · exact h
    refine ⟨Nat.mod_lt _ hL0, ?_⟩
    rw [Nat.div_lt_iff_lt_mul hL0]; nlinarith
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    ext
    · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1]
    · simp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp.1, zero_add]
  · intro w _
    simp only
    exact Nat.div_add_mod' w L
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    congr 1
    have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    push_cast
    field_simp
    try ring

/-- **AP-to-grid for the label product** (PROVED). -/
theorem apGridQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (α : Fin K → ℝ)
    (Y : ℕ) (hY : 1 ≤ Y) (θ0 β : ℝ) (H : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ H4.dist1 ((h : ℝ) * β)) :
    ‖((Y : ℂ))⁻¹ * ∑ y ∈ Finset.range Y,
        claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ) (θ0 + (y : ℝ) * β)
      - PhiQ b γ Lx K σ ε φ α‖
      ≤ ((b ^ Lx : ℕ) : ℝ) ^ 2 * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Y * δ))
        + 2 ^ K * 2 ^ q * ((b ^ Lx : ℕ) : ℝ) * (2 / ((b ^ Lx : ℕ) : ℝ) ^ 2) := by
  have hL1 : 1 ≤ b ^ Lx := Nat.one_le_pow _ _ (by omega)
  rw [PhiQ_flat]
  exact apGridGen (b ^ Lx) hL1 _ (fun θ => claim_block_deletion_cube_norm' K α _
      (fun z => norm_gUQ b γ Lx σ ε φ z) θ) (cubeQ_int b γ Lx K σ ε φ α) _
    (badcellsQ b hb γ Lx K σ ε φ α) Y hY θ0 β H δ hδ htest

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.apGridGen
#print axioms H4P.HL.UR.DC.IntMCQD2.badcellsQ
#print axioms H4P.HL.UR.DC.IntMCQD2.apGridQ
