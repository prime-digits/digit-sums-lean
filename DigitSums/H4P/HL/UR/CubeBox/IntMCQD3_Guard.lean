import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_HCancel
import DigitSums.H4P.HL.UR.CubeBox.IntMCGuard2

/-!
# App. G, d = 2 (MCQD3): `GuardMCQd` PROVED (the guard count of every label under `C2.jw`)

Port of `IntMC.guardMCP_of_parts` (`IntMCGuard2`) to the d = 2 family law: the `(x, M)` law is the
IntQ law `C2.jw` (weight `C2.Wext`, normalizer `C2.Z`, `M ∈ C2.Mset`), whose mass and stability are
the proved `H4.IntQU.massQUd_holds`, `stabilityQUd_holds` (no label dependence); the uniform count
is `IntMC.guard_countF` for the label polynomial `P(m x + ρ ι)` (degree 2, leading coefficient
`a₂ m² ≤ a₂ b²`, `IntMC.labPoly_facts`).

* `guard_mainGQ` (`IntMC.guard_mainG` with `C2.Mset`), **`guardMCQd_holds`** (PROVED, no input;
  `η` arbitrary).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4 H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono massQUd_holds stabilityQUd_holds
  hbound_explicitQU)
open scoped Classical

set_option maxHeartbeats 2000000 in
/-- `IntMC.guard_mainG` with the IntQ `M`-set `C2.Mset` (d = 2). -/
theorem guard_mainGQ (ct : Ctx) (J Wx : ℤ → ℕ → ℝ) (Zc : ℝ) (f : ℤ → ℤ) (l : ℕ) (θ Bm Bs Bc : ℝ)
    (hJ : ∀ x M, J x M = Wx x M / Zc / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card))
    (hJ0 : ∀ x M, 0 ≤ J x M) (hZ0 : 0 ≤ Zc)
    (hWout : ∀ (n : ℤ) M, ¬ (0 ≤ n ∧ n < 4 * (ct.Xn : ℤ)) → Wx n M = 0)
    (hmass : ∑ x ∈ range (4 * ct.Xn),
      |∑ M ∈ (C2.Mset ct), J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ Bm)
    (hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        |Wx (ct.pos x M u y) M - Wx x M| / Zc /
          (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ Bs)
    (hcount : (((range (4 * ct.Xn)).filter (fun n : ℕ =>
        dist1 (((f (n : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
          / (4 * (ct.b : ℝ) ^ ct.ν) ≤ Bc)
    (hB : 0 ≤ Bc + Bm + Bs) :
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((f (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) /
        ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ Bc + Bm + Bs := by
  set D : ℝ := (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y with hD
  set mk : ℤ → ℝ := fun n =>
    if dist1 (((f n : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ then 1 else 0 with hmk
  have hmk01 : ∀ n, 0 ≤ mk n ∧ mk n ≤ 1 := by
    intro n; simp only [hmk]; split_ifs <;> norm_num
  set den : ℝ := 4 * (ct.Xn : ℝ) * (C2.Mset ct).card with hden
  have hden0 : 0 ≤ den := by positivity
  set box := ct.ubox ×ˢ range ct.Y with hbox
  set F : (Fin ct.H → ℕ) × ℕ → ℝ := fun uy =>
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J x M * mk (ct.pos x M uy.1 uy.2) with hF
  have hcardF : ∀ (x : ℕ) (M : ℕ), (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((f (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
        = ∑ uy ∈ box, mk (ct.pos x M uy.1 uy.2) := by
    intro x M
    rw [Finset.natCast_card_filter]
  have e : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((f (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) / D
      = ∑ uy ∈ box, F uy / D := by
    calc _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ uy ∈ box,
          J x M * mk (ct.pos x M uy.1 uy.2) / D := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
          rw [hcardF, mul_sum, sum_div]
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ uy ∈ box, ∑ M ∈ (C2.Mset ct),
          J x M * mk (ct.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ uy ∈ box, ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          J x M * mk (ct.pos x M uy.1 uy.2) / D := sum_comm
      _ = _ := by
          refine sum_congr rfl fun uy _ => ?_
          simp only [hF, sum_div]
  rw [e]
  have hFb : ∀ uy ∈ box, F uy ≤ Bc + Bm + Bs := by
    rintro ⟨u, y⟩ huy
    rw [hbox, mem_product, mem_range] at huy
    obtain ⟨hu, hy⟩ := huy
    set S : ℕ → ℤ := fun M => (∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) + (ct.Q : ℤ) * y with hS
    have hpos : ∀ (x : ℤ) M, ct.pos x M u y = x + S M := by
      intro x M; simp only [Ctx.pos, hS]; ring
    have hA : ∀ (x : ℕ) M, J x M * mk (ct.pos x M u y) ≤
        J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
          |Wx (ct.pos x M u y) M - Wx x M| / Zc / den := by
      intro x M
      rw [hpos]
      have hj : J x M - J ((x : ℤ) + S M) M ≤
          |Wx ((x : ℤ) + S M) M - Wx x M| / Zc / den := by
        rw [hJ, hJ, ← sub_div, ← sub_div]
        apply div_le_div_of_nonneg_right _ hden0
        apply div_le_div_of_nonneg_right _ hZ0
        rw [abs_sub_comm]; exact le_abs_self _
      have h0 : 0 ≤ |Wx ((x : ℤ) + S M) M - Wx x M| / Zc / den := by
        positivity
      obtain ⟨m0, m1⟩ := hmk01 ((x : ℤ) + S M)
      have hjn := hJ0 x M
      have hjn' := hJ0 ((x : ℤ) + S M) M
      nlinarith
    have hB2 : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        |Wx (ct.pos x M u y) M - Wx x M| / Zc / den ≤ Bs := by
      refine le_trans ?_ (hstab u hu y hy)
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) (range (4 * ct.Xn)) := by
        intro a _ c _ h; simpa using h
      rw [← Finset.sum_image (f := fun x : ℤ => ∑ M ∈ (C2.Mset ct),
        |Wx (ct.pos x M u y) M - Wx x M| / Zc / den) hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        rw [mem_range] at hx
        rw [mem_Ico]
        constructor <;> push_cast <;> omega
      · intro _ _ _; exact sum_nonneg fun _ _ => by positivity
    set g : ℕ → ℤ → ℝ := fun M n => J n M * mk n with hg
    have hC : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
        ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J x M * mk x := by
      rw [sum_comm, sum_comm (s := range (4 * ct.Xn))]
      refine sum_le_sum fun M _ => ?_
      refine claim_guard_shift (4 * ct.Xn) (g M) (fun n => ?_) (fun n hn => ?_) (S M)
      · exact mul_nonneg (hJ0 n M) (hmk01 n).1
      · simp only [hg]
        rw [hJ, hWout n M (by push_cast at hn ⊢; exact hn)]
        simp
    have hNr : ((4 * ct.Xn : ℕ) : ℝ) = 4 * (ct.b : ℝ) ^ ct.ν := by
      simp [Ctx.Xn]
    have hD' : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J x M * mk x ≤ Bc + Bm := by
      have h1 : ∀ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J x M * mk x ≤
          mk x * ((4 * ct.Xn : ℕ) : ℝ)⁻¹ +
            |∑ M ∈ (C2.Mset ct), J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        rw [← sum_mul]
        obtain ⟨m0, m1⟩ := hmk01 x
        have := le_abs_self (∑ M ∈ (C2.Mset ct), J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have hs0 : 0 ≤ ∑ M ∈ (C2.Mset ct), J x M := sum_nonneg fun M _ => hJ0 x M
        have hab := abs_nonneg (∑ M ∈ (C2.Mset ct), J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have h3 : mk x * (∑ M ∈ (C2.Mset ct), J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
            ≤ mk x * |∑ M ∈ (C2.Mset ct), J x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| :=
          mul_le_mul_of_nonneg_left this m0
        have h4 := mul_le_of_le_one_left hab m1
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib]
      have h2 : ∑ x ∈ range (4 * ct.Xn), mk x * ((4 * ct.Xn : ℕ) : ℝ)⁻¹ ≤ Bc := by
        rw [← sum_mul, ← div_eq_mul_inv, hNr]
        refine le_trans (le_of_eq ?_) hcount
        congr 1
        rw [Finset.natCast_card_filter]
      linarith
    calc F (u, y) ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          (J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
            |Wx (ct.pos x M u y) M - Wx x M| / Zc / den) :=
          sum_le_sum fun x _ => sum_le_sum fun M _ => hA x M
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), J ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
          + ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct),
            |Wx (ct.pos x M u y) M - Wx x M| / Zc / den := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_add_distrib
      _ ≤ (Bc + Bm) + Bs := add_le_add (hC.trans hD') hB2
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

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
/-- **`GuardMCQd` PROVED** (d = 2) from the IntQ mass and stability (`massQUd_holds`,
`stabilityQUd_holds`). -/
theorem guardMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ) : GuardMCQd b d q := by
  have hms := regimeQU_and (massQUd_holds b hb d hd) (stabilityQUd_holds b hb d hd)
  intro mm E hE a0 c0 l' ha1 ha2 hc0 hs
  obtain ⟨k0, hk⟩ := hms mm E hE a0 c0 l' ha1 ha2 hc0 hs
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ mm := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Δk : ℝ := 2 * lam d / (mm : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨⟨cm, hcm, Gm⟩, ⟨c2, hc2, Gs⟩⟩ :=
    G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  set HmaxU : ℕ := ⌈4 * ((d : ℝ) + 1) / Δk⌉₊ with hHmaxU
  set εU : ℝ := χ * χ ^ (2 * HmaxU) * η1 with hεU
  have hεU0 : 0 < εU := by positivity
  have hεU1 : εU ≤ 1 := by
    have h1 : χ * χ ^ (2 * HmaxU) ≤ 1 := mul_le_one₀ hχ1 (by positivity) (pow_le_one₀ hχ.le hχ1)
    have hη1h : η1 ≤ 1 / 2 :=
      (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_left _ _))).le
    calc εU ≤ 1 * η1 := mul_le_mul_of_nonneg_right h1 hη1.le
      _ ≤ 1 := by linarith
  obtain ⟨τ, hτ, Hg0⟩ := guard_countF b hb d (by omega) εU hεU0 hεU1
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0' : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0', 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands _hCPM
  obtain ⟨Cm, hCm, νm, Hm⟩ := Gm P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cs2, hCs2, νs, Hs⟩ := Gs P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νg, Hg⟩ := Hg0 ((P.leadingCoeff : ℝ) * (b : ℝ) ^ d) CP
  subst hPd
  dsimp (config := { zeta := false }) only [withCP] at hbands Hm Hs ⊢
  set pr : Prm := ⟨mm, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔ : 0 < Dl P.natDegree pr := hΔk0
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    have hb' := hbands ν hν
    exact hbound_explicitQU P hd pr hE.1 ν1 bands hbands ν hν hCPν hν1
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hεε : ε = εU := rfl
  refine ⟨2 + 12 + Cm + Cs2, by positivity,
    max (max ν1 (max CP 1)) (max νg (max νm νs)), fun ν hν m ρ hF ι l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hm1' : 1 ≤ m := hF.1
  have hmb : m < b := hF.2.1
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hRb : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : ct.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (ct.R h : ℝ) ≤ X ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
        |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 /
          (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ Cs2 * X ^ (-c2) := by
    intro u hu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    refine Hs ν hνs (fun h _ => (u h : ℤ)) (fun _ => (y : ℤ)) (fun h _ => ?_) (fun _ => ?_)
    · have h1 : ((u h : ℤ) : ℝ) ≤ ct.R h := by
        have := Finset.mem_range.1 (hu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm).2
  have hwd : ε * ν ≤ ct.wd (ct.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν).H - 1)) * η1) * ν
    have hH := hHb ν hν1 hνCP hνone
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  have hl2' : (l : ℝ) ≤ P.natDegree * ν + CP - εU * ν := by
    have : (l : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + CP := hl2
    rw [← hεε]
    linarith
  -- the label polynomial
  set Q : ℤ[X] := P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι)) with hQ
  obtain ⟨hQd, hQl⟩ := labPoly_facts P m (ρ ι) hm1'
  have hQl0 : 0 < Q.leadingCoeff := by
    rw [hQl]; exact mul_pos hlead (pow_pos (by exact_mod_cast (by omega : 0 < m)) _)
  have hQlc : (Q.leadingCoeff : ℝ) ≤ (P.leadingCoeff : ℝ) * (b : ℝ) ^ P.natDegree := by
    rw [hQl]; push_cast
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hlead.le)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmb.le) _
  have hQev : ∀ n : ℤ, Q.eval n = P.eval ((m : ℤ) * n + ρ ι) := by
    intro n; simp [hQ, eval_comp]
  have hcount := Hg ν hνg Q hQd hQl0 hQlc l hl1' hl2' (X ^ (-c4)) (by positivity)
  have hmain := guard_mainGQ ct (C2.jw ct) (C2.Wext ct 1) (C2.Z ct 1)
    (fun n => P.eval ((m : ℤ) * n + ρ ι)) l (X ^ (-c4)) (Cm * X ^ (-cm)) (Cs2 * X ^ (-c2))
    (2 * X ^ (-c4) + 12 * X ^ (-τ)) (fun x M => rfl) (fun x M => C2.jw_nonneg ct x M)
    (C2.Z_nonneg ct 1) (fun n M hn => by unfold C2.Wext; rw [if_neg hn]) hmass hstab
    (by simp only [hQev] at hcount; exact hcount) (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hCs2
  nlinarith

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.guard_mainGQ
#print axioms H4P.HL.UR.DC.IntMCQD2.guardMCQd_holds
