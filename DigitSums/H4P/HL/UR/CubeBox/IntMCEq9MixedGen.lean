import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9MixedFinal
import DigitSums.H4P.HL.UR.CubeBox.IntMCRegP

/-!
# f4p: the `F4P` bound over any regime (in particular `RegimeUP`)

The proofs of `eq9_excmassMC`, `eq9_mixedHarmMC`, `eq9F4MC_of` use the regime only through
`mono`, `and` and the lift of `RegimeU` facts. Here they are restated for any regime former
`Reg` with these three properties (`…MR`), and instantiated at mcA's `RegimeUP`
(`SepOK⁺` as input, `k` after `c₀⁺`), where `MassMCP`/`StabilityMCP` live:

* `Eq5MCP` (**OPEN**, the `RegimeUP` form of `Eq5MC`), `Eq9BndMCP` (the `RegimeUP` form of
  `Eq9BndMC`), lifts `eq5MCP_of` (`Eq5MC` unguarded or guarded → `Eq5MCP`),
  `eq9BndMCP_of_guard`;
* **`eq9F4MCP_of : StabilityMCP → MassMCP → Eq5MCP → Eq9BndMCP b d q MC.F4P`** (PROVED).

Consuming `Eq9BndMCP … F4P` needs the `RegimeUP` rerun of mcL's §7 chain (`eq9W_of_bnds`,
(B), `F1pP`), which is not done here (mechanical: the same `…MR` generalization).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

set_option maxHeartbeats 4000000 in
/-- **PROVED** (from the family stability and mass bodies and `Eq5MC`, any guard `G`): the
family-law mass of the exceptional set (7) of the distinguished quadratic coefficient at `z_0`
is a power (port of `eq9_excmassU`; saving `min(min c₂ (c₅/2)) (θ_Y/4)`, `ℓ₁ = 1/1000`). -/
theorem eq9_excmassMR (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (Reg : (Prm → Prop) → Prop)
    (hmono : ∀ {Φ Ψ : Prm → Prop}, Reg Φ → (∀ pr, Φ pr → Ψ pr) → Reg Ψ)
    (hand : ∀ {Φ Ψ : Prm → Prop}, Reg Φ → Reg Ψ → Reg (fun pr => Φ pr ∧ Ψ pr))
    (hlift : ∀ {Φ : Prm → Prop}, RegimeU d Φ → Reg Φ)
    (hS : (Reg (fun pr => G pr → ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))))
    (hM : (Reg (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))))
    (h5 : (Reg (fun pr => G pr → ∃ c1 : ℝ, 0 < c1 ∧ 10 * pr.η1 < c1 ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
          (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
          ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
              ((MC.jwP (cts ν) m ρ x M : ℝ) : ℂ) *
              H4.Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
                (((hasseDeriv 2 (derivative (MC.labCtx (cts ν) m ρ (lab0 q)).P)).eval (x : ℤ) : ℤ) : ℝ)
                  / (b : ℝ) ^ (cts ν).B)‖
            ≤ C * ((b : ℝ) ^ ν) ^ (-c1))))) :
    Reg (fun pr => G pr → ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
      ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ (hh : Fin (cts ν).H) (l k : ℤ), 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → k ≠ 0 →
        (|k| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
        ∑ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ∑ u ∈ (cts ν).ubox,
          (if claim_eq9_exc (MC.labCtx (cts ν) m ρ (lab0 q)) hh M
              ((x : ℤ) + ∑ h : Fin (cts ν).H, (cts ν).q h M * (u h : ℤ)) (k * l)
            then MC.jwP (cts ν) m ρ x M * ∏ h : Fin (cts ν).H, (((cts ν).R h : ℝ))⁻¹ else 0)
          ≤ C * (cts ν).Xr ^ (-θ))) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine hmono (hand (hlift hb2) (hand (hlift (eq9_basic3U d hd)) (hand hS
    (hand hM (hand h5 (hlift (lGrowthU_holds b hb d hd))))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨_, hηΔ0, _, _⟩, hS', hM', h5', hLg⟩ hg
  obtain ⟨c2, hc2, ηs, hηs, hst⟩ := hS' hg
  obtain ⟨cm, hcm, ηm, hηm, hms⟩ := hM' hg
  obtain ⟨c5, hc5, hηc, η5, hη5, H5⟩ := h5' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  set η1 := pr.η1 with hη1def
  set χ := pr.χ with hχdef
  refine ⟨min (min c2 (c5 / 2)) (θY / 4), lt_min (lt_min hc2 (by positivity)) (by positivity),
    1 / 1000, by norm_num, fun ℓ hℓ hℓ' => ⟨min (min ηs ηm) η5,
      lt_min (lt_min hηs hηm) hη5, ?_⟩⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C2, hC2, νs, Hs⟩ := hst P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C5, hC5, ν5, H5'⟩ := H5 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 16
  refine ⟨C2 + 64 * (1 + Cm) + 4 * C5, by positivity,
    max (max (max νs νm) (max νY ν5)) (max n2 1), fun ν hν m ρ hF hh l k hl1 hl2 hk0 hkY => ?_⟩
  have hνs : νs ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hν5 : ν5 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hb1' : 1 ≤ b := by omega
  have hFs : FamOK b ν ηs m ρ :=
    famOK_mono hb1' (le_trans (min_le_left _ _) (min_le_left _ _)) hF
  have hFm : FamOK b ν ηm m ρ :=
    famOK_mono hb1' (le_trans (min_le_left _ _) (min_le_right _ _)) hF
  have hF5 : FamOK b ν η5 m ρ := famOK_mono hb1' (min_le_right _ _) hF
  have hm1 : 1 ≤ m := hF.1
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  set ct0 : Ctx := MC.labCtx ct m ρ (lab0 q) with hct0
  have hB0 : ct0.B = ct.B := MC.labCtx_B ct m ρ hm1 (lab0 q)
  have hηΔ : ct.pr.η1 ≤ ct.Δ / 10 := by
    have h := hηΔ0
    rw [← hPd] at h
    exact h
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hηH1 : ct.η ct.H ≤ η1 := by
    show χ ^ (2 * ct.H) * η1 ≤ η1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hθη : θY ≤ ct.η hh := by
    have hηH : ct.η ct.H ≤ ct.η hh := by
      show χ ^ (2 * ct.H) * η1 ≤ χ ^ (2 * (hh : ℕ)) * η1
      have : χ ^ (2 * ct.H) ≤ χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; change (hh : ℕ) < ct.H at this; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set η := ct.η hh with hηdef
  have hη1' : η ≤ η1 := by
    show χ ^ (2 * (hh : ℕ)) * η1 ≤ η1
    have : χ ^ (2 * (hh : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  set Gn := ct.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (η / 2) := hrp _ _ (by linarith)
    have e2 : X ^ (η / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H2 ν hn2'
    nlinarith
  have hG16 : (16 : ℝ) ≤ Gn := (H2 ν hn2').trans hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hGup : (Gn : ℝ) ≤ X ^ (η / 2) := by
    show ((⌊X ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
    exact Nat.floor_le (by positivity)
  set kk : ℤ := k * l with hkk
  set δ : ℝ := (Gn : ℝ) ^ (-(1.9 : ℝ)) with hδdef
  set V : ℕ := ⌊(Gn : ℝ) ^ (0.05 : ℝ)⌋₊ with hV
  set θv : ℕ → ℕ → ℕ → ℝ := fun v x M => v * kk * (ct.q hh M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative ct0.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct0.B with hθv
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ MC.jwP ct m ρ x M := fun x M => MC.jwP_nonneg ct m ρ x M
  -- step 1: transfer
  have ht := MC.transferM ct m ρ hb hη hχ hχ1 hηΔ C2 c2 (Hs ν hνs m ρ hFs)
    (fun z M => claim_eq9_exc ct0 hh M z kk)
  -- step 2: union over v
  have hunion : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if claim_eq9_exc ct0 hh M (x : ℤ) kk then MC.jwP ct m ρ x M else 0) ≤
      ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) := by
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm (s := Finset.Icc 1 V)]
    refine Finset.sum_le_sum fun M _ => ?_
    have hnn : ∀ v ∈ Finset.Icc 1 V, 0 ≤ (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) :=
      fun v _ => by split_ifs <;> [exact hjw0 _ _; exact le_rfl]
    split_ifs with hex
    · obtain ⟨v, hv1, hvG, hdv⟩ := hex
      have hvV : v ∈ Finset.Icc 1 V := Finset.mem_Icc.2 ⟨hv1, Nat.le_floor hvG⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hvV)
      have : H4.dist1 (θv v x M) ≤ δ := hdv
      rw [if_pos this]
    · exact Finset.sum_nonneg hnn
  -- the mass
  have hW : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm m ρ hFm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- size of the multipliers
  have hk : (|kk| : ℝ) ≤ X ^ (0.101 * η1) := by
    have hYa : (ct.Y : ℝ) ≤ X ^ η1 := by
      have : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
        show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
        exact Nat.floor_le (by positivity)
      exact this.trans (hrp _ _ hηH1)
    have hm' : (|k| : ℝ) ≤ X ^ (0.001 * η1) := by
      refine hkY.trans ?_
      calc ((ct.Y : ℝ)) ^ (0.001 : ℝ) ≤ (X ^ η1) ^ (0.001 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hYa (by norm_num)
        _ = X ^ (0.001 * η1) := by rw [← Real.rpow_mul hX0.le]; ring_nf
    have hL := claim_eq9_L_le ct hb ℓ hℓ.le hη hχ hχ1
    have hl' : (|l| : ℝ) ≤ X ^ (0.1 * η1) := by
      have h1 : (|l| : ℝ) ≤ ((ct.L ℓ : ℝ)) ^ 100 := by
        have : ((|l| : ℤ) : ℝ) ≤ (((ct.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
        push_cast at this; exact this
      refine h1.trans ?_
      calc ((ct.L ℓ : ℝ)) ^ 100 ≤ (X ^ (ℓ * η1)) ^ (100 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hL 100
        _ = X ^ (ℓ * η1 * 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_cast
        _ ≤ X ^ (0.1 * η1) := hrp _ _ (by
            have := mul_le_mul_of_nonneg_right hℓ'.le hη.le; linarith)
    rw [hkk]; push_cast
    rw [abs_mul]
    calc |(k : ℝ)| * |(l : ℝ)| ≤ X ^ (0.001 * η1) * X ^ (0.1 * η1) :=
          mul_le_mul hm' hl' (abs_nonneg _) (by positivity)
      _ = X ^ (0.101 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
  -- step 3: the Fejér majorant for each v
  set H : ℕ := ⌊(Gn : ℝ) ^ (1.9 : ℝ) / 16⌋₊ with hHdef
  have hG1 : (1 : ℝ) ≤ Gn := by linarith
  have hG19 : (Gn : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
    calc (Gn : ℝ) = (Gn : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
  have hGp : 0 < (Gn : ℝ) ^ (1.9 : ℝ) := by positivity
  have hHlt : (Gn : ℝ) ^ (1.9 : ℝ) / 16 < H + 1 := Nat.lt_floor_add_one _
  have hHle : (H : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) / 16 := Nat.floor_le (by positivity)
  have hδinv : δ = ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ := by rw [hδdef, Real.rpow_neg hGpos.le]
  have hδH : δ ≤ 1 / (8 * ((H : ℝ) + 1)) := by
    rw [hδinv, inv_eq_one_div, div_le_div_iff₀ hGp (by positivity)]
    linarith
  have hstep3 : ∀ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) ≤
      64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5)) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.1 hv).1
    have hvV : v ≤ V := (Finset.mem_Icc.1 hv).2
    set S := Finset.range (4 * ct.Xn) ×ˢ ct.Mset with hS
    have hε : ∀ r : ℤ, r ≠ 0 → |r| ≤ H →
        ‖∑ p ∈ S, ((MC.jwP ct m ρ p.1 p.2 : ℝ) : ℂ) * DigitSums.ErdosTuran.e (r * θv v p.1 p.2)‖ ≤
          C5 * X ^ (-c5) := by
      intro r hr hrH
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
      have hne : r * (v : ℤ) * kk ≠ 0 :=
        mul_ne_zero (mul_ne_zero hr (by exact_mod_cast (by omega : v ≠ 0)))
          (mul_ne_zero hk0 hl0)
      have hsz : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| ≤ X ^ (0.01 : ℝ) := by
        have hr' : (|r| : ℝ) ≤ (Gn : ℝ) ^ (1.9 : ℝ) := by
          have : (|r| : ℝ) ≤ (H : ℝ) := by exact_mod_cast hrH
          linarith
        have hv' : (v : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
          have : (v : ℝ) ≤ (V : ℝ) := by exact_mod_cast hvV
          exact this.trans (Nat.floor_le (by positivity))
        have hG195 : (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.975 * η1) := by
          rw [← Real.rpow_add hGpos]
          calc (Gn : ℝ) ^ ((1.9 : ℝ) + 0.05) ≤ (X ^ (η / 2)) ^ ((1.9 : ℝ) + 0.05) :=
                Real.rpow_le_rpow hGpos.le hGup (by norm_num)
            _ = X ^ (0.975 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
            _ ≤ X ^ (0.975 * η1) := hrp _ _ (by linarith)
        have e : |(((r * (v : ℤ) * kk : ℤ)) : ℝ)| = |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| := by
          push_cast; rw [abs_mul, abs_mul, Nat.abs_cast]
        rw [e]
        calc |(r : ℝ)| * (v : ℝ) * |(kk : ℝ)| ≤ (Gn : ℝ) ^ (1.9 : ℝ) * (Gn : ℝ) ^ (0.05 : ℝ) *
              X ^ (0.101 * η1) :=
            mul_le_mul (mul_le_mul hr' hv' (Nat.cast_nonneg _) (by positivity)) hk (abs_nonneg _)
              (by positivity)
          _ ≤ X ^ (0.975 * η1) * X ^ (0.101 * η1) :=
              mul_le_mul_of_nonneg_right hG195 (by positivity)
          _ = X ^ (1.076 * η1) := by rw [← Real.rpow_add hX0]; ring_nf
          _ ≤ X ^ (0.01 : ℝ) := hrp _ _ (by linarith)
      have h5 := H5' ν hν5 m ρ hF5 hh hh.2 (r * (v : ℤ) * kk) hne hsz
      refine le_of_eq_of_le ?_ h5
      rw [hS, Finset.sum_product]
      refine congrArg norm (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_)
      have harg : (r : ℝ) * θv v x M = ((r * (v : ℤ) * kk : ℤ) : ℝ) * (ct.q hh M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative ct0.P)).eval (x : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B := by
        simp only [hθv]; rw [hB0]; push_cast; ring
      rw [← H4.pac_e_eq, harg]
    have hfej := claim_eq9_fejer S (fun p => MC.jwP ct m ρ p.1 p.2) (fun p => hjw0 _ _)
      (fun p => θv v p.1 p.2) H δ hδH (C5 * X ^ (-c5)) (by positivity) hε
    have hlhs : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) =
        ∑ p ∈ S, (if δ < H4.dist1 (θv v p.1 p.2) then 0 else MC.jwP ct m ρ p.1 p.2) := by
      rw [hS, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      by_cases hd : H4.dist1 (θv v x M) ≤ δ
      · rw [if_pos hd, if_neg (not_lt.2 hd)]
      · rw [if_neg hd, if_pos (lt_of_not_ge hd)]
    have hWS : ∑ p ∈ S, MC.jwP ct m ρ p.1 p.2 ≤ 1 + Cm := by
      rw [hS, Finset.sum_product]; exact hW
    have hWS0 : 0 ≤ ∑ p ∈ S, MC.jwP ct m ρ p.1 p.2 := Finset.sum_nonneg fun p _ => hjw0 _ _
    rw [hlhs]
    refine hfej.trans ?_
    have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have : 4 * (∑ p ∈ S, MC.jwP ct m ρ p.1 p.2) / ((H : ℝ) + 1) ≤ 64 * (1 + Cm) * δ := by
      rw [div_le_iff₀ hH1, hδinv]
      have h1 : 4 * (∑ p ∈ S, MC.jwP ct m ρ p.1 p.2) ≤ 4 * (1 + Cm) := by linarith
      have h2 : 4 * (1 + Cm) = 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ *
          ((Gn : ℝ) ^ (1.9 : ℝ) / 16) := by field_simp; ring
      have h3 : 64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((Gn : ℝ) ^ (1.9 : ℝ) / 16) ≤
          64 * (1 + Cm) * ((Gn : ℝ) ^ (1.9 : ℝ))⁻¹ * ((H : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hHlt.le (by positivity)
      linarith
    linarith
  -- step 4: assemble
  have hsum4 : ∑ v ∈ Finset.Icc 1 V, ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      (if H4.dist1 (θv v x M) ≤ δ then MC.jwP ct m ρ x M else 0) ≤
      (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) := by
    refine (Finset.sum_le_sum hstep3).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ((V + 1 - 1 : ℕ) : ℝ) ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
      rw [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
    exact mul_le_mul_of_nonneg_right this (by rw [hδinv]; positivity)
  have hA : (Gn : ℝ) ^ (0.05 : ℝ) * δ ≤ X ^ (-(θY / 4)) := by
    rw [hδdef, ← Real.rpow_add hGpos]
    calc (Gn : ℝ) ^ ((0.05 : ℝ) + -(1.9 : ℝ)) ≤ (Gn : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hG1 (by norm_num)
      _ ≤ (X ^ (θY / 4)) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hGX (by norm_num)
      _ = X ^ (-(θY / 4)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
  have hB : (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (-(c5 / 2)) := by
    have : (Gn : ℝ) ^ (0.05 : ℝ) ≤ X ^ (0.025 * η1) := by
      calc (Gn : ℝ) ^ (0.05 : ℝ) ≤ (X ^ (η / 2)) ^ (0.05 : ℝ) :=
            Real.rpow_le_rpow hGpos.le hGup (by norm_num)
        _ = X ^ (0.025 * η) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ X ^ (0.025 * η1) := hrp _ _ (by linarith)
    calc (Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5) ≤ X ^ (0.025 * η1) * X ^ (-c5) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = X ^ (0.025 * η1 + -c5) := by rw [← Real.rpow_add hX0]
      _ ≤ X ^ (-(c5 / 2)) := hrp _ _ (by linarith)
  have hpow : ∀ e, min (min c2 (c5 / 2)) (θY / 4) ≤ e →
      X ^ (-e) ≤ X ^ (-min (min c2 (c5 / 2)) (θY / 4)) := fun e he => hrp _ _ (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow c2 (le_trans (min_le_left _ _) (min_le_left _ _))) hC2
  have a2 := mul_le_mul_of_nonneg_left (hpow (θY / 4) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (c5 / 2) (le_trans (min_le_left _ _) (min_le_right _ _)))
    (by positivity : (0 : ℝ) ≤ 4 * C5)
  have hht : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      (if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) kk
        then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) ≤
      (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (if claim_eq9_exc ct0 hh M (x : ℤ) kk then MC.jwP ct m ρ x M else 0)) + C2 * X ^ (-c2) := ht
  change _ ≤ (C2 + 64 * (1 + Cm) + 4 * C5) * X ^ (-min (min c2 (c5 / 2)) (θY / 4))
  refine hht.trans ?_
  have hC : (Gn : ℝ) ^ (0.05 : ℝ) * (64 * (1 + Cm) * δ + 4 * (C5 * X ^ (-c5))) =
      64 * (1 + Cm) * ((Gn : ℝ) ^ (0.05 : ℝ) * δ) + 4 * C5 * ((Gn : ℝ) ^ (0.05 : ℝ) * X ^ (-c5)) := by
    ring
  have b1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 64 * (1 + Cm))
  have b2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * C5)
  have := hunion.trans hsum4
  linarith



set_option maxHeartbeats 4000000 in
/-- **PROVED**: the harmonics of the family mixed phase at `(ω ≠ 0, ι)` are power-small
(port of `eq9_mixedHarmU`). -/
theorem eq9_mixedHarmMR (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (Reg : (Prm → Prop) → Prop)
    (hmono : ∀ {Φ Ψ : Prm → Prop}, Reg Φ → (∀ pr, Φ pr → Ψ pr) → Reg Ψ)
    (hand : ∀ {Φ Ψ : Prm → Prop}, Reg Φ → Reg Ψ → Reg (fun pr => Φ pr ∧ Ψ pr))
    (hlift : ∀ {Φ : Prm → Prop}, RegimeU d Φ → Reg Φ)
    (hS : (Reg (fun pr => G pr → ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))))
    (hM : (Reg (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))))
    (h5 : (Reg (fun pr => G pr → ∃ c1 : ℝ, 0 < c1 ∧ 10 * pr.η1 < c1 ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
          (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
          ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
              ((MC.jwP (cts ν) m ρ x M : ℝ) : ℂ) *
              H4.Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
                (((hasseDeriv 2 (derivative (MC.labCtx (cts ν) m ρ (lab0 q)).P)).eval (x : ℤ) : ℤ) : ℝ)
                  / (b : ℝ) ^ (cts ν).B)‖
            ≤ C * ((b : ℝ) ^ ν) ^ (-c1))))) :
    Reg (fun pr => G pr → ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧
      ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 → ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
        ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
        FamOK b ν η m ρ → ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
        (ω ≠ fun _ => false) → ∀ ι : Fin q → Bool, ∀ k : ℤ, k ≠ 0 →
        (|k| : ℝ) ≤ ((cts ν).Y : ℝ) ^ (0.001 : ℝ) →
          MC.hsumP (cts ν) m ρ ms l n v ω ι k ≤ C * (cts ν).Xr ^ (-θ))) := by
  have hb2 : RegimeU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  refine hmono (hand (hlift hb2) (hand (hlift (eq9_tweylMC b hb d hd q))
      (hand (eq9_excmassMR G b hb d hd q Reg hmono hand hlift hS hM h5)
        (hand hM (hlift (lGrowthU_holds b hb d hd)))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, ⟨θb, hθb, htw⟩, hex', hM', hLg⟩ hg
  obtain ⟨θc, hθc, ℓc, hℓc, hex⟩ := hex' hg
  obtain ⟨cm, hcm, ηm, hηm, hms⟩ := hM' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min (min θb θc) (θY / 2), lt_min (lt_min hθb hθc) (by positivity), ℓc, hℓc,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨ηc, hηc, hexP⟩ := hex ℓ hℓ hℓ'
  refine ⟨min ηc ηm, lt_min hηc hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := htw P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cc, hCc, νc, HC⟩ := hexP P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cc + Cb * (1 + Cm) + 4 * (1 + Cm), by positivity,
    max (max (max νb νc) (max νm νY)) (max n2 1),
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω hω ι k hk0 hkY => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνc : νc ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hb1' : 1 ≤ b := by omega
  have hFc : FamOK b ν ηc m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFm : FamOK b ν ηm m ρ := famOK_mono hb1' (min_le_right _ _) hF
  have hm1 : 1 ≤ m := hF.1
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  set ct0 : Ctx := MC.labCtx ct m ρ (lab0 q) with hct0
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ MC.jwP ct m ρ x M := fun x M => MC.jwP_nonneg ct m ρ x M
  -- mass
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm m ρ hFm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hM0 : 0 ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hjw0 _ _
  -- Y ≥ X^θY and G/R
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have hθη : ∀ hh : Fin ct.H, θY ≤ ct.η hh := by
    intro hh
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  have hG1 : ∀ hh : Fin ct.H, 1 ≤ ct.G hh := by
    intro hh
    show 1 ≤ ⌊X ^ (ct.η hh / 2)⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  have h6 : ∀ hh : Fin ct.H, (ct.G hh : ℝ) / ct.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hθη' := hθη hh
    set η := ct.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη')
    have hG : (ct.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (ct.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < ct.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (ct.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (ct.R hh : ℝ) := by gcongr
  have hR1 : ∀ hh : Fin ct.H, 1 ≤ ct.R hh := by
    intro hh
    show 1 ≤ ⌊X ^ ct.η hh⌋₊
    refine Nat.le_floor ?_
    push_cast
    exact Real.one_le_rpow hX1 (by have := hθη hh; linarith)
  -- the move
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin ct.H → ℕ → ℕ → (Fin ct.H → ℕ) → ℝ, Λ = fun (hh : Fin ct.H) (x M : ℕ) (u : Fin ct.H → ℕ) =>
    if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l) then 1
    else Cb * X ^ (-θb) := ⟨_, rfl⟩
  obtain ⟨hh, hmove⟩ := MC.moveP ct m ρ hG1 hR1 ms hs l n v ω hω ι k Λ (by
    intro ιL hh x M u p c
    simp only [hΛ]
    split_ifs with he
    · exact MC.tsumP_le_one ct m ρ ιL hh M p c _ _
    · exact HB ν hνb m ρ hm1 ιL hh M p c _ (k * l) he)
  have hP0 : 0 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  have hsumu : ∑ u ∈ ct.ubox, ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 := by
    unfold Ctx.ubox
    rw [← Finset.prod_univ_sum (ι := Fin ct.H) (fun h => Finset.range (ct.R h))
      (fun h (_ : ℕ) => ((ct.R h : ℝ))⁻¹)]
    refine Finset.prod_le_one₀ (fun h _ => ?_) fun h _ => ?_
    · exact Finset.sum_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      by_cases h0 : (ct.R h : ℝ) = 0
      · simp [h0]
      · rw [mul_inv_cancel₀ h0]
  have hCbX : 0 ≤ Cb * X ^ (-θb) := by positivity
  have hsplit : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      MC.jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u) ≤
      Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
    have hexc := HC ν hνc m ρ hFc hh l k hl1 hl2 hk0 hkY
    have e1 : ∀ (x M : ℕ) (u : Fin ct.H → ℕ), MC.jwP ct m ρ x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * Λ hh x M u ≤
        (if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l)
          then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
        Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
      intro x M u
      have h0 : 0 ≤ MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := mul_nonneg (hjw0 _ _) hP0
      simp only [hΛ]
      split_ifs
      · nlinarith
      · linarith
    have e2 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ ≤ 1 + Cm := by
      refine le_trans ?_ h5
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
      rw [← Finset.mul_sum]
      calc MC.jwP ct m ρ x M * _ ≤ MC.jwP ct m ρ x M * 1 := mul_le_mul_of_nonneg_left hsumu (hjw0 _ _)
        _ = _ := mul_one _
    calc _ ≤ ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
          ((if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l)
            then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0) +
          Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ =>
            Finset.sum_le_sum fun u _ => e1 x M u
      _ = (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            (if claim_eq9_exc ct0 hh M ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) (k * l)
              then MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ else 0)) +
          ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
            Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ Cc * X ^ (-θc) + Cb * X ^ (-θb) * (1 + Cm) := by
          refine add_le_add hexc ?_
          have eq : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
              Cb * X ^ (-θb) * (MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹)) =
              Cb * X ^ (-θb) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
                MC.jwP ct m ρ x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
            simp only [Finset.mul_sum]
          rw [eq]
          exact mul_le_mul_of_nonneg_left e2 hCbX
  have hpow : ∀ e, min (min θb θc) (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min (min θb θc) (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θc (le_trans (min_le_left _ _) (min_le_right _ _))) hCc
  have a2 := mul_le_mul_of_nonneg_left
    (hpow θb (le_trans (min_le_left _ _) (min_le_left _ _))) (by positivity : (0 : ℝ) ≤ Cb * (1 + Cm))
  have a3 := mul_le_mul_of_nonneg_left (hpow (θY / 2) (min_le_right _ _))
    (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have herr : 2 * ((ct.G hh : ℝ) / ct.R hh) * ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn),
      ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M ≤ 4 * (1 + Cm) * X ^ (-(θY / 2)) := by
    have := h6 hh
    have hGR : 0 ≤ (ct.G hh : ℝ) / ct.R hh := by positivity
    calc _ ≤ 2 * (2 * X ^ (-(θY / 2))) * (1 + Cm) := by gcongr
      _ = _ := by ring
  change MC.hsumP ct m ρ ms l n v ω ι k ≤ (Cc + Cb * (1 + Cm) + 4 * (1 + Cm)) *
    X ^ (-min (min θb θc) (θY / 2))
  refine le_trans hmove ?_
  have : Cb * X ^ (-θb) * (1 + Cm) = Cb * (1 + Cm) * X ^ (-θb) := by ring
  linarith



set_option maxHeartbeats 4000000 in
/-- **PROVED**: the `F4P` bound (family form of `claim_eq9_mixed_path`), from the family
stability and mass bodies and `Eq5MC`, under any guard `G` (port of `eq9MixedPathU_holds`). -/
theorem eq9F4MR_of (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (Reg : (Prm → Prop) → Prop)
    (hmono : ∀ {Φ Ψ : Prm → Prop}, Reg Φ → (∀ pr, Φ pr → Ψ pr) → Reg Ψ)
    (hand : ∀ {Φ Ψ : Prm → Prop}, Reg Φ → Reg Ψ → Reg (fun pr => Φ pr ∧ Ψ pr))
    (hlift : ∀ {Φ : Prm → Prop}, RegimeU d Φ → Reg Φ)
    (hS : (Reg (fun pr => G pr → ∃ c2 : ℝ, 0 < c2 ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |MC.WextP (cts ν) m ρ 1
              (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - MC.WextP (cts ν) m ρ 1 x M| / MC.ZP (cts ν) m 1
              / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2)))))
    (hM : (Reg (fun pr => G pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
      (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))))
    (h5 : (Reg (fun pr => G pr → ∃ c1 : ℝ, 0 < c1 ∧ 10 * pr.η1 < c1 ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
        ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
          (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
          ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
              ((MC.jwP (cts ν) m ρ x M : ℝ) : ℂ) *
              H4.Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
                (((hasseDeriv 2 (derivative (MC.labCtx (cts ν) m ρ (lab0 q)).P)).eval (x : ℤ) : ℤ) : ℝ)
                  / (b : ℝ) ^ (cts ν).B)‖
            ≤ C * ((b : ℝ) ^ ν) ^ (-c1))))) :
    Reg (fun pr => G pr → ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
      ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
        FamOK b ν η m ρ → ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
        ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
          |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
            ∀ ι : Fin q → Bool, MC.F4P (cts ν) m ρ ℓ N ms l n v ω ι ≤ C * (cts ν).Xr ^ (-θ))) := by
  refine hmono (hand (eq9_mixedHarmMR G b hb d hd q Reg hmono hand hlift hS hM h5)
    (hand hM (hlift (lGrowthU_holds b hb d hd)))) ?_
  rintro pr ⟨hH', hM', hLg⟩ hg
  obtain ⟨θh, hθh, ℓ1, hℓ1, HH⟩ := hH' hg
  obtain ⟨cm, hcm, ηm, hηm, hms⟩ := hM' hg
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (0.249 * θY) (by positivity) 16
  refine ⟨min θh (0.001 * θY), lt_min hθh (by positivity), ℓ1, hℓ1, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨ηh, hηh, HH'⟩ := HH ℓ hℓ hℓ' Nmax
  refine ⟨min ηh ηm, lt_min hηh hηm, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νh, HC⟩ := HH' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨4 * (1 + Cm) + 4 * C, by positivity, max (max νh νm) (max νY (max n2 1)),
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω ι => ?_⟩
  have hνh : νh ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hb1' : 1 ≤ b := by omega
  have hFh : FamOK b ν ηh m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFm : FamOK b ν ηm m ρ := famOK_mono hb1' (min_le_right _ _) hF
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hRHS0 : 0 ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (MC.smassP_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hω).le.trans hRHS0
  -- Y ≥ X^θY
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (Real.one_le_rpow hX1 hθY.le) hY
  -- parameters of the majorant
  set Hn : ℕ := ⌊(ct.Y : ℝ) ^ (0.001 : ℝ)⌋₊ with hHn
  have hYa : (1 : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hHle : (Hn : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Nat.floor_le (by positivity)
  have hHlt : (ct.Y : ℝ) ^ (0.001 : ℝ) < Hn + 1 := Nat.lt_floor_add_one _
  have hδ : claim_eq9_Yq ct ≤ 1 / (8 * ((Hn : ℝ) + 1)) := by
    have h16 : (16 : ℝ) ≤ (ct.Y : ℝ) ^ (0.249 : ℝ) := by
      have := H2 ν hn2'
      calc (16 : ℝ) ≤ X ^ (0.249 * θY) := this
        _ = (X ^ θY) ^ (0.249 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have hH1 : (Hn : ℝ) + 1 ≤ 2 * (ct.Y : ℝ) ^ (0.001 : ℝ) := by linarith
    have hsplit : (ct.Y : ℝ) ^ (0.25 : ℝ) = (ct.Y : ℝ) ^ (0.249 : ℝ) * (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
    have hq : claim_eq9_Yq ct = ((ct.Y : ℝ) ^ (0.25 : ℝ))⁻¹ := by
      unfold claim_eq9_Yq; rw [Real.rpow_neg hY0.le]; norm_num
    rw [hq, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, hsplit]
    have hp : 0 < (ct.Y : ℝ) ^ (0.001 : ℝ) := by positivity
    nlinarith
  -- reduction to an arc of the phase
  set θs : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ :=
    fun x M u t t' => MC.mphaseP ct m ρ ms x M u t t' l n v ω ι with hθs
  have h1 := MC.smassP_anti ct m ρ ms
    (fun x M u t t' => claim_eq9_Yq ct ≤ H4.dist1 (θs x M u t t'))
    (fun x M u t t' => (ω = fun _ => false) ∨ MC.T3P ct m ρ ms x M u t t' l n v ω ι)
    (fun x M u t t' h => Or.inr (Or.inr h))
  set PS := Finset.Ico ct.Xn (2 * ct.Xn) ×ˢ (ct.Mset ×ˢ (ct.ubox ×ˢ (ct.tbox ms.s ×ˢ ct.tbox ms.s)))
    with hPS
  set wp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => MC.lawWP ct m ρ ms p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hwp
  set θp : ℕ × ℕ × (Fin ct.H → ℕ) × (Fin N → ℕ) × (Fin N → ℕ) → ℝ :=
    fun p => θs (p.1 : ℤ) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with hθp
  have h2 : MC.smassP ct m ρ ms (fun x M u t t' => claim_eq9_Yq ct ≤ H4.dist1 (θs x M u t t')) ≤
      ∑ p ∈ PS, (if claim_eq9_Yq ct < H4.dist1 (θp p) then 0 else wp p) := by
    rw [hPS, claim_eq9_flat ct ms.s (fun x M u t t' =>
      if claim_eq9_Yq ct < H4.dist1 (θs (x : ℤ) M u t t') then 0 else MC.lawWP ct m ρ ms x M u t t')]
    unfold MC.smassP
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
      Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
    have hw := MC.lawWP_nonneg ct m ρ ms (x : ℤ) M u t t'
    by_cases ha : claim_eq9_Yq ct ≤ H4.dist1 (θs (x : ℤ) M u t t')
    · rw [if_pos ha]; split_ifs <;> linarith
    · rw [if_neg ha, if_neg (fun h => ha h.le)]
  have hε : ∀ k : ℤ, k ≠ 0 → |k| ≤ Hn →
      ‖∑ p ∈ PS, (wp p : ℂ) * DigitSums.ErdosTuran.e (k * θp p)‖ ≤ C * X ^ (-θh) := by
    intro k hk hkH
    have hkY : (|k| : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
      have : (|k| : ℝ) ≤ (Hn : ℝ) := by exact_mod_cast hkH
      linarith
    have := HC ν hνh m ρ hFh N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω hω ι k hk hkY
    refine le_of_eq_of_le ?_ this
    unfold MC.hsumP
    rw [hPS, claim_eq9_flat ct ms.s (fun x M u t t' =>
      ((MC.lawWP ct m ρ ms x M u t t' : ℝ) : ℂ) * DigitSums.ErdosTuran.e (k * θs (x : ℤ) M u t t'))]
    simp only [H4.pac_e_eq, hθs]
    rfl
  have hfej := claim_eq9_fejer PS wp (fun p => MC.lawWP_nonneg ct m ρ ms _ _ _ _ _) θp Hn
    (claim_eq9_Yq ct) hδ (C * X ^ (-θh)) (by positivity) hε
  -- total mass
  have hW : ∑ p ∈ PS, wp p ≤ 1 + Cm := by
    have e : ∑ p ∈ PS, wp p = MC.lawMassP ct m ρ ms := by
      rw [hPS, claim_eq9_flat ct ms.s (fun x M u t t' => MC.lawWP ct m ρ ms x M u t t')]; rfl
    rw [e]
    refine (MC.lawMassP_le ct m ρ ms hs).trans ?_
    have hm1 := (Hm ν hνm m ρ hFm).1
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct m ρ x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  have hHX : X ^ (0.001 * θY) ≤ (Hn : ℝ) + 1 := by
    calc X ^ (0.001 * θY) = (X ^ θY) ^ (0.001 : ℝ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ _ := hHlt.le
  have hW0 : 0 ≤ ∑ p ∈ PS, wp p := Finset.sum_nonneg fun p _ => MC.lawWP_nonneg ct m ρ ms _ _ _ _ _
  have hfirst : 4 * (∑ p ∈ PS, wp p) / ((Hn : ℝ) + 1) ≤ 4 * (1 + Cm) * X ^ (-(0.001 * θY)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    have hp : 0 < X ^ (0.001 * θY) := by positivity
    calc 4 * (∑ p ∈ PS, wp p) ≤ 4 * (1 + Cm) := by linarith
      _ = 4 * (1 + Cm) * ((X ^ (0.001 * θY))⁻¹ * X ^ (0.001 * θY)) := by
          rw [inv_mul_cancel₀ hp.ne']; ring
      _ ≤ 4 * (1 + Cm) * (X ^ (0.001 * θY))⁻¹ * ((Hn : ℝ) + 1) := by
          rw [← mul_assoc]; gcongr
  have hpow : ∀ e, min θh (0.001 * θY) ≤ e → X ^ (-e) ≤ X ^ (-min θh (0.001 * θY)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow _ (min_le_right _ _)) (by positivity : (0 : ℝ) ≤ 4 * (1 + Cm))
  have a2 := mul_le_mul_of_nonneg_left (hpow _ (min_le_left _ _)) (by positivity : (0 : ℝ) ≤ 4 * C)
  change MC.F4P ct m ρ ℓ N ms l n v ω ι ≤ (4 * (1 + Cm) + 4 * C) * X ^ (-min θh (0.001 * θY))
  refine le_trans h1 (le_trans h2 (le_trans hfej ?_))
  nlinarith



/-- `Eq5MC` over `RegimeUP`. OPEN. -/
def Eq5MCP (b d q : ℕ) : Prop :=
  RegimeUP d (fun pr => ∃ c1 : ℝ, 0 < c1 ∧ 10 * pr.η1 < c1 ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
      ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
            ((MC.jwP (cts ν) m ρ x M : ℝ) : ℂ) *
            H4.Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative (MC.labCtx (cts ν) m ρ (lab0 q)).P)).eval (x : ℤ) : ℤ) : ℝ)
                / (b : ℝ) ^ (cts ν).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

theorem eq5MCP_of (b d q : ℕ) (h : Eq5MC (fun _ => True) b d q) : Eq5MCP b d q :=
  regimeUP_mono (regimeUP_of_U h) (fun _ H => H trivial)

theorem eq5MCP_of_G (b d q : ℕ) (h : Eq5MC (SepPlusAt d) b d q) : Eq5MCP b d q :=
  regimeUP_of_guard h

/-- `Eq9BndMC` over `RegimeUP`. -/
def Eq9BndMCP (b d q : ℕ) (F : MC.FTy q) : Prop :=
  RegimeUP d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∃ ℓ1 : ℝ, 0 < ℓ1 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ1 →
    ∀ Nmax : ℕ, ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
      ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → 1 ≤ |n| →
        |n| ≤ ((cts ν).L ℓ : ℤ) ^ 100 → ∀ v ∈ (cts ν).endpts ℓ, ∀ ω : Fin N → Bool,
          ∀ ι : Fin q → Bool, F (cts ν) m ρ ℓ N ms l n v ω ι ≤ C * (cts ν).Xr ^ (-θ)))

theorem eq9BndMCP_of_guard (b d q : ℕ) (F : MC.FTy q) (h : Eq9BndMC (SepPlusAt d) b d q F) :
    Eq9BndMCP b d q F := regimeUP_of_guard h

/-- **PROVED**: the `F4P` bound over `RegimeUP` from `StabilityMCP`, `MassMCP` and `Eq5MCP`. -/
theorem eq9F4MCP_of (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCP b d q) (hM : MassMCP b d q) (h5 : Eq5MCP b d q) :
    Eq9BndMCP b d q MC.F4P :=
  regimeUP_mono (eq9F4MR_of (fun _ => True) b hb d hd q (RegimeUP d)
    (fun h H => regimeUP_mono h H) (fun h1 h2 => regimeUP_and h1 h2)
    (fun h => regimeUP_of_U h) (regimeUP_mono hS (fun _ H _ => H))
    (regimeUP_mono hM (fun _ H _ => H)) (regimeUP_mono h5 (fun _ H _ => H))) (fun _ H => H trivial)

/-- the `RegimeU` instance gives back `eq9F4MC_of` (consistency check of the generalization). -/
theorem eq9F4MC_of' (G : Prm → Prop) (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMC b d q) (hM : MassMC b d q) (h5 : Eq5MC G b d q) :
    Eq9BndMC G b d q MC.F4P :=
  eq9F4MR_of G b hb d hd q (RegimeU d) (fun h H => regimeU_mono h H)
    (fun h1 h2 => regimeU_and h1 h2) (fun h => h) (regimeU_mono hS (fun _ H _ => H))
    (regimeU_mono hM (fun _ H _ => H)) h5

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9_excmassMR
#print axioms H4P.HL.UR.DC.IntMC.eq9_mixedHarmMR
#print axioms H4P.HL.UR.DC.IntMC.eq9F4MR_of
#print axioms H4P.HL.UR.DC.IntMC.eq5MCP_of
#print axioms H4P.HL.UR.DC.IntMC.eq5MCP_of_G
#print axioms H4P.HL.UR.DC.IntMC.eq9BndMCP_of_guard
#print axioms H4P.HL.UR.DC.IntMC.eq9F4MCP_of
#print axioms H4P.HL.UR.DC.IntMC.eq9F4MC_of'
