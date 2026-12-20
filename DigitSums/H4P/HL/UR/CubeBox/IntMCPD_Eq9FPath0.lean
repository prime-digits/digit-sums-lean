import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9FEasy

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — the path-`0` tests F2, F3, F5, F6 PROVED

* `PMC9.easy_ct` (port of `claimP_eq9_easy_ct`): at one scale, the failing masses of F2, F3, F5,
  F6 are each `≤ E` once every admissible base mass (`eq9_baseMCPP`) is `≤ E`. Common
  denominator `w = max(B, v)`, numerators `k_l = l b^{w−B}`, `k_n = n b^{w−v}`; F2 uses
  `(l, 0, B − v₀)`; F3 / F6 (dilate `k₁` twice) need `k_l + k_n ≠ 0`, i.e. OFF the line
  `l/U + n/V = 0` (on the line F3 holds by the exclusion of `T3`, F6 by its definition); F5 (dilates
  `k₁, k₂`) needs only `k_l ≠ 0`.
* **`eq9Path0MCPP_of_eq4`**, and **`eq9F2MCPP_of_eq4`**, **`eq9F3MCPP_of_eq4`**,
  **`eq9F5MCPP_of_eq4`**, **`eq9F6MCPP_of_eq4`** (`Eq4MCPP → Eq9BndMCPP … PMC9.Fj`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PMC9

set_option maxHeartbeats 4000000 in
/-- at one scale: the four path-`0` tests F2, F3, F5, F6 from the base estimate. -/
theorem easy_ct (pc : PCtx) (hb : 2 ≤ pc.b) (hη' : pc.pr.η1 ≤ 1 / 1000)
    (hη : 0 < pc.pr.η1) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ pc.lexp ℓ) (hν : 100 ≤ pc.ν) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q) (hs : PMC.SchedOKPP pc s)
    (l n : ℤ) (hl1 : 1 ≤ |l|) (hl2 : |l| ≤ (pc.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|)
    (hn2 : |n| ≤ (pc.L ℓ : ℤ) ^ 100) (v : ℕ) (hv : v ∈ pc.base.endpts ℓ)
    (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (k k' : ℤ) (w : ℕ) (i2 : Bool) (ι1 ι2 : Fin q → Bool),
      (i2 = true → (k ≠ 0 ∨ k' ≠ 0)) → (i2 = false → k + k' ≠ 0) → w ≤ pc.base.A →
      (|(k : ℝ)| + |(k' : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w →
      tmass pc ρ (BEv pc ρ k k' w i2 ι1 ι2) ≤ E) :
    F2 pc ρ ℓ N s l n v ω i ι ≤ E ∧ F3 pc ρ ℓ N s l n v ω i ι ≤ E ∧
      F5 pc ρ ℓ N s l n v ω i ι ≤ E ∧ F6 pc ρ ℓ N s l n v ω i ι ≤ E := by
  obtain ⟨hv0B, hBA, h3, h4⟩ := claim_eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  obtain ⟨hv0v, hvA⟩ := claim_eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
  have hβ : (pc.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsingle : ∀ m : ℤ, |m| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ w, pc.base.v0 ℓ ≤ w →
      2 * ((|m| : ℝ) * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (pc.b : ℝ) ^ w := fun m hm w hw =>
    (h4 m hm).trans (pow_le_pow_right₀ hb1 hw)
  -- the combined multiplier for the mixed tests
  set w := max pc.base.B v with hw
  have e1 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ pc.base.B * (pc.b : ℝ) ^ (w - pc.base.B) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
  have e2 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ v * (pc.b : ℝ) ^ (w - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
  have hp1 : (0 : ℝ) < (pc.b : ℝ) ^ (w - pc.base.B) := by positivity
  have hp2 : (0 : ℝ) < (pc.b : ℝ) ^ (w - v) := by positivity
  set kl : ℤ := l * (pc.b : ℤ) ^ (w - pc.base.B) with hkl
  set kn : ℤ := n * (pc.b : ℤ) ^ (w - v) with hkn
  have hkl0 : kl ≠ 0 := mul_ne_zero hl0 (pow_ne_zero _ (by exact_mod_cast hβ))
  have hid : ∀ a a' : ℝ, ((kl : ℝ) * a + (kn : ℝ) * a') / (pc.b : ℝ) ^ w =
      l * a / (pc.b : ℝ) ^ pc.base.B + n * a' / (pc.b : ℝ) ^ v := by
    intro a a'
    have t1 : (l : ℝ) * (pc.b : ℝ) ^ (w - pc.base.B) * a / (pc.b : ℝ) ^ w
        = l * a / (pc.b : ℝ) ^ pc.base.B := by rw [e1]; field_simp
    have t2 : (n : ℝ) * (pc.b : ℝ) ^ (w - v) * a' / (pc.b : ℝ) ^ w
        = n * a' / (pc.b : ℝ) ^ v := by rw [e2]; field_simp
    rw [hkl, hkn]; push_cast
    rw [← t1, ← t2]; ring
  have habs : (|(kl : ℝ)| + |(kn : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w := by
    have hlB := hsingle l hl2 pc.base.B hv0B
    have hnv := hsingle n hn2 v hv0v
    have ekl : |(kl : ℝ)| = |(l : ℝ)| * (pc.b : ℝ) ^ (w - pc.base.B) := by
      rw [hkl]; push_cast; rw [abs_mul, abs_of_pos hp1]
    have ekn : |(kn : ℝ)| = |(n : ℝ)| * (pc.b : ℝ) ^ (w - v) := by
      rw [hkn]; push_cast; rw [abs_mul, abs_of_pos hp2]
    have hlx : (0 : ℝ) ≤ |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have hnx : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have a1 : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ (w - pc.base.B)
        ≤ (pc.b : ℝ) ^ w / 2 := by
      rw [e1]; nlinarith
    have a2 : |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ (w - v)
        ≤ (pc.b : ℝ) ^ w / 2 := by
      rw [e2]; nlinarith
    rw [ekl, ekn]
    nlinarith
  have hwA : w ≤ pc.base.A := max_le hBA hvA
  -- off the line, the combined numerator is nonzero
  have hoff : ¬ OnLine pc l n v → kl + kn ≠ 0 := by
    intro hz h0
    apply hz
    unfold OnLine
    have := hid 1 1
    have h0' : (kl : ℝ) + kn = 0 := by exact_mod_cast h0
    rw [show (kl : ℝ) * 1 + (kn : ℝ) * 1 = (kl : ℝ) + kn by ring, h0'] at this
    simp only [zero_div, mul_one] at this
    linarith
  -- the mixed test from the base event at `(kl, kn, w)`
  have hmix : ∀ (i2 : Bool) (ι2 : Fin q → Bool) x M k1 k2 (uu : Fin pc.H → ℕ) (t t' : Fin N → ℕ),
      BEv pc ρ kl kn w i2 (lab0 q) ι2 k1 k2 (x + ∑ h : Fin pc.H, pc.base.q h M * (uu h : ℤ)) →
      (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1
        (l * aPP pc ρ s x M k1 k2 uu t t' (fun _ => false) false (lab0 q) / (pc.b : ℝ) ^ pc.base.B
          + n * aPP pc ρ s x M k1 k2 uu t t' (fun _ => false) i2 ι2 / (pc.b : ℝ) ^ v) := by
    intro i2 ι2 x M k1 k2 uu t t' h
    rw [bev_iff pc ρ s x M k1 k2 uu t t', hid] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- F2: the second test
    have hsplit : (pc.b : ℝ) ^ pc.base.B =
        (pc.b : ℝ) ^ pc.base.v0 ℓ * (pc.b : ℝ) ^ (pc.base.B - pc.base.v0 ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    refine (smass_le_tmass pc ρ s hs _ _ fun x M k1 k2 uu t t' h => ?_).trans
      (hbase l 0 (pc.base.B - pc.base.v0 ℓ) false (lab0 q) (lab0 q) (fun h => by simp at h)
        (fun _ => by simpa using hl0) (le_trans (Nat.sub_le _ _) hBA) ?_)
    · rw [bev_iff pc ρ s x M k1 k2 uu t t'] at h
      unfold T2
      simp only [Int.cast_zero, zero_mul, add_zero] at h
      convert h using 2
      rw [hsplit]; field_simp
    · have h : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ pc.base.v0 ℓ
          ≤ (pc.b : ℝ) ^ pc.base.B := h3 l hl2
      rw [hsplit] at h
      have hp : (0 : ℝ) < (pc.b : ℝ) ^ pc.base.v0 ℓ := by positivity
      simp only [Int.cast_zero, abs_zero, add_zero]
      nlinarith
  · -- F3: the mixed test at the distinguished corner
    by_cases hc : (ω = fun _ => false) ∧ i = false ∧ ι = lab0 q
    · obtain ⟨hω, hi, hι⟩ := hc
      subst hω hi hι
      by_cases hon : OnLine pc l n v
      · exact (smass_true pc ρ s _ fun _ _ _ _ _ _ _ =>
          Or.inr (Or.inl ⟨⟨rfl, rfl, rfl⟩, hon⟩)).le.trans hE0
      · refine (smass_le_tmass pc ρ s hs _ _ fun x M k1 k2 uu t t' h =>
          Or.inr (Or.inr (hmix false (lab0 q) x M k1 k2 uu t t' h))).trans
          (hbase kl kn w false (lab0 q) (lab0 q) (fun h => by simp at h) (fun _ => hoff hon)
            hwA habs)
    · exact (smass_true pc ρ s _ fun _ _ _ _ _ _ _ => Or.inl hc).le.trans hE0
  · -- F5: path `0`, dilate `2`
    by_cases hc : (ω = fun _ => false) ∧ i = true
    · obtain ⟨hω, hi⟩ := hc
      subst hω hi
      exact (smass_le_tmass pc ρ s hs _ _ fun x M k1 k2 uu t t' h =>
          Or.inr (Or.inr (Or.inr (hmix true ι x M k1 k2 uu t t' h)))).trans
        (hbase kl kn w true (lab0 q) ι (fun _ => Or.inl hkl0) (fun h => by simp at h) hwA habs)
    · refine (smass_true pc ρ s _ fun _ _ _ _ _ _ _ => ?_).le.trans hE0
      by_cases hω : ω = fun _ => false
      · exact Or.inr (Or.inl (by simpa using fun h => hc ⟨hω, h⟩))
      · exact Or.inl hω
  · -- F6: T3c off the line
    by_cases hc : (ω = fun _ => false) ∧ i = false ∧ ι ≠ lab0 q ∧ ¬ OnLine pc l n v
    · obtain ⟨hω, hi, hι, hon⟩ := hc
      subst hω hi
      exact (smass_le_tmass pc ρ s hs _ _ fun x M k1 k2 uu t t' h =>
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (hmix false ι x M k1 k2 uu t t' h)))))).trans
        (hbase kl kn w false (lab0 q) ι (fun h => by simp at h) (fun _ => hoff hon) hwA habs)
    · refine (smass_true pc ρ s _ fun _ _ _ _ _ _ _ => ?_).le.trans hE0
      by_cases hω : ω = fun _ => false
      · by_cases hi : i = false
        · by_cases hι : ι = lab0 q
          · exact Or.inr (Or.inr (Or.inl hι))
          · by_cases hon : OnLine pc l n v
            · exact Or.inr (Or.inr (Or.inr (Or.inl hon)))
            · exact absurd ⟨hω, hi, hι, hon⟩ hc
        · exact Or.inr (Or.inl (by simpa using hi))
      · exact Or.inl hω

end PMC9

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the four path-`0` tests F2, F3, F5, F6 at once, from `Eq4MCPP` (`θ` of the base
estimate, `ℓ₁ = 10⁻⁵` before `P`, offset exponent `η` of the base estimate). -/
theorem eq9Path0MCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) :
    Eq9BndMCPP b d u q (fun pc ρ ℓ N s l n v ω i ι =>
      max (max (max (PMC9.F2 pc ρ ℓ N s l n v ω i ι) (PMC9.F3 pc ρ ℓ N s l n v ω i ι))
        (PMC9.F5 pc ρ ℓ N s l n v ω i ι)) (PMC9.F6 pc ρ ℓ N s l n v ω i ι)) := by
  refine pregimeUP_mono (pregimeUP_and (eq9_basic3MCPP d hd)
    (pregimeUP_and (eq9_baseMCPP b hb d hd q u hu h4)
      (pregimeUP_of_U (lGrowthPU_holds b hb d hd u hu)))) ?_
  rintro pp ⟨⟨hη, -, hη', hχ, hχ1⟩, ⟨θ, hθ, η, hη0, hbase⟩, hLg⟩
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL'⟩ := hLg ℓ hℓ
  refine ⟨η, hη0, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, max (max νb νL) 100,
    fun ν hν K hK ρ hρ N hN s hs l n hl1 hl2 hn1 hn2 v hv ω i ι => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlexp : 1 ≤ pc.lexp ℓ := by
    by_contra h0
    have h0' : pc.lexp ℓ = 0 := by omega
    have hL := HL ν hνL K hK
    have hL1 : (pc.L ℓ : ℝ) = 1 := by
      show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have hX : (1 : ℝ) < (b : ℝ) ^ ν := one_lt_pow₀ hb1 (by omega)
    have := Real.one_lt_rpow hX hθ'
    have hL' : ((b : ℝ) ^ ν) ^ θ' ≤ (pc.L ℓ : ℝ) := hL
    rw [hL1] at hL'
    linarith
  have hE0 : 0 ≤ C * pc.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ pc.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3, e4⟩ := PMC9.easy_ct pc hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 ρ s hs
    l n hl1 hl2 hn1 hn2 v hv ω i ι _ hE0
    (fun k k' w i2 ι1 ι2 h1 h2 hw hkw => HB ν hνb K hK ρ hρ k k' w i2 ι1 ι2 h1 h2 hw hkw)
  exact max_le (max_le (max_le e1 e2) e3) e4

/-- **PROVED**: F2 (T2) from `Eq4MCPP`. -/
theorem eq9F2MCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) : Eq9BndMCPP b d u q PMC9.F2 :=
  eq9_bnd_monoMCPP b d u q PMC9.F2 _ (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))) (eq9Path0MCPP_of_eq4 b hb d hd q u hu h4)

/-- **PROVED**: F3 (mixed test at the distinguished corner) from `Eq4MCPP`. -/
theorem eq9F3MCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) : Eq9BndMCPP b d u q PMC9.F3 :=
  eq9_bnd_monoMCPP b d u q PMC9.F3 _ (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))) (eq9Path0MCPP_of_eq4 b hb d hd q u hu h4)

/-- **PROVED**: F5 (path `0`, dilate `2`) from `Eq4MCPP`. -/
theorem eq9F5MCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) : Eq9BndMCPP b d u q PMC9.F5 :=
  eq9_bnd_monoMCPP b d u q PMC9.F5 _ (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans
    (le_max_left _ _)) (eq9Path0MCPP_of_eq4 b hb d hd q u hu h4)

/-- **PROVED**: F6 (T3c off the exceptional line) from `Eq4MCPP`. -/
theorem eq9F6MCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) : Eq9BndMCPP b d u q PMC9.F6 :=
  eq9_bnd_monoMCPP b d u q PMC9.F6 _ (fun _ _ _ _ _ _ _ _ _ _ _ => le_max_right _ _)
    (eq9Path0MCPP_of_eq4 b hb d hd q u hu h4)

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.PMC9.easy_ct
#print axioms H4P.HL.UR.DC.IntMCP.eq9Path0MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F2MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F3MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F5MCPP_of_eq4
#print axioms H4P.HL.UR.DC.IntMCP.eq9F6MCPP_of_eq4
