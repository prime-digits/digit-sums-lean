import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ6_Base

/-!
# App. G, `d = 2` pairs (IntMCPQ6): the path-`0` tests F2, F3, F5, F6

Port of `IntMCPD_Eq9FPath0` (`d ≥ 3`) to the `d = 2` pair family: at one scale (`PMCQ9.easy_ctQ`),
common denominator `w = max(B, v)` (`B = Q2.B`), numerators `k_l = l b^{w−B}`, `k_n = n b^{w−v}`;
F2 uses `(l, 0, B − v₀)`; F3 / F6 (dilate `k₁` twice) need `k_l + k_n ≠ 0`, i.e. OFF the line
`l/U + n/V = 0` (on it F3 holds by the exclusion in `T3`, F6 by its definition); F5 (dilates
`k₁, k₂`) needs only `k_l ≠ 0`. Numerics: `H4.IntQ.eq9_num`, `H4.IntQ.eq9_mem_endpts`. The base
masses come from `eq9_baseMCPQ` (any offsets), so the offset exponent `η` is free (`η = 1`).

PROVED: **`eq9Path0MCPQ`**, **`eq9F2MCPQ`**, **`eq9F3MCPQ`**, **`eq9F5MCPQ`**, **`eq9F6MCPQ`**
(`Eq9BndMCPQ b u q PMCQ9.Fj`, `j = 2, 3, 5, 6`, for `2 ≤ b`, `0 < u`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

namespace PMCQ9

theorem smassQ_true (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (Q : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M k1 k2 u t t', Q x M k1 k2 u t t') : smass pc ρ s Q = 0 := by
  unfold smass
  refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero
    fun x _ => Finset.sum_eq_zero fun M _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero
    fun t _ => Finset.sum_eq_zero fun t' _ => if_pos (h _ _ _ _ _ _ _)

theorem bevQ_iff (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (k k' : ℤ) (w : ℕ) (i2 : Bool)
    (ι1 ι2 : Fin q → Bool) :
    PMC9.BEv pc ρ k k' w i2 ι1 ι2 k1 k2 (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) ↔
      (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 (((k : ℝ) *
        aPP pc ρ s x M k1 k2 u t t' (fun _ => false) false ι1 + (k' : ℝ) *
        aPP pc ρ s x M k1 k2 u t t' (fun _ => false) i2 ι2) / (pc.b : ℝ) ^ w) := by
  rw [aPPQ_zero, aPPQ_zero]
  unfold PMC9.BEv PMC9.fPair
  have e : kOf k1 k2 false = k1 := rfl
  rw [e]
  simp only [eval_add, eval_mul, eval_C]
  push_cast
  exact Iff.rfl

set_option maxHeartbeats 4000000 in
/-- at one scale: the four path-`0` tests F2, F3, F5, F6 from the base masses (`d = 2`). -/
theorem easy_ctQ (pc : PCtx) (hb : 2 ≤ pc.b) (hη' : pc.pr.η1 ≤ 1 / 1000)
    (hη : 0 < pc.pr.η1) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ pc.lexp ℓ) (hν : 100 ≤ pc.ν) {q : ℕ}
    (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (l n : ℤ) (hl1 : 1 ≤ |l|) (hl2 : |l| ≤ (pc.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|)
    (hn2 : |n| ≤ (pc.L ℓ : ℤ) ^ 100) (v : ℕ) (hv : v ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (ω : Fin N → Bool) (i : Bool) (ι : Fin q → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (Q : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
      (k k' : ℤ) (w : ℕ) (i2 : Bool) (ι1 ι2 : Fin q → Bool),
      (i2 = true → (k ≠ 0 ∨ k' ≠ 0)) → (i2 = false → k + k' ≠ 0) → w ≤ pc.base.A →
      (|(k : ℝ)| + |(k' : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w →
      (∀ x M k1 k2 uu t t', PMC9.BEv pc ρ k k' w i2 ι1 ι2 k1 k2
          ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (uu h : ℤ)) → Q x M k1 k2 uu t t') →
      smass pc ρ s Q ≤ E) :
    F2 pc ρ ℓ N s l n v ω i ι ≤ E ∧ F3 pc ρ ℓ N s l n v ω i ι ≤ E ∧
      F5 pc ρ ℓ N s l n v ω i ι ≤ E ∧ F6 pc ρ ℓ N s l n v ω i ι ≤ E := by
  obtain ⟨hv0B', hBA', h3', h4⟩ := H4.IntQ.eq9_num pc.base hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  have hv0B : H4.IntQ.C2.v0 pc.base ℓ ≤ Q2.B pc := hv0B'
  have hBA : Q2.B pc ≤ pc.base.A := hBA'
  have h3 : ∀ m : ℤ, |m| ≤ (pc.L ℓ : ℤ) ^ 100 →
      (|m| : ℝ) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ
        ≤ (pc.b : ℝ) ^ (Q2.B pc) := h3'
  obtain ⟨hv0v, hvA⟩ := H4.IntQ.eq9_mem_endpts pc.base ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
  have hβ : (pc.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ pc.b := by exact_mod_cast (by omega : 1 ≤ pc.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (pc.base.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsingle : ∀ m : ℤ, |m| ≤ (pc.L ℓ : ℤ) ^ 100 → ∀ w, H4.IntQ.C2.v0 pc.base ℓ ≤ w →
      2 * ((|m| : ℝ) * (pc.base.Y : ℝ) ^ (0.008 : ℝ)) ≤ (pc.b : ℝ) ^ w := fun m hm w hw =>
    (h4 m hm).trans (pow_le_pow_right₀ hb1 hw)
  set w := max (Q2.B pc) v with hw
  have e1 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ (Q2.B pc) * (pc.b : ℝ) ^ (w - Q2.B pc) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
  have e2 : (pc.b : ℝ) ^ w = (pc.b : ℝ) ^ v * (pc.b : ℝ) ^ (w - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
  have hp1 : (0 : ℝ) < (pc.b : ℝ) ^ (w - Q2.B pc) := by positivity
  have hp2 : (0 : ℝ) < (pc.b : ℝ) ^ (w - v) := by positivity
  set kl : ℤ := l * (pc.b : ℤ) ^ (w - Q2.B pc) with hkl
  set kn : ℤ := n * (pc.b : ℤ) ^ (w - v) with hkn
  have hkl0 : kl ≠ 0 := mul_ne_zero hl0 (pow_ne_zero _ (by exact_mod_cast hβ))
  have hid : ∀ a a' : ℝ, ((kl : ℝ) * a + (kn : ℝ) * a') / (pc.b : ℝ) ^ w =
      l * a / (pc.b : ℝ) ^ (Q2.B pc) + n * a' / (pc.b : ℝ) ^ v := by
    intro a a'
    have t1 : (l : ℝ) * (pc.b : ℝ) ^ (w - Q2.B pc) * a / (pc.b : ℝ) ^ w
        = l * a / (pc.b : ℝ) ^ (Q2.B pc) := by rw [e1]; field_simp
    have t2 : (n : ℝ) * (pc.b : ℝ) ^ (w - v) * a' / (pc.b : ℝ) ^ w
        = n * a' / (pc.b : ℝ) ^ v := by rw [e2]; field_simp
    rw [hkl, hkn]; push_cast
    rw [← t1, ← t2]; ring
  have habs : (|(kl : ℝ)| + |(kn : ℝ)|) * (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ (pc.b : ℝ) ^ w := by
    have hlB := hsingle l hl2 (Q2.B pc) hv0B
    have hnv := hsingle n hn2 v hv0v
    have ekl : |(kl : ℝ)| = |(l : ℝ)| * (pc.b : ℝ) ^ (w - Q2.B pc) := by
      rw [hkl]; push_cast; rw [abs_mul, abs_of_pos hp1]
    have ekn : |(kn : ℝ)| = |(n : ℝ)| * (pc.b : ℝ) ^ (w - v) := by
      rw [hkn]; push_cast; rw [abs_mul, abs_of_pos hp2]
    have hlx : (0 : ℝ) ≤ |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have hnx : (0 : ℝ) ≤ |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) := by positivity
    have a1 : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ (w - Q2.B pc)
        ≤ (pc.b : ℝ) ^ w / 2 := by
      rw [e1]; nlinarith
    have a2 : |(n : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ (w - v)
        ≤ (pc.b : ℝ) ^ w / 2 := by
      rw [e2]; nlinarith
    rw [ekl, ekn]
    nlinarith
  have hwA : w ≤ pc.base.A := max_le hBA hvA
  have hoff : ¬ OnLine pc l n v → kl + kn ≠ 0 := by
    intro hz h0
    apply hz
    unfold OnLine
    have := hid 1 1
    have h0' : (kl : ℝ) + kn = 0 := by exact_mod_cast h0
    rw [show (kl : ℝ) * 1 + (kn : ℝ) * 1 = (kl : ℝ) + kn by ring, h0'] at this
    simp only [zero_div, mul_one] at this
    linarith
  have hmix : ∀ (i2 : Bool) (ι2 : Fin q → Bool) x M k1 k2 (uu : Fin pc.H → ℕ) (t t' : Fin N → ℕ),
      PMC9.BEv pc ρ kl kn w i2 (lab0 q) ι2 k1 k2 (x + ∑ h : Fin pc.H, pc.base.q h M * (uu h : ℤ)) →
      (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1
        (l * aPP pc ρ s x M k1 k2 uu t t' (fun _ => false) false (lab0 q) / (pc.b : ℝ) ^ (Q2.B pc)
          + n * aPP pc ρ s x M k1 k2 uu t t' (fun _ => false) i2 ι2 / (pc.b : ℝ) ^ v) := by
    intro i2 ι2 x M k1 k2 uu t t' h
    rw [bevQ_iff pc ρ s x M k1 k2 uu t t', hid] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- F2
    have hsplit : (pc.b : ℝ) ^ (Q2.B pc) =
        (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ *
          (pc.b : ℝ) ^ (Q2.B pc - H4.IntQ.C2.v0 pc.base ℓ) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    refine hbase _ l 0 (Q2.B pc - H4.IntQ.C2.v0 pc.base ℓ) false (lab0 q) (lab0 q)
      (fun h => by simp at h) (fun _ => by simpa using hl0) (le_trans (Nat.sub_le _ _) hBA) ?_
      (fun x M k1 k2 uu t t' h => ?_)
    · have h : |(l : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ) * (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ
          ≤ (pc.b : ℝ) ^ (Q2.B pc) := h3 l hl2
      rw [hsplit] at h
      have hp : (0 : ℝ) < (pc.b : ℝ) ^ H4.IntQ.C2.v0 pc.base ℓ := by positivity
      simp only [Int.cast_zero, abs_zero, add_zero]
      nlinarith
    · rw [bevQ_iff pc ρ s x M k1 k2 uu t t'] at h
      unfold T2
      simp only [Int.cast_zero, zero_mul, add_zero] at h
      convert h using 2
      rw [hsplit]; field_simp
  · -- F3
    by_cases hc : (ω = fun _ => false) ∧ i = false ∧ ι = lab0 q
    · obtain ⟨hω, hi, hι⟩ := hc
      subst hω hi hι
      by_cases hon : OnLine pc l n v
      · exact (smassQ_true pc ρ s _ fun _ _ _ _ _ _ _ =>
          Or.inr (Or.inl ⟨⟨rfl, rfl⟩, hon⟩)).le.trans hE0
      · exact hbase _ kl kn w false (lab0 q) (lab0 q) (fun h => by simp at h) (fun _ => hoff hon)
          hwA habs (fun x M k1 k2 uu t t' h =>
            Or.inr (Or.inr (hmix false (lab0 q) x M k1 k2 uu t t' h)))
    · exact (smassQ_true pc ρ s _ fun _ _ _ _ _ _ _ => Or.inl hc).le.trans hE0
  · -- F5
    by_cases hc : (ω = fun _ => false) ∧ i = true
    · obtain ⟨hω, hi⟩ := hc
      subst hω hi
      exact hbase _ kl kn w true (lab0 q) ι (fun _ => Or.inl hkl0) (fun h => by simp at h) hwA
        habs (fun x M k1 k2 uu t t' h =>
          Or.inr (Or.inr (Or.inr (hmix true ι x M k1 k2 uu t t' h))))
    · refine (smassQ_true pc ρ s _ fun _ _ _ _ _ _ _ => ?_).le.trans hE0
      by_cases hω : ω = fun _ => false
      · exact Or.inr (Or.inl (by simpa using fun h => hc ⟨hω, h⟩))
      · exact Or.inl hω
  · -- F6
    by_cases hc : (ω = fun _ => false) ∧ i = false ∧ ι ≠ lab0 q ∧ ¬ OnLine pc l n v
    · obtain ⟨hω, hi, hι, hon⟩ := hc
      subst hω hi
      exact hbase _ kl kn w false (lab0 q) ι (fun h => by simp at h) (fun _ => hoff hon) hwA habs
        (fun x M k1 k2 uu t t' h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (hmix false ι x M k1 k2 uu t t' h))))))
    · refine (smassQ_true pc ρ s _ fun _ _ _ _ _ _ _ => ?_).le.trans hE0
      by_cases hω : ω = fun _ => false
      · by_cases hi : i = false
        · by_cases hι : ι = lab0 q
          · exact Or.inr (Or.inr (Or.inl hι))
          · by_cases hon : OnLine pc l n v
            · exact Or.inr (Or.inr (Or.inr (Or.inl hon)))
            · exact absurd ⟨hω, hi, hι, hon⟩ hc
        · exact Or.inr (Or.inl (by simpa using hi))
      · exact Or.inl hω

end PMCQ9

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the four path-`0` tests F2, F3, F5, F6 of the `d = 2` pair family at once (`θ` of
the base estimate, `ℓ₁ = 10⁻⁵` before `P`, offset exponent `η = 1`: no condition on `ρ` is used). -/
theorem eq9Path0MCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq9BndMCPQ b u q (fun pc ρ ℓ N s l n v ω i ι =>
      max (max (max (PMCQ9.F2 pc ρ ℓ N s l n v ω i ι) (PMCQ9.F3 pc ρ ℓ N s l n v ω i ι))
        (PMCQ9.F5 pc ρ ℓ N s l n v ω i ι)) (PMCQ9.F6 pc ρ ℓ N s l n v ω i ι)) := by
  refine pregimeQU_mono (pregimeQU_and (eq9_basic3QU 2 rfl)
    (pregimeQU_and (eq9_baseMCPQ b hb q u hu) (lGrowthPQU_holds b hb 2 rfl u hu))) ?_
  rintro pp ⟨⟨hη, -, hη', hχ, hχ1⟩, ⟨θ, hθ, hbase⟩, hLg⟩
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL'⟩ := hLg ℓ hℓ
  refine ⟨1, one_pos, ?_⟩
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
  obtain ⟨e1, e2, e3, e4⟩ := PMCQ9.easy_ctQ pc hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100 ρ s
    l n hl1 hl2 hn1 hn2 v hv ω i ι _ hE0
    (fun Q k k' w i2 ι1 ι2 h1 h2 hw hkw hQ =>
      HB ν hνb K hK ρ N s hs Q k k' w i2 ι1 ι2 h1 h2 hw hkw hQ)
  exact max_le (max_le (max_le e1 e2) e3) e4

/-- **PROVED**: F2 (T2), `d = 2` pair family. -/
theorem eq9F2MCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq9BndMCPQ b u q PMCQ9.F2 :=
  eq9_bnd_monoMCPQ b u q PMCQ9.F2 _ (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))) (eq9Path0MCPQ b hb q u hu)

/-- **PROVED**: F3 (mixed test at the distinguished corner), `d = 2` pair family. -/
theorem eq9F3MCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq9BndMCPQ b u q PMCQ9.F3 :=
  eq9_bnd_monoMCPQ b u q PMCQ9.F3 _ (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_left _ _))) (eq9Path0MCPQ b hb q u hu)

/-- **PROVED**: F5 (path `0`, dilate `2`, any offset), `d = 2` pair family. -/
theorem eq9F5MCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq9BndMCPQ b u q PMCQ9.F5 :=
  eq9_bnd_monoMCPQ b u q PMCQ9.F5 _ (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans
    (le_max_left _ _)) (eq9Path0MCPQ b hb q u hu)

/-- **PROVED**: F6 (T3c off the exceptional line), `d = 2` pair family. -/
theorem eq9F6MCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    Eq9BndMCPQ b u q PMCQ9.F6 :=
  eq9_bnd_monoMCPQ b u q PMCQ9.F6 _ (fun _ _ _ _ _ _ _ _ _ _ _ => le_max_right _ _)
    (eq9Path0MCPQ b hb q u hu)

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ9.easy_ctQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9Path0MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F2MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F3MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F5MCPQ
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9F6MCPQ
