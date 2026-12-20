import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ8_Main
import Mathlib.Combinatorics.Colex

/-!
# App. G, `d = 2` pairs (IntMCPQA): what `σ` is in the window node, and why the §8 size
# argument does not empty it

`BlockDelMCPQwin` (IntMCPQ7_Win) is open on the window `¬ IdGapNZ (pcs ν K) ρ ℓ k₁`.  In
`IdGapNZ` the gap is `g = 2 a₂ k₁² σ_ι` with `σ_ι = ρ ι − ρ lab0`, where `ρ` is the corner-family
offset of `PMC.labC` (label `P(k (x + ρ ι))`).  In the chain `MCPair → … → BlockDelMCPQ`
(`mcPairQ_of_two`), `ρ = cornerOff s` for the Fejér offset vector `s` of `MultiCorner.MCPair`
(every `NonDeg s` with `|s_j| ≤ X^η`, `η` the min of the node `η`s).  So `σ` is a fixed
Fejér corner offset: it does not depend on the sample `(x, M, u, t, t')`, it is chosen before `M`,
and it carries no factor `b^{a_h} M`.  The paper's `σ_i = Σ_h q_h Δ_{i,h}` (App. G §8) is the
path displacement `z_ω − z_0`; in Lean those corners are `ω ≠ 0`, already tested in `pass9PPQ`.

Here (no `sorry`):

* **`PMCQ.not_IdGapNZ_of_dvd`**: if `b^B ∣ 2 a₂ k₁² σ_ι` for one `ι ≠ lab0`, then `k₁` is in the
  window.  So a LARGE gap does not empty the window: `IdGapNZ` is a distance-to-`ℤ` test.
* **`PMCQ.not_IdGapNZ_of_struct`**: the moderator's structured offset `σ = b^a M Δ` with
  `a ≤ B` and `b^{B−a} ∣ M` is in the window at EVERY `k₁` (nonzero, `|σ| ≥ b^a M`).
* **`PMCQ.struct_size`**: the size step of the §8 argument (`b^a M ∣ σ ≠ 0 ⇒ b^a M ≤ |σ|`); it
  only refutes the hypothesis of `PMCQ.kbox_window_of_small`, not the window.
* `ρbin q = cornerOff (j ↦ 2^j)` (the Fejér offset `s = (1, 2, …, 2^{q−1})`):
  **`nonDeg_bin`** (`NonDeg`), **`famOKP_bin`** (`FamOKP b ν η` for `ν ≥ ν₀`),
  **`ρbin_single0`** (`σ = 1` at `ι = e₀`), and **`kbox_window_bin`**: once
  `8|a₂|K² < Y^{-1/4} b^B`, every `k₁ ∈ [K, 2K)` is in the window for this admissible family.

Numerics: `d1220-scripts/mcpqa_struct_check.py`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

theorem dist1_intCast (z : ℤ) : H4.dist1 (z : ℝ) = 0 := by
  simp [H4.dist1, round_intCast]

namespace PMCQ

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- **PROVED**: an integral identity gap (`b^B ∣ 2 a₂ k₁² σ_ι`, `ι ≠ lab0`) puts `k₁` in the
window, whatever the size of `σ_ι`. -/
theorem not_IdGapNZ_of_dvd (hb : 1 ≤ pc.b) (hY : 1 ≤ pc.base.Y) (ℓ : ℝ) (k1 : ℕ)
    (ι : Fin q → Bool) (hι : ι ≠ lab0 q) (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (hdvd : (pc.b : ℤ) ^ Q2.B pc ∣ 2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q))) :
    ¬ IdGapNZ pc ρ ℓ k1 := by
  intro h
  have hL : (1 : ℤ) ≤ (pc.L ℓ : ℤ) ^ 100 := by
    have : 1 ≤ pc.L ℓ := by
      unfold PCtx.L Ctx.L; exact Nat.one_le_pow _ _ (show 0 < pc.base.b by exact hb)
    exact one_le_pow₀ (by exact_mod_cast this)
  have h1 := h 1 (-1) (by norm_num) (by simpa using hL) (by norm_num) (by simpa using hL)
    (Q2.B pc) hB ι hι (by push_cast; ring)
  obtain ⟨m, hm⟩ := hdvd
  have hb0 : (0 : ℝ) < pc.b := by exact_mod_cast (by omega : 0 < pc.b)
  have hU : (pc.b : ℝ) ^ Q2.B pc ≠ 0 := (pow_pos hb0 _).ne'
  have e : -(((1 : ℤ) : ℝ) * ((2 * pc.P.leadingCoeff * (k1 : ℤ) ^ 2 * (ρ ι - ρ (lab0 q)) : ℤ)
      : ℝ)) / (pc.b : ℝ) ^ Q2.B pc = ((-m : ℤ) : ℝ) := by
    rw [hm]; push_cast; field_simp
  rw [e, dist1_intCast] at h1
  have hYp : (0 : ℝ) < (pc.base.Y : ℝ) := by exact_mod_cast hY
  have : (0 : ℝ) < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hYp _
  linarith

/-- **PROVED**: the structured offset `σ_ι = b^a M Δ` (`a ≤ B`, `b^{B−a} ∣ M`) is in the window at
every `k₁`. -/
theorem not_IdGapNZ_of_struct (hb : 1 ≤ pc.b) (hY : 1 ≤ pc.base.Y) (ℓ : ℝ) (k1 : ℕ)
    (ι : Fin q → Bool) (hι : ι ≠ lab0 q) (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (a M : ℕ) (Δ : ℤ) (ha : a ≤ Q2.B pc) (hM : (pc.b : ℤ) ^ (Q2.B pc - a) ∣ (M : ℤ))
    (hσ : ρ ι - ρ (lab0 q) = (pc.b : ℤ) ^ a * M * Δ) :
    ¬ IdGapNZ pc ρ ℓ k1 := by
  refine not_IdGapNZ_of_dvd pc ρ hb hY ℓ k1 ι hι hB ?_
  rw [hσ]
  have h1 : (pc.b : ℤ) ^ Q2.B pc ∣ (pc.b : ℤ) ^ a * M := by
    have e : (pc.b : ℤ) ^ Q2.B pc = (pc.b : ℤ) ^ a * (pc.b : ℤ) ^ (Q2.B pc - a) := by
      rw [← pow_add]; congr 1; omega
    rw [e]; exact mul_dvd_mul_left _ hM
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right h1 Δ) _

/-- **PROVED**: the size step of the §8 argument: a nonzero multiple of `b^a M` has
`|σ| ≥ b^a M`. -/
theorem struct_size (b a M : ℕ) (σ : ℤ) (hσ : σ ≠ 0) (hd : (b : ℤ) ^ a * M ∣ σ) :
    (b : ℤ) ^ a * M ≤ |σ| := by
  have := Int.le_of_dvd (abs_pos.2 hσ) ((dvd_abs _ _).2 hd)
  exact this

end PMCQ

/-! ## An admissible Fejér offset with `σ = 1` -/

/-- the corner offsets of the Fejér offset vector `s = (1, 2, …, 2^{q−1})`. -/
def ρbin (q : ℕ) : (Fin q → Bool) → ℤ := cornerOff (fun j : Fin q => (2 : ℤ) ^ (j : ℕ))

/-- the bit set of a corner. -/
def bitsOf {q : ℕ} (ω : Fin q → Bool) : Finset ℕ :=
  (Finset.univ.filter (fun j : Fin q => ω j = true)).map Fin.valEmbedding

theorem ρbin_eq {q : ℕ} (ω : Fin q → Bool) :
    ρbin q ω = ((∑ i ∈ bitsOf ω, 2 ^ i : ℕ) : ℤ) := by
  unfold ρbin cornerOff bitsOf
  rw [Finset.sum_map]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem bitsOf_injective {q : ℕ} : Function.Injective (bitsOf (q := q)) := by
  intro ω ω' h
  funext j
  have key : ∀ ω : Fin q → Bool, ω j = true ↔ (j : ℕ) ∈ bitsOf ω := by
    intro ω
    unfold bitsOf
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · intro hj; exact ⟨j, hj, rfl⟩
    · rintro ⟨a, ha, hEq⟩
      have : a = j := Fin.ext hEq
      rw [← this]; exact ha
  have hiff : ω j = true ↔ ω' j = true := by rw [key ω, key ω', h]
  cases hω : ω j <;> cases hω' : ω' j <;> simp_all

/-- **PROVED**: `s = (1, 2, …, 2^{q−1})` is non-degenerate. -/
theorem nonDeg_bin (q : ℕ) : NonDeg (fun j : Fin q => (2 : ℤ) ^ (j : ℕ)) := by
  intro ω ω' h
  have h' : ρbin q ω = ρbin q ω' := h
  rw [ρbin_eq, ρbin_eq] at h'
  have h2 : (∑ i ∈ bitsOf ω, 2 ^ i : ℕ) = ∑ i ∈ bitsOf ω', 2 ^ i := by exact_mod_cast h'
  exact bitsOf_injective (Finset.geomSum_injective (n := 2) le_rfl h2)

theorem ρbin_abs_le {q : ℕ} (ω : Fin q → Bool) : |ρbin q ω| ≤ (4 : ℤ) ^ q := by
  have hnn : 0 ≤ ρbin q ω := by rw [ρbin_eq]; positivity
  rw [abs_of_nonneg hnn]
  unfold ρbin cornerOff
  calc ∑ j : Fin q, (if ω j then (2 : ℤ) ^ (j : ℕ) else 0)
      ≤ ∑ _j : Fin q, (2 : ℤ) ^ q := Finset.sum_le_sum fun j _ => by
        split_ifs
        · exact pow_le_pow_right₀ (by norm_num) j.isLt.le
        · positivity
    _ = (q : ℤ) * 2 ^ q := by simp
    _ ≤ (2 : ℤ) ^ q * 2 ^ q := by
        have : (q : ℤ) ≤ 2 ^ q := by exact_mod_cast (Nat.lt_two_pow_self).le
        exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = (4 : ℤ) ^ q := by rw [← mul_pow]; norm_num

/-- **PROVED**: the family `ρbin q` is admissible (`FamOKP b ν η`) at all large scales. -/
theorem famOKP_bin (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → FamOKP b ν η (ρbin q) := by
  refine ⟨⌈(2 * q : ℝ) / η⌉₊, fun ν hν => ⟨nonDeg_bin q, fun ω => ?_⟩⟩
  have h1 : ((|ρbin q ω| : ℤ) : ℝ) ≤ (2 : ℝ) ^ ((2 * q : ℕ) : ℝ) := by
    have := ρbin_abs_le ω
    have h4 : ((|ρbin q ω| : ℤ) : ℝ) ≤ ((4 : ℤ) ^ q : ℤ) := by exact_mod_cast this
    rw [Real.rpow_natCast]
    push_cast at h4 ⊢
    calc _ ≤ (4 : ℝ) ^ q := h4
      _ = (2 : ℝ) ^ (2 * q) := by rw [pow_mul]; norm_num
  have hνr : (2 * q : ℝ) / η ≤ ν := (Nat.le_ceil _).trans (by exact_mod_cast hν)
  have hexp : ((2 * q : ℕ) : ℝ) ≤ (ν : ℝ) * η := by
    push_cast
    have := (div_le_iff₀ hη).1 hνr
    linarith
  have h2 : (2 : ℝ) ^ ((2 * q : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((ν : ℝ) * η) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have h3 : (2 : ℝ) ^ ((ν : ℝ) * η) ≤ ((b : ℝ) ^ ν) ^ η := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) ν
  exact h1.trans (h2.trans h3)

/-- the corner `e₀` (only the first bit set). -/
def e0 (q : ℕ) (hq : 1 ≤ q) : Fin q → Bool := fun j => decide ((j : ℕ) = 0)

theorem e0_ne_lab0 (q : ℕ) (hq : 1 ≤ q) : e0 q hq ≠ lab0 q := by
  intro h
  have := congrFun h ⟨0, by omega⟩
  simp [e0, lab0] at this

/-- **PROVED**: `σ = ρbin e₀ − ρbin lab0 = 1`. -/
theorem ρbin_single0 (q : ℕ) (hq : 1 ≤ q) : ρbin q (e0 q hq) - ρbin q (lab0 q) = 1 := by
  unfold ρbin cornerOff e0 lab0
  simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin q)]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]
  · simp

/-- **PROVED**: for the admissible family `ρbin q` (`q ≥ 1`) the whole first-dilate box is in the
window once `8|a₂|K² < Y^{-1/4} b^B`; so `BlockDelMCPQwin` at such scales is `BlockDelMCPQ` with
no identity test available at the corners `(path 0, (k₁, ι))`. -/
theorem kbox_window_bin (pc : PCtx) (q : ℕ) (hq : 1 ≤ q) (hb : 1 ≤ pc.b) (ℓ : ℝ)
    (hB : Q2.B pc ∈ H4.IntQ.C2.endpts pc.base ℓ)
    (hsmall : 8 * |(pc.P.leadingCoeff : ℝ)| * (pc.K : ℝ) ^ 2
      < (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) * (pc.b : ℝ) ^ Q2.B pc) :
    ∀ k1 ∈ pc.kbox, ¬ PMCQ.IdGapNZ pc (ρbin q) ℓ k1 := by
  refine PMCQ.kbox_window_of_small pc (ρbin q) hb ℓ (e0 q hq) (e0_ne_lab0 q hq) hB ?_
  rw [ρbin_single0 q hq]
  simpa using hsmall

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.not_IdGapNZ_of_dvd
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.not_IdGapNZ_of_struct
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ.struct_size
#print axioms H4P.HL.UR.DC.IntMCPQ.nonDeg_bin
#print axioms H4P.HL.UR.DC.IntMCPQ.famOKP_bin
#print axioms H4P.HL.UR.DC.IntMCPQ.ρbin_single0
#print axioms H4P.HL.UR.DC.IntMCPQ.kbox_window_bin
