import DigitSums.H4P.HL.UR.CubeBox.IntMCQD6_VN
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD_TermZero

/-!
# Duet D6 (20 Dec), d = 2: `LabelGowersQ` and `TerminalCfgQ` for every `q` (PROVED)

Route (replaces the digit-splitting step of `IntMCQD_Plan` by a positivity argument):
1. the grid `j/G`, `j < G L`, is `W + r/G` (`W < L`, `r < G`), and
   `⌊σ_ι (W + r/G)⌋ = σ_ι W + ⌊σ_ι r/G⌋`, so for fixed `r` the grid average over `W` is
   `D6.Vq k g σ` with `g_ι = conj^{ε_ι} f(· + c_ι)` (`labProd_grid`, `sum_grid_eq`);
2. `D6.vq_bound` (von Neumann, `2^q - 1` Cauchy–Schwarz steps in `W`, then the positivity trick
   `Σ_t G(a t) ≤ |a| Σ_u G(u)`, then `Σ_u gcube_k(difs u H) = L^n gcube_{k+n} H`):
   `Re Vq^{2^n} ≤ Π_j |σ_last - σ_j| · Re gcube_{k+n}(f)`, `n = 2^q - 1`;
3. `carry_uniform` (`H4.carry_automaton`, needs `GammaOK`) at order `k + n ≤ Kmax + 1 + n`, and
   `|σ_last - σ_j| ≤ 2 L^{ε₀}` with `ε₀ = c / (2 (n + 1))`.

Main results:
* **`labelGowersQ_holds : GammaOK b γ → LabelGowersQ b hb γ q`** (every `q`);
* **`labelGowersQγ_holds : LabelGowersQγ b hb γ q`**;
* **`terminalCfgQ_holds : TerminalCfgQ b hb γ q`** (via `terminalCfgQ_of_labelGowersγ`).
-/

open Finset

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC

namespace D6

theorem sum_range_mul_split (G L : ℕ) (hG : 0 < G) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.range (G * L), F j = ∑ r ∈ Finset.range G, ∑ W ∈ Finset.range L, F (G * W + r) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => G * p.2 + p.1) (fun j => (j % G, j / G)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_range]
    have h1 : p.2 + 1 ≤ L := hp.2
    nlinarith [hp.1]
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hG, (Nat.div_lt_iff_lt_mul hG).2 (by rw [mul_comm]; exact hj)⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
    ext
    · simp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · simp only
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt hp.1, zero_add]
  · intro j _
    simp only
    exact Nat.div_add_mod j G
  · intro p _
    rfl

theorem sum_range_zmod {L : ℕ} [NeZero L] (φ : ZMod L → ℝ) :
    ∑ W ∈ Finset.range L, φ (W : ZMod L) = ∑ x : ZMod L, φ x := by
  refine Finset.sum_nbij' (fun W : ℕ => (W : ZMod L)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro W hW
    simp only [Finset.mem_coe, Finset.mem_range] at hW
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hW]
  · intro x _; simp
  · intro _ _; rfl

theorem floor_grid (s : ℤ) (G W r : ℕ) (hG : 0 < G) :
    ⌊(s : ℝ) * (((G * W + r : ℕ) : ℝ) / G)⌋ = s * W + ⌊(s : ℝ) * ((r : ℝ) / G)⌋ := by
  have hGr : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  have e : (s : ℝ) * (((G * W + r : ℕ) : ℝ) / G) = ((s * W : ℤ) : ℝ) + (s : ℝ) * ((r : ℝ) / G) := by
    push_cast
    field_simp
  rw [e, Int.floor_intCast_add]

end D6

/-- the digit function `f(v) = e(γ s_b(v))` on `ℤ/L`. -/
noncomputable def digF (b : ℕ) (γ : ℝ) (L : ℕ) (v : ZMod L) : ℂ :=
  H4.Spec.e (γ * ((Nat.digits b v.val).sum : ℝ))

theorem norm_digF (b : ℕ) (γ : ℝ) (L : ℕ) (v : ZMod L) : ‖digF b γ L v‖ = 1 :=
  H4.GCSAux.norm_e' _

/-- the label functions on `Fin (n + 1)` for grid residue `r`. -/
noncomputable def gLab (b : ℕ) (γ : ℝ) (Lx : ℕ) {q n : ℕ} (e : (Fin q → Bool) ≃ Fin (n + 1))
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (G r : ℕ) (c' : (Fin q → Bool) → ℕ)
    (i : Fin (n + 1)) : ZMod (b ^ Lx) → ℂ :=
  fun y => conjPow (ε (e.symm i)) (digF b γ (b ^ Lx) (y +
    (((⌊(σ (e.symm i) : ℝ) * ((r : ℝ) / G)⌋ : ℤ) : ZMod (b ^ Lx)) + (c' (e.symm i) : ZMod (b ^ Lx)))))

theorem labProd_grid (b : ℕ) (γ : ℝ) (Lx : ℕ) {q n : ℕ} (e : (Fin q → Bool) ≃ Fin (n + 1))
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (G : ℕ) (hG : 0 < G) (r W : ℕ)
    (c' : (Fin q → Bool) → ℕ) :
    labProd b γ Lx σ ε (((G * W + r : ℕ) : ℝ) / G) c' =
      D6.lp (gLab b γ Lx e σ ε G r c') (fun i => σ (e.symm i)) (W : ZMod (b ^ Lx)) := by
  funext y
  unfold labProd D6.lp gLab digF
  rw [← Equiv.prod_comp e.symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [D6.floor_grid _ _ _ _ hG]
  congr 4
  push_cast
  ring

theorem norm_gLab_le (b : ℕ) (γ : ℝ) (Lx : ℕ) {q n : ℕ} (e : (Fin q → Bool) ≃ Fin (n + 1))
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (G r : ℕ) (c' : (Fin q → Bool) → ℕ)
    (i : Fin (n + 1)) (y : ZMod (b ^ Lx)) : ‖gLab b γ Lx e σ ε G r c' i y‖ ≤ 1 := by
  unfold gLab
  rw [norm_conjPow, norm_digF]

theorem gcube_gLab (b : ℕ) (γ : ℝ) (Lx : ℕ) [NeZero (b ^ Lx)] {q n : ℕ}
    (e : (Fin q → Bool) ≃ Fin (n + 1)) (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ)
    (G r : ℕ) (c' : (Fin q → Bool) → ℕ) (i : Fin (n + 1)) (s : ℕ) :
    (H4.gcube s (b ^ Lx) (gLab b γ Lx e σ ε G r c' i)).re =
      (H4.gcube s (b ^ Lx) (digF b γ (b ^ Lx))).re := by
  unfold gLab
  rw [gcube_conjPow_re (k := ε (e.symm i))
    (f := fun y => digF b γ (b ^ Lx) (y + (((⌊(σ (e.symm i) : ℝ) * ((r : ℝ) / G)⌋ : ℤ) :
      ZMod (b ^ Lx)) + (c' (e.symm i) : ZMod (b ^ Lx))))), gcube_translate]

/-- the grid average, for one residue `r`, is `Re Vq`. -/
theorem sum_grid_eq (b : ℕ) (γ : ℝ) (Lx : ℕ) [NeZero (b ^ Lx)] {q n : ℕ}
    (e : (Fin q → Bool) ≃ Fin (n + 1)) (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ)
    (G : ℕ) (hG : 0 < G) (r : ℕ) (c' : (Fin q → Bool) → ℕ) (k : ℕ) :
    ((b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ W ∈ Finset.range (b ^ Lx),
      (H4.gcube k (b ^ Lx) (labProd b γ Lx σ ε (((G * W + r : ℕ) : ℝ) / G) c')).re
      = (D6.Vq k (gLab b γ Lx e σ ε G r c') (fun i => σ (e.symm i))).re := by
  rw [D6.Vq_re]
  congr 1
  simp only [labProd_grid b γ Lx e σ ε G hG]
  exact D6.sum_range_zmod (L := b ^ Lx)
    (fun x => (H4.gcube k (b ^ Lx) (D6.lp (gLab b γ Lx e σ ε G r c') (fun i => σ (e.symm i)) x)).re)

theorem natAbs_sub_le (x y : ℤ) (B : ℝ) (hx : ((|x| : ℤ) : ℝ) ≤ B) (hy : ((|y| : ℤ) : ℝ) ≤ B) :
    (((x - y).natAbs : ℕ) : ℝ) ≤ 2 * B := by
  have h1 : (((x - y).natAbs : ℕ) : ℝ) = |(x : ℝ) - y| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  rw [Int.cast_abs] at hx hy
  rw [h1]
  have := abs_sub (x : ℝ) (y : ℝ)
  linarith

/-- **PROVED: the label-product Gowers bound for every number of labels** (generic `γ`). -/
theorem labelGowersQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ) :
    LabelGowersQ b hb γ q := by
  intro Kmax
  set n : ℕ := 2 ^ q - 1 with hn
  have hcard : Fintype.card (Fin q → Bool) = n + 1 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have := Nat.one_le_two_pow (n := q)
    omega
  set e : (Fin q → Bool) ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard with he
  obtain ⟨c, hc, C, hC, H⟩ := carry_uniform b hb γ hγ (Kmax + 1 + n)
  set N : ℕ := 2 ^ n with hN
  have hNpos : (0 : ℝ) < N := by positivity
  set ε₀ : ℝ := c / (2 * ((n : ℝ) + 1)) with hε₀
  refine ⟨c / (2 * N), by positivity, ε₀, by positivity, ((2 : ℝ) ^ n * C) ^ ((N : ℝ)⁻¹),
    Real.rpow_nonneg (by positivity) _, ?_⟩
  intro k hk1 hk2 Lx σ hσ hσb ε G hG c'
  have : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  set A : ℝ := (b : ℝ) ^ Lx with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hA0 : 0 < A := by linarith
  set Bd : ℝ := ((2 : ℝ) ^ n * C) ^ ((N : ℝ)⁻¹) * A ^ (-(c / (2 * N))) with hBd
  have hBd0 : 0 ≤ Bd := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hA0.le _)
  -- the digit-function cube
  have hcar : (H4.gcube (k + n) (b ^ Lx) (digF b γ (b ^ Lx))).re ≤ C * A ^ (-c) := by
    have h := H (k + n) (by omega) (by omega) Lx
    have e1 : H4.gcube (k + n) (b ^ Lx) (digF b γ (b ^ Lx)) = H4.cubeAvg (b ^ Lx) (k + n)
        (fun v => H4.Spec.e (γ * ((Nat.digits b v.val).sum : ℝ))) := rfl
    rw [e1]
    refine (Complex.re_le_norm _).trans (h.trans (le_of_eq ?_))
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  -- the power bound
  have hpow : (2 * A ^ ε₀) ^ n * (C * A ^ (-c)) ≤ 2 ^ n * C * A ^ (-(c / 2)) := by
    have e1 : (2 * A ^ ε₀) ^ n * (C * A ^ (-c)) = 2 ^ n * C * A ^ (ε₀ * n + -c) := by
      rw [mul_pow, ← Real.rpow_natCast (A ^ ε₀), ← Real.rpow_mul hA0.le,
        Real.rpow_add hA0]
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA1 ?_) (by positivity)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have : ε₀ * n ≤ c / 2 := by
      rw [hε₀, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- per residue
  have hper : ∀ r : ℕ, (D6.Vq k (gLab b γ Lx e σ ε G r c') (fun i => σ (e.symm i))).re ≤ Bd := by
    intro r
    set V := (D6.Vq k (gLab b γ Lx e σ ε G r c') (fun i => σ (e.symm i))).re with hV
    have hV0 : 0 ≤ V := D6.Vq_re_nonneg k (by omega) _ _
    have hd : ∀ j : Fin n, σ (e.symm (Fin.last n)) - σ (e.symm j.castSucc) ≠ 0 := by
      intro j h
      have := e.symm.injective (hσ (sub_eq_zero.1 h))
      exact (Fin.castSucc_lt_last j).ne' this
    have hb1 := D6.vq_bound k (by omega) n (gLab b γ Lx e σ ε G r c')
      (norm_gLab_le b γ Lx e σ ε G r c') (fun i => σ (e.symm i)) hd
    rw [gcube_gLab] at hb1
    have hprod : (∏ j : Fin n, (((σ (e.symm (Fin.last n)) - σ (e.symm j.castSucc)).natAbs : ℕ) : ℝ))
        ≤ (2 * A ^ ε₀) ^ n := by
      calc _ ≤ ∏ _j : Fin n, (2 * A ^ ε₀) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ =>
              natAbs_sub_le _ _ _ (hσb _) (hσb _))
        _ = (2 * A ^ ε₀) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hg0 : 0 ≤ (H4.gcube (k + n) (b ^ Lx) (digF b γ (b ^ Lx))).re :=
      (H4.gcube_real_nonneg _ _ (by omega) _).2
    have hVN : V ^ N ≤ 2 ^ n * C * A ^ (-(c / 2)) :=
      hb1.trans ((mul_le_mul hprod hcar hg0 (by positivity)).trans hpow)
    have hNn : (N : ℕ) ≠ 0 := by positivity
    have e1 : V = (V ^ N) ^ ((N : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hV0 hNn).symm
    rw [e1]
    calc (V ^ N) ^ ((N : ℝ)⁻¹) ≤ (2 ^ n * C * A ^ (-(c / 2))) ^ ((N : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hV0 _) hVN (by positivity)
      _ = Bd := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hA0.le _), ← Real.rpow_mul hA0.le]
          congr 2
          field_simp
  -- average over the grid
  have hLr : (0 : ℝ) < ((b ^ Lx : ℕ) : ℝ) := by positivity
  have hGr : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG
  have e2 : ∀ r : ℕ, ∑ W ∈ Finset.range (b ^ Lx),
      (H4.gcube k (b ^ Lx) (labProd b γ Lx σ ε (((G * W + r : ℕ) : ℝ) / G) c')).re
      = ((b ^ Lx : ℕ) : ℝ) * (D6.Vq k (gLab b γ Lx e σ ε G r c') (fun i => σ (e.symm i))).re := by
    intro r
    rw [← sum_grid_eq b γ Lx e σ ε G hG r c' k]
    field_simp
  show ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (G * b ^ Lx),
      (H4.gcube k (b ^ Lx) (labProd b γ Lx σ ε ((j : ℝ) / G) c')).re ≤ Bd
  rw [D6.sum_range_mul_split G (b ^ Lx) hG, Finset.sum_congr rfl fun r _ => e2 r]
  calc ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range G, ((b ^ Lx : ℕ) : ℝ) *
        (D6.Vq k (gLab b γ Lx e σ ε G r c') (fun i => σ (e.symm i))).re
      ≤ ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ r ∈ Finset.range G, ((b ^ Lx : ℕ) : ℝ) * Bd :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (hper r) hLr.le) (by positivity)
    _ = Bd := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

/-- **PROVED**: `LabelGowersQγ` for every `q`. -/
theorem labelGowersQγ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : LabelGowersQγ b hb γ q :=
  fun hγ => labelGowersQ_holds b hb γ hγ q

/-- **PROVED: the d = 2 terminal estimate `TerminalCfgQ` for every `q`.** -/
theorem terminalCfgQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : TerminalCfgQ b hb γ q :=
  terminalCfgQ_of_labelGowersγ b hb γ q (labelGowersQγ_holds b hb γ q)

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.D6.sum_range_mul_split
#print axioms H4P.HL.UR.DC.IntMCQ.labProd_grid
#print axioms H4P.HL.UR.DC.IntMCQ.sum_grid_eq
#print axioms H4P.HL.UR.DC.IntMCQ.labelGowersQ_holds
#print axioms H4P.HL.UR.DC.IntMCQ.labelGowersQγ_holds
#print axioms H4P.HL.UR.DC.IntMCQ.terminalCfgQ_holds
