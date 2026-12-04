import Mathlib
import DigitSums.D12Blocks

/-!
# D12 §6: which block functions qualify (Theorem `thm:criterion`)

Paper: `papers/D12-block-functions/block_functions.tex`, Section 6, Theorem `thm:criterion`
and its proof (transfer matrices), Remark `rem:criterion`.

Work package W4a (round 4 Lean ledger).

## Layout

* §A. A digit automaton over an arbitrary finite state set `V`, digits `Fin g`, a transition
  `nxt : V → Fin g → V` and level-dependent weights `wt j w a`. `runProd` is the (truncated)
  product along the run of the automaton over the base-`g` digits of `m`; `transfer j` is the
  matrix `A_j`; `matProd j ℓ = A_j A_{j+1} ⋯ A_{j+ℓ-1}`.
  `blocksum`: the identity (eq:blocksum), exactly.
* §B. Contraction (`‖A_j v‖_∞ ≤ ‖v‖_∞`), block bound, the decomposition of `[0, L)` into
  aligned blocks (`sum_range_le_blocks`), and Gelfand's formula (Mathlib) giving
  `‖M^k‖ ≤ C ρ₁^k` when `spectralRadius M < 1`.
* §C. The equality case: the averaging lemma, propagation along paths, the periodic chain
  `ṽ_j`, all on an abstract automaton.
* §D. The de Bruijn graph on `V = Fin k → Fin g` (`k = r - 1`), exact-`k`-step reachability,
  the `Δ_j` argument and the change of variables `ψ ↦ ψ̃`; the criterion (eq:criterion).
* §E. The main theorem for the reduced sums `F_w(m)`: `spectralRadius_lt_one` (criterion fails
  ⇒ `ρ(M) < 1`), `saving_of_not_criterion`, `geom_bound`, `power_saving_of_not_criterion`
  (`|∑_{m<L} F_w(m)| ≤ C' L^{1-δ}`, `0 < δ ≤ 1/2`).
* Remark `rem:criterion` (2) (`criterion_add`, `criterion_neg`, `criterion_int`) and (4)
  (`rem4_not_criterion`).

NOT formalized: (i) the reduction step of the proof (splitting `n = n_1 + S m`,
`S = g^{K+r-1}`, `c/q ≡ c_1/q_g + c_2/q'`, which rewrites `f(n) e(-cn/q)` as `ξ(n_1) F_{w_0}(m)`);
(ii) the "only if" direction (Example `ex:nonuniform`(3): the criterion makes `f` periodic);
(iii) the link to Proposition `prop:equiv` / Theorem A for `α = t/b`. Nothing is taken as a
hypothesis: the statements below are about the reduced sums `F_w` and the matrices `A_j`.
-/

set_option linter.unusedSectionVars false

namespace DigitSums
namespace D12Crit

open Finset Matrix

/-! ## §A. Digit automata and the identity (eq:blocksum) -/

section Automaton

variable {V : Type*} [Fintype V] [DecidableEq V] {g : ℕ} [NeZero g]

/-- The lowest base-`g` digit of `m`, as an element of `Fin g`. -/
def low (g : ℕ) [NeZero g] (m : ℕ) : Fin g := ⟨m % g, Nat.mod_lt _ (NeZero.pos g)⟩

/-- Truncated run product: `runProd nxt wt N j w m = ∏_{i < N} wt (j+i) w_i ε_i(m)`, where
`w_0 = w` and `w_{i+1} = nxt w_i ε_i(m)`. -/
def runProd (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) : ℕ → ℕ → V → ℕ → ℂ
  | 0, _, _, _ => 1
  | N + 1, j, w, m => wt j w (low g m) * runProd nxt wt N (j + 1) (nxt w (low g m)) (m / g)

/-- The transfer matrix `A_j`: `(A_j)_{w,w'} = g⁻¹ ∑_{a : nxt w a = w'} wt j w a`. -/
noncomputable def transfer (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) (j : ℕ) :
    Matrix V V ℂ :=
  fun w w' => (g : ℂ)⁻¹ * ∑ a : Fin g, if nxt w a = w' then wt j w a else 0

/-- `matProd j ℓ = A_j A_{j+1} ⋯ A_{j+ℓ-1}`. -/
noncomputable def matProd (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) :
    ℕ → ℕ → Matrix V V ℂ
  | _, 0 => 1
  | j, ℓ + 1 => transfer nxt wt j * matProd nxt wt (j + 1) ℓ

theorem transfer_mulVec (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) (j : ℕ) (v : V → ℂ)
    (w : V) : (transfer nxt wt j *ᵥ v) w = (g : ℂ)⁻¹ * ∑ a : Fin g, wt j w a * v (nxt w a) := by
  simp only [mulVec, dotProduct, transfer, mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (g n : ℕ) (f : ℕ → M) :
    ∑ u ∈ range (g * n), f u = ∑ a ∈ range g, ∑ u ∈ range n, f (a + g * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show g * (n + 1) = g * n + g by ring, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl (fun a _ => by rw [add_comm])

theorem sum_fin_eq_sum_range {M : Type*} [AddCommMonoid M] (f : Fin g → M) :
    ∑ a : Fin g, f a = ∑ a ∈ range g, f (low g a) := by
  rw [Finset.sum_range (fun a => f (low g a))]
  refine sum_congr rfl (fun a _ => ?_)
  congr 1; ext; simp [low, Nat.mod_eq_of_lt a.2]

omit [NeZero g] in
theorem matProd_succ' (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) (j ℓ : ℕ) :
    matProd nxt wt j (ℓ + 1) = transfer nxt wt j * matProd nxt wt (j + 1) ℓ := rfl

/-- **(eq:blocksum)** (D12 §6, proof of Theorem `thm:criterion`): for all `ℓ, N, j, w, B`,
`∑_{u < g^ℓ} F(B g^ℓ + u) = g^ℓ (A_j ⋯ A_{j+ℓ-1} τ_B)(w)`, where `F` is the run product over
`ℓ + N` digit levels starting at level `j` and `τ_B(w') = ` the run product of the remaining
`N` levels from state `w'` on the digits of `B`. Exact identity. -/
theorem blocksum (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) (ℓ N : ℕ) :
    ∀ (j : ℕ) (w : V) (B : ℕ),
      ∑ u ∈ range (g ^ ℓ), runProd nxt wt (ℓ + N) j w (B * g ^ ℓ + u) =
        (g : ℂ) ^ ℓ * (matProd nxt wt j ℓ *ᵥ fun w' => runProd nxt wt N (j + ℓ) w' B) w := by
  induction ℓ with
  | zero => intro j w B; simp [matProd]
  | succ ℓ ih =>
    intro j w B
    have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne g)
    have hstep : ∀ a ∈ range g, ∑ u ∈ range (g ^ ℓ),
        runProd nxt wt (ℓ + 1 + N) j w (B * g ^ (ℓ + 1) + (a + g * u)) =
        wt j w (low g a) * ((g : ℂ) ^ ℓ * (matProd nxt wt (j + 1) ℓ *ᵥ
          fun w' => runProd nxt wt N (j + (ℓ + 1)) w' B) (nxt w (low g a))) := by
      intro a ha
      have ha' : a < g := mem_range.1 ha
      have hgp : 0 < g := NeZero.pos g
      rw [show j + (ℓ + 1) = j + 1 + ℓ by ring, ← ih (j + 1) (nxt w (low g a)) B, mul_sum]
      refine sum_congr rfl (fun u _ => ?_)
      have e1 : B * g ^ (ℓ + 1) + (a + g * u) = a + g * (B * g ^ ℓ + u) := by ring
      have hlow : low g (B * g ^ (ℓ + 1) + (a + g * u)) = low g a := by
        ext; simp only [low, e1, Nat.add_mul_mod_self_left]
      have hdiv : (B * g ^ (ℓ + 1) + (a + g * u)) / g = B * g ^ ℓ + u := by
        rw [e1, Nat.add_mul_div_left _ _ hgp, Nat.div_eq_of_lt ha', zero_add]
      rw [show ℓ + 1 + N = (ℓ + N) + 1 by ring, runProd, hlow, hdiv]
    rw [show g ^ (ℓ + 1) = g * g ^ ℓ by ring, sum_range_mul_split]
    rw [show g * g ^ ℓ = g ^ (ℓ + 1) by ring]
    rw [sum_congr rfl hstep, matProd_succ', ← mulVec_mulVec, transfer_mulVec,
      sum_fin_eq_sum_range, pow_succ', mul_sum, mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    field_simp

/-! ## §B. Contraction, block bounds, aligned-block decomposition, Gelfand -/

theorem matProd_add (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) (a b : ℕ) :
    ∀ j, matProd nxt wt j (a + b) = matProd nxt wt j a * matProd nxt wt (j + a) b := by
  induction a with
  | zero => intro j; simp [matProd]
  | succ a ih =>
    intro j
    rw [show a + 1 + b = (a + b) + 1 by ring, matProd_succ', ih, matProd_succ', mul_assoc,
      show j + 1 + a = j + (a + 1) by ring]

theorem matProd_periodic (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) {P : ℕ}
    (hper : ∀ j w a, wt (j + P) w a = wt j w a) (ℓ : ℕ) :
    ∀ j, matProd nxt wt (j + P) ℓ = matProd nxt wt j ℓ := by
  induction ℓ with
  | zero => intro j; rfl
  | succ ℓ ih =>
    intro j
    have h1 : transfer nxt wt (j + P) = transfer nxt wt j := by
      ext w w'; simp [transfer, hper]
    rw [matProd_succ', matProd_succ', h1, show j + P + 1 = (j + 1) + P by ring, ih]

theorem matProd_periodic_mul (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) {P : ℕ}
    (hper : ∀ j w a, wt (j + P) w a = wt j w a) (ℓ k : ℕ) :
    matProd nxt wt (P * k) ℓ = matProd nxt wt 0 ℓ := by
  induction k with
  | zero => simp
  | succ k ih => rw [show P * (k + 1) = P * k + P by ring, matProd_periodic nxt wt hper, ih]

/-- `A_0 ⋯ A_{Pk-1} = M^k` with `M = A_0 ⋯ A_{P-1}`, by periodicity. -/
theorem matProd_pow (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ) {P : ℕ}
    (hper : ∀ j w a, wt (j + P) w a = wt j w a) (k : ℕ) :
    matProd nxt wt 0 (P * k) = matProd nxt wt 0 P ^ k := by
  induction k with
  | zero => simp [matProd]
  | succ k ih =>
    rw [show P * (k + 1) = P * k + P by ring, matProd_add, ih, zero_add,
      matProd_periodic_mul nxt wt hper, pow_succ]

/-- Contraction: `|wt| ≤ 1` gives `‖A_j v‖_∞ ≤ ‖v‖_∞` (coordinatewise form). -/
theorem transfer_contract (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ)
    (hwt : ∀ j w a, ‖wt j w a‖ ≤ 1) (j : ℕ) (v : V → ℂ) (c : ℝ)
    (hv : ∀ w, ‖v w‖ ≤ c) (w : V) : ‖(transfer nxt wt j *ᵥ v) w‖ ≤ c := by
  rw [transfer_mulVec, norm_mul, norm_inv, Complex.norm_natCast]
  have hgp : (0 : ℝ) < g := Nat.cast_pos.2 (NeZero.pos g)
  rw [inv_mul_le_iff₀ hgp]
  calc ‖∑ a : Fin g, wt j w a * v (nxt w a)‖ ≤ ∑ a : Fin g, ‖wt j w a * v (nxt w a)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a : Fin g, c := by
        refine sum_le_sum (fun a _ => ?_)
        rw [norm_mul]
        exact (mul_le_mul (hwt j w a) (hv _) (norm_nonneg _) zero_le_one).trans (by simp)
    _ = g * c := by simp

theorem matProd_contract (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ)
    (hwt : ∀ j w a, ‖wt j w a‖ ≤ 1) (c : ℝ) (ℓ : ℕ) :
    ∀ j (v : V → ℂ), (∀ w, ‖v w‖ ≤ c) → ∀ w, ‖(matProd nxt wt j ℓ *ᵥ v) w‖ ≤ c := by
  induction ℓ with
  | zero => intro j v hv w; simpa [matProd] using hv w
  | succ ℓ ih =>
    intro j v hv w
    rw [matProd_succ', ← mulVec_mulVec]
    exact transfer_contract nxt wt hwt j _ c (ih (j + 1) v hv) w

theorem runProd_norm_le (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ)
    (hwt : ∀ j w a, ‖wt j w a‖ ≤ 1) (N : ℕ) : ∀ j w m, ‖runProd nxt wt N j w m‖ ≤ 1 := by
  induction N with
  | zero => intro j w m; simp [runProd]
  | succ N ih =>
    intro j w m
    rw [runProd, norm_mul]
    exact (mul_le_mul (hwt _ _ _) (ih _ _ _) (norm_nonneg _) zero_le_one).trans (by simp)

/-- Decomposition of `[0, L)` into aligned blocks `[B g^ℓ, (B+1) g^ℓ)`, at most `g - 1` per
level: if every aligned block sum at level `ℓ` is bounded by `b ℓ`, then
`|∑_{m<L} F(m)| ≤ (g - 1) ∑_{ℓ<N} b ℓ` whenever `L < g^N`. -/
theorem sum_range_le_blocks (N : ℕ) :
    ∀ (F : ℕ → ℂ) (b : ℕ → ℝ),
      (∀ ℓ < N, ∀ B, ‖∑ u ∈ range (g ^ ℓ), F (B * g ^ ℓ + u)‖ ≤ b ℓ) →
      ∀ L, L < g ^ N → ‖∑ m ∈ range L, F m‖ ≤ ((g : ℝ) - 1) * ∑ ℓ ∈ range N, b ℓ := by
  have hgp : 0 < g := NeZero.pos g
  induction N with
  | zero => intro F b _ L hL; simp at hL; subst hL; simp
  | succ N ih =>
    intro F b hb L hL
    set G : ℕ → ℂ := fun m' => ∑ a ∈ range g, F (a + g * m') with hG
    have hGb : ∀ ℓ < N, ∀ B, ‖∑ u ∈ range (g ^ ℓ), G (B * g ^ ℓ + u)‖ ≤ b (ℓ + 1) := by
      intro ℓ hℓ B
      have := hb (ℓ + 1) (by omega) B
      rw [show g ^ (ℓ + 1) = g * g ^ ℓ by ring, sum_range_mul_split] at this
      rw [hG]; simp only
      rw [Finset.sum_comm]
      convert this using 3 with a _ u _
      congr 1; ring_nf
    have hL' : L / g < g ^ N := by
      rw [Nat.div_lt_iff_lt_mul hgp]; rw [pow_succ] at hL; exact hL
    have h1 := ih G (fun ℓ => b (ℓ + 1)) hGb (L / g) hL'
    have hb0 : ∀ B, ‖F B‖ ≤ b 0 := fun B => by simpa using hb 0 (by omega) B
    have hdecomp : ∑ m ∈ range L, F m =
        ∑ m' ∈ range (L / g), G m' + ∑ i ∈ range (L % g), F (g * (L / g) + i) := by
      conv_lhs => rw [← Nat.div_add_mod L g, sum_range_add]
      rw [sum_range_mul_split, Finset.sum_comm]
    rw [hdecomp]
    have h2 : ‖∑ i ∈ range (L % g), F (g * (L / g) + i)‖ ≤ ((g : ℝ) - 1) * b 0 := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (fun i _ => hb0 _)).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have : ((L % g : ℕ) : ℝ) ≤ (g : ℝ) - 1 := by
        have := Nat.mod_lt L hgp
        have : L % g + 1 ≤ g := this
        have : ((L % g : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast this
        linarith
      exact mul_le_mul_of_nonneg_right this ((norm_nonneg _).trans (hb0 0))
    calc _ ≤ ‖∑ m' ∈ range (L / g), G m'‖ + ‖∑ i ∈ range (L % g), F (g * (L / g) + i)‖ :=
          norm_add_le _ _
      _ ≤ ((g : ℝ) - 1) * ∑ ℓ ∈ range N, b (ℓ + 1) + ((g : ℝ) - 1) * b 0 := add_le_add h1 h2
      _ = ((g : ℝ) - 1) * ∑ ℓ ∈ range (N + 1), b ℓ := by rw [sum_range_succ' b N]; ring


section Gelfand

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
open Filter Topology

/-- **Gelfand's formula** (Mathlib, `spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius`,
for the row-sum operator norm `‖·‖_∞` on `ℂ^{V×V}`): if `ρ(M) < 1` there are `ρ₁ ∈ (0, 1)` and
`C ≥ 0` with `‖M^k‖_∞ ≤ C ρ₁^k` for all `k`. -/
theorem gelfand_bound (M : Matrix V V ℂ)
    (hM : spectralRadius ℂ M < 1) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖M ^ k‖ ≤ C * ρ₁ ^ k := by
  obtain ⟨x, hx1, hx2⟩ := exists_between hM
  have hxtop : x ≠ ⊤ := ne_top_of_lt hx2
  have hx0 : 0 < x := lt_of_le_of_lt (by simp) hx1
  set ρ : NNReal := x.toNNReal with hρ
  have hxρ : x = (ρ : ENNReal) := (ENNReal.coe_toNNReal hxtop).symm
  have hρ0 : 0 < ρ := by
    rw [hxρ] at hx0; exact_mod_cast hx0
  have hρ1 : ρ < 1 := by
    rw [hxρ] at hx2; exact_mod_cast hx2
  have hev := (spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius M).eventually
    (gt_mem_nhds hx1)
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  have hbig : ∀ n, n0 + 1 ≤ n → ‖M ^ n‖ ≤ (ρ : ℝ) ^ n := by
    intro n hn
    have h := hn0 n (by omega)
    rw [hxρ] at h
    rw [← ENNReal.coe_rpow_of_nonneg _ (by positivity)] at h
    have h' : ‖M ^ n‖₊ ^ (1 / n : ℝ) < ρ := by exact_mod_cast h
    have hn' : n ≠ 0 := by omega
    have h2 : ‖M ^ n‖₊ < ρ ^ n := by
      have := pow_lt_pow_left₀ h' (by positivity) hn'
      rwa [one_div, NNReal.rpow_inv_natCast_pow _ hn'] at this
    have : (‖M ^ n‖₊ : ℝ) ≤ ((ρ ^ n : NNReal) : ℝ) := by exact_mod_cast h2.le
    simpa using this
  refine ⟨ρ, by exact_mod_cast hρ0, by exact_mod_cast hρ1,
    1 + ∑ n ∈ range (n0 + 1), ‖M ^ n‖ / (ρ : ℝ) ^ n, by positivity, fun k => ?_⟩
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  have hS : 0 ≤ ∑ n ∈ range (n0 + 1), ‖M ^ n‖ / (ρ : ℝ) ^ n := by positivity
  rcases lt_or_ge k (n0 + 1) with hk | hk
  · have h1 : ‖M ^ k‖ / (ρ : ℝ) ^ k ≤ ∑ n ∈ range (n0 + 1), ‖M ^ n‖ / (ρ : ℝ) ^ n :=
      single_le_sum (f := fun n => ‖M ^ n‖ / (ρ : ℝ) ^ n) (fun n _ => by positivity)
        (mem_range.2 hk)
    have hp : (0 : ℝ) < (ρ : ℝ) ^ k := pow_pos hρr k
    rw [div_le_iff₀ hp] at h1
    nlinarith
  · have := hbig k hk
    have hp : (0 : ℝ) < (ρ : ℝ) ^ k := pow_pos hρr k
    nlinarith

/-- Block bound (D12 §6, "If `ρ(M) < 1`"): with `‖M^k‖_∞ ≤ C ρ₁^k`, every aligned block sum
`∑_{u<g^ℓ} F(B g^ℓ + u)` is at most `g^ℓ C ρ₁^{⌊ℓ/P⌋}`, uniformly in `B` and the start state `w`.
Only products starting at `A_0` occur. -/
theorem block_bound (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ)
    (hwt : ∀ j w a, ‖wt j w a‖ ≤ 1) {P : ℕ}
    (hper : ∀ j w a, wt (j + P) w a = wt j w a) (C ρ₁ : ℝ)
    (hpow : ∀ k : ℕ, ‖matProd nxt wt 0 P ^ k‖ ≤ C * ρ₁ ^ k) (ℓ N : ℕ) (w : V) (B : ℕ) :
    ‖∑ u ∈ range (g ^ ℓ), runProd nxt wt (ℓ + N) 0 w (B * g ^ ℓ + u)‖ ≤
      (g : ℝ) ^ ℓ * (C * ρ₁ ^ (ℓ / P)) := by
  rw [blocksum, norm_mul, norm_pow, Complex.norm_natCast, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set τ : V → ℂ := fun w' => runProd nxt wt N ℓ w' B
  have hτ : ∀ w', ‖τ w'‖ ≤ 1 := fun w' => runProd_norm_le nxt wt hwt N ℓ w' B
  set s := ℓ % P
  set k := ℓ / P
  have hℓ : ℓ = P * k + s := (Nat.div_add_mod ℓ P).symm
  have hsplit : matProd nxt wt 0 ℓ = matProd nxt wt 0 P ^ k * matProd nxt wt 0 s := by
    rw [hℓ, matProd_add, matProd_pow nxt wt hper, zero_add, matProd_periodic_mul nxt wt hper]
  set x := matProd nxt wt 0 s *ᵥ τ
  have hx : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2
    (matProd_contract nxt wt hwt 1 s 0 τ hτ)
  rw [hsplit, ← mulVec_mulVec]
  calc ‖(matProd nxt wt 0 P ^ k *ᵥ x) w‖ ≤ ‖matProd nxt wt 0 P ^ k *ᵥ x‖ := norm_le_pi_norm _ w
    _ ≤ ‖matProd nxt wt 0 P ^ k‖ * ‖x‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖matProd nxt wt 0 P ^ k‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ C * ρ₁ ^ k := by rw [mul_one]; exact hpow k

/-- Partial sums (D12 §6, "If `ρ(M) < 1`", before the conversion to `L^{1-δ}`): for every
truncation `T ≥ N` and `L < g^N`,
`|∑_{m<L} F_w(m)| ≤ (g-1) ∑_{ℓ<N} g^ℓ C ρ₁^{⌊ℓ/P⌋}`. -/
theorem partial_sum_bound (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ)
    (hwt : ∀ j w a, ‖wt j w a‖ ≤ 1) {P : ℕ}
    (hper : ∀ j w a, wt (j + P) w a = wt j w a) (C ρ₁ : ℝ)
    (hpow : ∀ k : ℕ, ‖matProd nxt wt 0 P ^ k‖ ≤ C * ρ₁ ^ k) (w : V) (T N L : ℕ)
    (hNT : N ≤ T) (hL : L < g ^ N) :
    ‖∑ m ∈ range L, runProd nxt wt T 0 w m‖ ≤
      ((g : ℝ) - 1) * ∑ ℓ ∈ range N, (g : ℝ) ^ ℓ * (C * ρ₁ ^ (ℓ / P)) := by
  refine sum_range_le_blocks N _ _ (fun ℓ hℓ B => ?_) L hL
  have := block_bound nxt wt hwt hper C ρ₁ hpow ℓ (T - ℓ) w B
  rwa [show ℓ + (T - ℓ) = T by omega] at this

end Gelfand

/-! ## §C. The equality case on an abstract automaton -/

/-- Averaging lemma: an average of `n` complex numbers of modulus `≤ 1` that has modulus `1`
has all its terms equal to it. -/
theorem avg_eq {n : ℕ} (hn : 0 < n) (z : ℂ) (zs : Fin n → ℂ)
    (h : z = (n : ℂ)⁻¹ * ∑ a, zs a) (hzs : ∀ a, ‖zs a‖ ≤ 1) (hz : ‖z‖ = 1) :
    ∀ a, zs a = z := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsum : ∑ a, zs a = n * z := by rw [h, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  set t : Fin n → ℝ := fun a => (zs a * (starRingEnd ℂ) z).re with ht
  have ht1 : ∀ a, t a ≤ 1 := by
    intro a
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hz, mul_one]; exact hzs a
  have hzz : (z * (starRingEnd ℂ) z).re = 1 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hz]; norm_num
  have htsum : ∑ a, t a = n := by
    rw [ht]; simp only
    rw [← Complex.re_sum, ← sum_mul, hsum, mul_assoc]
    simp [hzz]
  have hz0 : ∑ a, (1 - t a) = 0 := by
    rw [sum_sub_distrib, htsum]; simp
  have hzero := (sum_eq_zero_iff_of_nonneg (fun a _ => by linarith [ht1 a])).1 hz0
  intro a
  have hta : t a = 1 := by linarith [hzero a (mem_univ a)]
  have hns : Complex.normSq (zs a - z) ≤ 0 := by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz]
    have : ‖zs a‖ ^ 2 ≤ 1 := by
      have := hzs a
      nlinarith [norm_nonneg (zs a)]
    have h2 : (zs a * (starRingEnd ℂ) z).re = 1 := hta
    linarith
  have : Complex.normSq (zs a - z) = 0 := le_antisymm hns (Complex.normSq_nonneg _)
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 this)

/-- A walk in the automaton along a list of digits. -/
def walk (nxt : V → Fin g → V) : V → List (Fin g) → V
  | w, [] => w
  | w, a :: ds => walk nxt (nxt w a) ds

section Chain

variable (nxt : V → Fin g → V) (wt : ℕ → V → Fin g → ℂ)

/-- One step of the equality case: if `ṽ_j = μ⁻¹ A_j ṽ_{j+1}`, `‖ṽ_{j+1}‖_∞ ≤ 1`, `|wt| = 1`,
`|μ| = 1` and `|ṽ_j(w)| = 1`, then every term of the average equals `ṽ_j(w)`, i.e.
`wt j w a ṽ_{j+1}(w·a) = μ ṽ_j(w)`, and `|ṽ_{j+1}(w·a)| = 1` for every digit `a`. -/
theorem edge_eq (hwt : ∀ j w a, ‖wt j w a‖ = 1) (μ : ℂ) (hμ : ‖μ‖ = 1) (vt : ℕ → V → ℂ)
    (hrec : ∀ j w, vt j w = μ⁻¹ * (transfer nxt wt j *ᵥ vt (j + 1)) w)
    (hle : ∀ j w, ‖vt j w‖ ≤ 1) (j : ℕ) (w : V) (htop : ‖vt j w‖ = 1) (a : Fin g) :
    wt j w a * vt (j + 1) (nxt w a) = μ * vt j w ∧ ‖vt (j + 1) (nxt w a)‖ = 1 := by
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hav := avg_eq (NeZero.pos g) (vt j w) (fun a => μ⁻¹ * (wt j w a * vt (j + 1) (nxt w a)))
    (by rw [hrec, transfer_mulVec, ← mul_sum]; ring)
    (fun a => by
      rw [norm_mul, norm_mul, norm_inv, hμ, hwt, inv_one, one_mul, one_mul]; exact hle _ _)
    htop a
  have h1 : wt j w a * vt (j + 1) (nxt w a) = μ * vt j w := by
    rw [← hav, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
  refine ⟨h1, ?_⟩
  have := congrArg norm h1
  rw [norm_mul, norm_mul, hwt, hμ, htop, one_mul] at this
  simpa using this

theorem walk_top (hwt : ∀ j w a, ‖wt j w a‖ = 1) (μ : ℂ) (hμ : ‖μ‖ = 1) (vt : ℕ → V → ℂ)
    (hrec : ∀ j w, vt j w = μ⁻¹ * (transfer nxt wt j *ᵥ vt (j + 1)) w)
    (hle : ∀ j w, ‖vt j w‖ ≤ 1) (ds : List (Fin g)) :
    ∀ j w, ‖vt j w‖ = 1 → ‖vt (j + ds.length) (walk nxt w ds)‖ = 1 := by
  induction ds with
  | nil => intro j w h; simpa [walk] using h
  | cons a ds ih =>
    intro j w h
    have := ih (j + 1) (nxt w a) (edge_eq nxt wt hwt μ hμ vt hrec hle j w h a).2
    simpa [walk, show j + 1 + ds.length = j + (ds.length + 1) by ring] using this

/-- **Equality case, propagation** (D12 §6, "If `ρ(M) = 1`"; with the referee's repair: exact
`K`-step reachability, `K = r - 1` for the de Bruijn graph). If one coordinate of `ṽ_{j₀}` has
modulus `1`, every vertex can be reached from every vertex by a walk of exactly `K` edges, and
`ṽ` is `P`-periodic, then `|ṽ_j(w)| = 1` for all `j` and `w`. -/
theorem all_top (hwt : ∀ j w a, ‖wt j w a‖ = 1) (μ : ℂ) (hμ : ‖μ‖ = 1) (vt : ℕ → V → ℂ)
    (hrec : ∀ j w, vt j w = μ⁻¹ * (transfer nxt wt j *ᵥ vt (j + 1)) w)
    (hle : ∀ j w, ‖vt j w‖ ≤ 1) {P : ℕ} (hP : 0 < P) (hvper : ∀ j, vt (j + P) = vt j)
    (K : ℕ) (hreach : ∀ w w' : V, ∃ ds : List (Fin g), ds.length = K ∧ walk nxt w ds = w')
    (j₀ : ℕ) (w₀ : V) (h₀ : ‖vt j₀ w₀‖ = 1) : ∀ j w, ‖vt j w‖ = 1 := by
  -- some vertex is on top at every level `j ≥ j₀`
  have hex : ∀ i, ∃ w, ‖vt (j₀ + i) w‖ = 1 := by
    intro i
    induction i with
    | zero => exact ⟨w₀, h₀⟩
    | succ i ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨nxt w 0, (edge_eq nxt wt hwt μ hμ vt hrec hle _ w hw 0).2⟩
  have hper' : ∀ j k, vt (j + P * k) = vt j := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih => rw [show j + P * (k + 1) = (j + P * k) + P by ring, hvper, ih]
  intro j w
  rw [← hper' j (j₀ + K)]
  obtain ⟨w1, hw1⟩ := hex (j + P * (j₀ + K) - K - j₀)
  obtain ⟨ds, hds, hwalk⟩ := hreach w1 w
  have := walk_top nxt wt hwt μ hμ vt hrec hle ds _ w1 hw1
  rw [hwalk, hds] at this
  have hP' : j₀ + K ≤ P * (j₀ + K) := Nat.le_mul_of_pos_left _ hP
  rwa [show j₀ + (j + P * (j₀ + K) - K - j₀) + K = j + P * (j₀ + K) by omega] at this

theorem transfer_mod (wt : ℕ → V → Fin g → ℂ) {P : ℕ}
    (hper : ∀ j w a, wt (j + P) w a = wt j w a) (j : ℕ) :
    transfer nxt wt j = transfer nxt wt (j % P) := by
  have h : ∀ i k, wt (i + P * k) = wt i := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih => funext w a; rw [show i + P * (k + 1) = (i + P * k) + P by ring, hper, ih]
  ext w w'
  simp only [transfer]
  rw [show j = j % P + P * (j / P) from (Nat.mod_add_div j P).symm, h]
  simp

/-- **Equality case, the periodic chain** (D12 §6, "If `ρ(M) = 1`"): from an eigenvector
`M v = λ v`, `v ≠ 0`, `|λ| ≥ 1`, of `M = A_0 ⋯ A_{P-1}`, build `μ` with `|μ| = 1` (`μ^P = λ`)
and a `P`-periodic chain `ṽ_j = μ⁻¹ A_j ṽ_{j+1}` with `‖ṽ_j‖_∞ ≤ 1` and `|ṽ_0(w₀)| = 1`.
(Along the way `|λ| = 1`.) -/
theorem eigen_chain (hwt : ∀ j w a, ‖wt j w a‖ = 1) {P : ℕ} (hP : 0 < P)
    (hper : ∀ j w a, wt (j + P) w a = wt j w a) (lam : ℂ) (hlam : 1 ≤ ‖lam‖) (v : V → ℂ)
    (hv : v ≠ 0) (heig : matProd nxt wt 0 P *ᵥ v = lam • v) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∃ vt : ℕ → V → ℂ,
      (∀ j w, vt j w = μ⁻¹ * (transfer nxt wt j *ᵥ vt (j + 1)) w) ∧
      (∀ j w, ‖vt j w‖ ≤ 1) ∧ (∀ j, vt (j + P) = vt j) ∧ ∃ w₀, ‖vt 0 w₀‖ = 1 := by
  have hwt' : ∀ j w a, ‖wt j w a‖ ≤ 1 := fun j w a => (hwt j w a).le
  obtain ⟨w1, hw1⟩ := Function.ne_iff.1 hv
  obtain ⟨w₀, -, hw₀⟩ := exists_max_image univ (fun w => ‖v w‖) ⟨w1, mem_univ w1⟩
  have hpos : 0 < ‖v w₀‖ := lt_of_lt_of_le (norm_pos_iff.2 hw1) (hw₀ w1 (mem_univ _))
  set c : ℂ := ((‖v w₀‖ : ℝ) : ℂ)⁻¹ with hc
  set v' : V → ℂ := c • v with hv'
  have hcn : ‖c‖ = ‖v w₀‖⁻¹ := by
    rw [hc, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hv'le : ∀ w, ‖v' w‖ ≤ 1 := by
    intro w
    rw [hv', Pi.smul_apply, smul_eq_mul, norm_mul, hcn, inv_mul_le_iff₀ hpos, mul_one]
    exact hw₀ w (mem_univ _)
  have hv'0 : ‖v' w₀‖ = 1 := by
    rw [hv', Pi.smul_apply, smul_eq_mul, norm_mul, hcn, inv_mul_cancel₀ hpos.ne']
  have heig' : matProd nxt wt 0 P *ᵥ v' = lam • v' := by
    rw [hv', mulVec_smul, heig, smul_comm]
  clear_value v'
  have hlam1 : ‖lam‖ = 1 := by
    refine le_antisymm ?_ hlam
    have := matProd_contract nxt wt hwt' 1 P 0 v' hv'le w₀
    rwa [heig', Pi.smul_apply, smul_eq_mul, norm_mul, hv'0, mul_one] at this
  obtain ⟨μ, hμP⟩ := IsAlgClosed.exists_pow_nat_eq lam hP
  have hμ : ‖μ‖ = 1 := by
    have : ‖μ‖ ^ P = 1 := by rw [← norm_pow, hμP, hlam1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hP.ne').1 this
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  refine ⟨μ, hμ, fun j => μ ^ (j % P) • (matProd nxt wt (j % P) (P - j % P) *ᵥ v'),
    ?_, ?_, ?_, ⟨w₀, ?_⟩⟩
  · intro j w
    beta_reduce
    rw [transfer_mod nxt wt hper j]
    have hs : j % P < P := Nat.mod_lt _ hP
    rcases Nat.lt_or_ge (j % P + 1) P with h | h
    · have hj1 : (j + 1) % P = j % P + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
      rw [hj1]
      generalize j % P = s at h ⊢
      have key : matProd nxt wt s (P - s) = transfer nxt wt s * matProd nxt wt (s + 1) (P - (s + 1)) := by
        rw [show P - s = (P - (s + 1)) + 1 by omega]; rfl
      rw [key, ← mulVec_mulVec, mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [pow_succ]
      field_simp
    · have hjP : j % P + 1 = P := by omega
      have hj1 : (j + 1) % P = 0 := by
        rw [← Nat.mod_add_mod, hjP, Nat.mod_self]
      rw [hj1]
      generalize j % P = s at hjP ⊢
      have key : matProd nxt wt s (P - s) = transfer nxt wt s * 1 := by
        rw [show P - s = 0 + 1 by omega]; rfl
      rw [key, Matrix.mul_one, Nat.sub_zero, pow_zero, one_smul, heig', mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hμP, ← hjP, pow_succ]
      field_simp
  · intro j w
    beta_reduce
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, hμ, one_pow, one_mul]
    exact matProd_contract nxt wt hwt' 1 _ _ v' hv'le w
  · intro j; simp
  · simp only [Nat.zero_mod, pow_zero, one_smul, Nat.sub_zero]
    rw [heig', Pi.smul_apply, smul_eq_mul, norm_mul, hlam1, hv'0, one_mul]

/-- **Equality case, combined** (D12 §6, "If `ρ(M) = 1`", up to (eq:psij) exclusive): from an
eigenvalue `λ` with `|λ| ≥ 1` of `M = A_0 ⋯ A_{P-1}`, there are `μ` with `|μ| = 1` and a
`P`-periodic family `ṽ_j` of vectors with `|ṽ_j(w)| = 1` everywhere and
`wt j w a · ṽ_{j+1}(w·a) = μ ṽ_j(w)` on every edge at every level. -/
theorem equality_case (hwt : ∀ j w a, ‖wt j w a‖ = 1) {P : ℕ} (hP : 0 < P)
    (hper : ∀ j w a, wt (j + P) w a = wt j w a)
    (K : ℕ) (hreach : ∀ w w' : V, ∃ ds : List (Fin g), ds.length = K ∧ walk nxt w ds = w')
    (lam : ℂ) (hlam : 1 ≤ ‖lam‖) (v : V → ℂ) (hv : v ≠ 0)
    (heig : matProd nxt wt 0 P *ᵥ v = lam • v) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∃ vt : ℕ → V → ℂ, (∀ j w, ‖vt j w‖ = 1) ∧ (∀ j, vt (j + P) = vt j) ∧
      ∀ j w a, wt j w a * vt (j + 1) (nxt w a) = μ * vt j w := by
  obtain ⟨μ, hμ, vt, hrec, hle, hvper, w₀, h₀⟩ := eigen_chain nxt wt hwt hP hper lam hlam v hv heig
  have htop := all_top nxt wt hwt μ hμ vt hrec hle hP hvper K hreach 0 w₀ h₀
  exact ⟨μ, hμ, vt, htop, hvper, fun j w a =>
    (edge_eq nxt wt hwt μ hμ vt hrec hle j w (htop j w) a).1⟩

end Chain

end Automaton

/-! ## §D. The de Bruijn graph, the `Δ_j` argument, the criterion -/

section DeBruijn

variable {g k : ℕ} [NeZero g]

/-- The block `(a_0, …, a_{r-1}) = (w, a)` (as naturals), `r = k + 1`. -/
def blk (w : Fin k → Fin g) (a : Fin g) : Fin (k + 1) → ℕ :=
  fun i => (Fin.snoc (α := fun _ => Fin g) w a i : ℕ)

/-- The de Bruijn edge `w = (a_0, …, a_{r-2}) → w' = (a_1, …, a_{r-1})`. -/
def dbNext (w : Fin k → Fin g) (a : Fin g) : Fin k → Fin g :=
  Fin.tail (Fin.snoc (α := fun _ => Fin g) w a)

theorem ofFn_snoc (w : Fin k → Fin g) (a : Fin g) :
    List.ofFn (Fin.snoc (α := fun _ => Fin g) w a) = List.ofFn w ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

theorem walk_dbNext_apply (ds : List (Fin g)) :
    ∀ (w : Fin k → Fin g) (i : Fin k), walk dbNext w ds i =
      (List.ofFn w ++ ds)[i.val + ds.length]'(by simp) := by
  induction ds with
  | nil => intro w i; simp [walk]
  | cons a ds ih =>
    intro w i
    rw [walk, ih]
    have e : List.ofFn w ++ a :: ds =
        (Fin.snoc (α := fun _ => Fin g) w a 0) :: (List.ofFn (dbNext w a) ++ ds) := by
      rw [show List.ofFn w ++ a :: ds = (List.ofFn w ++ [a]) ++ ds by simp, ← ofFn_snoc,
        List.ofFn_succ]
      rfl
    simp only [e, List.length_cons]
    simp [show i.val + (ds.length + 1) = (i.val + ds.length) + 1 by ring]

/-- Exact-`k`-step reachability in the de Bruijn graph: the walk spelling `w'` leads from any
`w` to `w'` in exactly `k = r - 1` steps. -/
theorem walk_ofFn (w w' : Fin k → Fin g) : walk dbNext w (List.ofFn w') = w' := by
  funext i
  rw [walk_dbNext_apply]
  simp only [List.length_ofFn]
  rw [List.getElem_append_right (by simp)]
  simp

theorem walk_zero (w : Fin k → Fin g) : walk dbNext w (List.replicate k 0) = 0 := by
  funext i
  rw [walk_dbNext_apply]
  simp only [List.length_replicate]
  rw [List.getElem_append_right (by simp)]
  simp

theorem dbNext_zero : dbNext (0 : Fin k → Fin g) 0 = 0 := by
  funext i; simp [dbNext, Fin.tail, Fin.snoc]

theorem blk_zero : blk (0 : Fin k → Fin g) 0 = 0 := by
  funext i; simp [blk, Fin.snoc]

/-- `Σ w' + a_0 = Σ w + a_{r-1}` for an edge `w → w'` labelled by the block `(w, a)`. -/
theorem sum_dbNext (w : Fin k → Fin g) (a : Fin g) :
    ∑ i, ((dbNext w a i : ℕ) : ℝ) + (blk w a 0 : ℝ) = ∑ i, ((w i : ℕ) : ℝ) + ((a : ℕ) : ℝ) := by
  have h1 := Fin.sum_univ_succ (fun i => ((Fin.snoc (α := fun _ => Fin g) w a i : ℕ) : ℝ))
  have h2 := Fin.sum_univ_castSucc (fun i => ((Fin.snoc (α := fun _ => Fin g) w a i : ℕ) : ℝ))
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at h2
  simp only [dbNext, blk, Fin.tail]
  linarith

/-- The `Δ_j` argument (D12 §6, after (eq:psij)), multiplicative form: if
`wt j w a · Ψ_j(w) = Ψ_{j+1}(w·a)` on every edge, `Ψ_j(0) = 1`, `Ψ_j(w) ≠ 0`, and the weights of
the `0`-labelled edges do not depend on `j`, then `Ψ_{j+1} = Ψ_j`. -/
theorem psi_const (wt : ℕ → (Fin k → Fin g) → Fin g → ℂ) (Ψ : ℕ → (Fin k → Fin g) → ℂ)
    (hrel : ∀ j w a, wt j w a * Ψ j w = Ψ (j + 1) (dbNext w a)) (h0 : ∀ j, Ψ j 0 = 1)
    (hwt0 : ∀ j w, wt (j + 1) w 0 = wt j w 0) (hwtne : ∀ j w a, wt j w a ≠ 0) :
    ∀ j, Ψ (j + 1) = Ψ j := by
  have key : ∀ n j w, Ψ (j + 1) w * Ψ (j + n) (walk dbNext w (List.replicate n 0)) =
      Ψ j w * Ψ (j + 1 + n) (walk dbNext w (List.replicate n 0)) := by
    intro n
    induction n with
    | zero => intro j w; simp [walk]; ring
    | succ n ih =>
      intro j w
      have := ih (j + 1) (dbNext w 0)
      simp only [List.replicate_succ, walk]
      rw [← hrel (j + 1) w 0, ← hrel j w 0, hwt0] at this
      rw [show j + (n + 1) = j + 1 + n by ring, show j + 1 + (n + 1) = j + 1 + 1 + n by ring]
      have hw := hwtne j w 0
      have : wt j w 0 * (Ψ (j + 1) w * Ψ (j + 1 + n) (walk dbNext (dbNext w 0) (List.replicate n 0))) =
          wt j w 0 * (Ψ j w * Ψ (j + 1 + 1 + n) (walk dbNext (dbNext w 0) (List.replicate n 0))) := by
        linear_combination this
      exact mul_left_cancel₀ hw this
  intro j
  funext w
  have := key k j w
  rw [walk_zero, h0, h0, mul_one, mul_one] at this
  exact this

open D12 in
theorem eC_ne_zero (x : ℝ) : eC x ≠ 0 := Complex.exp_ne_zero _

open D12 in
theorem eC_sub (x y : ℝ) : eC (x - y) = eC x / eC y := by
  unfold eC; rw [← Complex.exp_sub]; congr 1; push_cast; ring

open D12 in
theorem eC_eq_iff {x y : ℝ} (h : eC x = eC y) : ∃ n : ℤ, x = y + n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : ((x : ℂ)) = (y : ℂ) + (n : ℂ) := by
    apply mul_left_cancel₀ hI; linear_combination hn
  exact_mod_cast h2

open D12 in
theorem eC_arg {z : ℂ} (hz : ‖z‖ = 1) : eC (Complex.arg z / (2 * Real.pi)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  conv_rhs => rw [← h]
  unfold eC; congr 1; push_cast; field_simp

/-- **The criterion (eq:criterion)** for `r = k + 1`, `V = {0, …, g-1}^k`: there are
`ψ : V → ℝ` with `ψ(0) = 0` (a real lift of the paper's `ψ : V → ℝ/ℤ`) and `β ∈ ℝ` with
`(g - 1) β ∈ ℤ` such that for every block `(a_0, …, a_{r-1}) = (w, a)`,
`α φ(a_0, …, a_{r-1}) ≡ ψ(a_1, …, a_{r-1}) - ψ(a_0, …, a_{r-2}) + β a_0 (mod 1)`.
(For `k = 0` the `ψ` terms vanish since `V` is a point and `ψ(0) = 0`.) -/
def Criterion (g k : ℕ) [NeZero g] (α : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) : Prop :=
  ∃ ψ : (Fin k → Fin g) → ℝ, ψ 0 = 0 ∧ ∃ β : ℝ, (∃ z : ℤ, ((g : ℝ) - 1) * β = z) ∧
    ∀ (w : Fin k → Fin g) (a : Fin g), ∃ n : ℤ,
      α * φ (blk w a) = ψ (dbNext w a) - ψ w + β * (blk w a 0 : ℝ) + n

open D12 in
/-- The weights of the reduced problem: `wt_j(w, a) = e(α φ(w, a) - γ g^j a)`; the transfer
matrices `A_j` of the paper are `transfer dbNext (wtC g α γ φ) j`. -/
noncomputable def wtC (g : ℕ) {k : ℕ} [NeZero g] (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (j : ℕ)
    (w : Fin k → Fin g) (a : Fin g) : ℂ :=
  eC (α * φ (blk w a) - γ * (g : ℝ) ^ j * ((a : ℕ) : ℝ))

open D12 in
theorem wtC_norm (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (j : ℕ) (w : Fin k → Fin g) (a : Fin g) :
    ‖wtC g α γ φ j w a‖ = 1 := by
  unfold wtC eC
  rw [show (2 * Real.pi * Complex.I * ((α * φ (blk w a) - γ * (g : ℝ) ^ j * ((a : ℕ) : ℝ) : ℝ) : ℂ))
    = ((2 * Real.pi * (α * φ (blk w a) - γ * (g : ℝ) ^ j * ((a : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

open D12 in
/-- Periodicity `A_{j+P} = A_j` when `γ (g^P - 1) ∈ ℤ` (in the paper: `q' γ ∈ ℤ`,
`P = ord_{q'}(g)`). -/
theorem wtC_periodic (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) {P : ℕ}
    (hγ : ∃ z : ℤ, γ * ((g : ℝ) ^ P - 1) = z) (j : ℕ) (w : Fin k → Fin g) (a : Fin g) :
    wtC g α γ φ (j + P) w a = wtC g α γ φ j w a := by
  obtain ⟨z, hz⟩ := hγ
  unfold wtC
  have : α * φ (blk w a) - γ * (g : ℝ) ^ (j + P) * ((a : ℕ) : ℝ) =
      (α * φ (blk w a) - γ * (g : ℝ) ^ j * ((a : ℕ) : ℝ)) + ((-(z * g ^ j * (a : ℕ)) : ℤ) : ℝ) := by
    push_cast; rw [← hz, pow_add]; ring
  rw [this, eC_add]
  have h1 : eC (((-(z * g ^ j * (a : ℕ)) : ℤ) : ℝ) ) = 1 := by
    unfold eC
    rw [Complex.exp_eq_one_iff]
    exact ⟨-(z * g ^ j * (a : ℕ)), by push_cast; ring⟩
  rw [h1, mul_one]

open D12 in
/-- **Equality case ⇒ criterion** (D12 §6, "If `ρ(M) = 1`, then (eq:criterion) holds"): if
`M = A_0 ⋯ A_{P-1}` (with the de Bruijn weights `e(αφ(w,a) - γ g^j a)`, `γ(g^P - 1) ∈ ℤ`) has an
eigenvalue of modulus `≥ 1`, then the criterion holds, with `β = γ`; in particular
`(g - 1) γ ∈ ℤ`. Covers `r = 1` (`k = 0`) too. -/
theorem criterion_of_eigen (hg : 2 ≤ g) (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ) (hφ : φ 0 = 0)
    {P : ℕ} (hP : 0 < P) (hγ : ∃ z : ℤ, γ * ((g : ℝ) ^ P - 1) = z) (lam : ℂ) (hlam : 1 ≤ ‖lam‖)
    (v : (Fin k → Fin g) → ℂ) (hv : v ≠ 0)
    (heig : matProd dbNext (wtC g α γ φ) 0 P *ᵥ v = lam • v) : Criterion g k α φ := by
  set wt := wtC g α γ φ with hwtdef
  obtain ⟨μ, hμ, vt, htop, -, hedge⟩ := equality_case dbNext wt (wtC_norm α γ φ) hP
    (wtC_periodic α γ φ hγ) k (fun w w' => ⟨List.ofFn w', by simp, walk_ofFn w w'⟩)
    lam hlam v hv heig
  have hvt0 : ∀ j w, vt j w ≠ 0 := fun j w h => by have := htop j w; rw [h] at this; simp at this
  have hwt00 : ∀ j, wt j 0 0 = 1 := by
    intro j; simp [hwtdef, wtC, blk_zero, hφ, eC]
  set Ψ : ℕ → (Fin k → Fin g) → ℂ := fun j w => vt j 0 / vt j w with hΨ
  have hrel : ∀ j w a, wt j w a * Ψ j w = Ψ (j + 1) (dbNext w a) := by
    intro j w a
    have e1 := hedge j w a
    have e0 := hedge j 0 0
    rw [hwt00, dbNext_zero, one_mul] at e0
    simp only [hΨ]
    rw [e0]
    have := hvt0 j w; have := hvt0 (j + 1) (dbNext w a)
    field_simp
    linear_combination (vt j 0) * e1
  have h0 : ∀ j, Ψ j 0 = 1 := fun j => div_self (hvt0 j 0)
  have hwt0 : ∀ j w, wt (j + 1) w 0 = wt j w 0 := by intro j w; simp [hwtdef, wtC]
  have hwtne : ∀ j w a, wt j w a ≠ 0 := fun j w a => eC_ne_zero _
  have hconst := psi_const wt Ψ hrel h0 hwt0 hwtne
  have hall : ∀ j, Ψ j = Ψ 0 := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [hconst, ih]
  have hΨn : ∀ w, ‖Ψ 0 w‖ = 1 := by
    intro w; simp only [hΨ]; rw [norm_div, htop, htop, div_one]
  -- `(g - 1) γ ∈ ℤ` from the edge `0 → dbNext 0 1` at levels `0` and `1`
  have hβ : ∃ z : ℤ, ((g : ℝ) - 1) * γ = z := by
    set a1 : Fin g := ⟨1, by omega⟩
    have r1 := hrel 1 0 a1
    have r0 := hrel 0 0 a1
    rw [hall 1, hall (0 + 1 + 1), h0, mul_one] at r1
    rw [hall (0 + 1), h0, mul_one] at r0
    have heq : wt 1 0 a1 = wt 0 0 a1 := r1.trans r0.symm
    simp only [hwtdef, wtC] at heq
    obtain ⟨n, hn⟩ := eC_eq_iff heq
    refine ⟨-n, ?_⟩
    simp [a1] at hn
    push_cast; linarith
  -- additive form
  set θ : (Fin k → Fin g) → ℝ := fun w => Complex.arg (Ψ 0 w) / (2 * Real.pi) with hθ
  have heθ : ∀ w, eC (θ w) = Ψ 0 w := fun w => eC_arg (hΨn w)
  refine ⟨fun w => θ w - θ 0 + γ * ∑ i, ((w i : ℕ) : ℝ), by simp, γ, hβ, fun w a => ?_⟩
  have r := hrel 0 w a
  rw [hall (0 + 1), ← heθ, ← heθ] at r
  simp only [hwtdef, wtC] at r
  rw [← eC_add] at r
  obtain ⟨n, hn⟩ := eC_eq_iff r
  refine ⟨n, ?_⟩
  have hs := sum_dbNext w a
  simp only [pow_zero, mul_one] at hn
  linear_combination hn - γ * hs

end DeBruijn

/-! ## §E. The theorem for the reduced sums `F_w(m)` -/

section Main

variable {g k : ℕ} [NeZero g]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- An element of the spectrum of a square complex matrix is an eigenvalue. -/
theorem exists_eigvec_of_mem_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (z : ℂ) (hz : z ∈ spectrum ℂ M) :
    ∃ v : V → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  refine ⟨v, hv, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMv
  exact hMv.symm

/-- **D12 §6: the criterion fails ⇒ `ρ(M) < 1`** (contrapositive of "If `ρ(M) = 1`, then
(eq:criterion) holds", using `ρ(M) ≤ ‖M‖_∞ ≤ 1`). -/
theorem spectralRadius_lt_one (hg : 2 ≤ g) (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ)
    (hφ : φ 0 = 0) {P : ℕ} (hP : 0 < P) (hγ : ∃ z : ℤ, γ * ((g : ℝ) ^ P - 1) = z)
    (hcrit : ¬ Criterion g k α φ) :
    spectralRadius ℂ (matProd dbNext (wtC g α γ φ) 0 P) < 1 := by
  by_contra h
  rw [not_lt] at h
  obtain ⟨z, hz, hzr⟩ := spectrum.exists_eNorm_eq_spectralRadius
    (matProd dbNext (wtC g α γ φ) 0 P)
  have h1 : 1 ≤ ‖z‖ := by
    rw [← hzr, eNorm_eq_nnNorm] at h
    have : (1 : NNReal) ≤ ‖z‖₊ := by exact_mod_cast h
    exact_mod_cast this
  obtain ⟨v, hv, hMv⟩ := exists_eigvec_of_mem_spectrum _ z hz
  exact hcrit (criterion_of_eigen hg α γ φ hφ hP hγ z h1 v hv hMv)

/-- **Theorem `thm:criterion`, analytic direction, for the reduced sums** (D12 §6): let
`F_w(m)` be the run product of the weights `e(αφ(w_j, ε_j(m)) - γ g^j ε_j(m))` along the
de Bruijn walk from `w` (truncated at any `T` levels), with `γ (g^P - 1) ∈ ℤ`, `P ≥ 1`. If the
criterion (eq:criterion) fails, there are `ρ₁ ∈ (0,1)` and `C ≥ 0` such that for all `w`, all
`N ≤ T` and all `L < g^N`,
`|∑_{m<L} F_w(m)| ≤ (g - 1) ∑_{ℓ<N} g^ℓ C ρ₁^{⌊ℓ/P⌋}`.
Combined with `geom_bound` below this is `≪ L^{1-δ}` with `δ = -log ρ₁/(P log g)`.
NOT covered here: the reduction of `∑_{n<N} e(αΦ_r(n) - cn/q)` to the `F_w` (the splitting
`n = n_1 + S m`; see the report). -/
theorem saving_of_not_criterion (hg : 2 ≤ g) (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ)
    (hφ : φ 0 = 0) {P : ℕ} (hP : 0 < P) (hγ : ∃ z : ℤ, γ * ((g : ℝ) ^ P - 1) = z)
    (hcrit : ¬ Criterion g k α φ) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (w : Fin k → Fin g) (T N L : ℕ), N ≤ T → L < g ^ N →
        ‖∑ m ∈ range L, runProd dbNext (wtC g α γ φ) T 0 w m‖ ≤
          ((g : ℝ) - 1) * ∑ ℓ ∈ range N, (g : ℝ) ^ ℓ * (C * ρ₁ ^ (ℓ / P)) := by
  obtain ⟨ρ₁, hρ0, hρ1, C, hC, hpow⟩ :=
    gelfand_bound _ (spectralRadius_lt_one hg α γ φ hφ hP hγ hcrit)
  exact ⟨ρ₁, hρ0, hρ1, C, hC, fun w T N L hNT hL =>
    partial_sum_bound dbNext (wtC g α γ φ) (fun j w a => (wtC_norm α γ φ j w a).le)
      (wtC_periodic α γ φ hγ) C ρ₁ hpow w T N L hNT hL⟩

/-- The final conversion (D12 §6, end of "If `ρ(M) < 1`"): if `g^{-P/2} ≤ ρ₁ < 1` and
`δ := -log ρ₁/(P log g)`, then `0 < δ ≤ 1/2` and
`(g-1) ∑_{ℓ ≤ log_g L} g^ℓ C ρ₁^{⌊ℓ/P⌋} ≤ C' L^{1-δ}` for all `L ≥ 1`. -/
theorem geom_bound {g P : ℕ} (hg : 2 ≤ g) (hP : 0 < P) {C ρ₁ : ℝ} (hC : 0 ≤ C)
    (hρ0 : 0 < ρ₁) (hρ1 : ρ₁ < 1) (hρg : (g : ℝ) ^ (-(P : ℝ) / 2) ≤ ρ₁) :
    let δ := -Real.log ρ₁ / (P * Real.log g)
    0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C' : ℝ, ∀ L : ℕ, 1 ≤ L →
      ((g : ℝ) - 1) * ∑ ℓ ∈ range (Nat.log g L + 1), (g : ℝ) ^ ℓ * (C * ρ₁ ^ (ℓ / P)) ≤
        C' * (L : ℝ) ^ (1 - δ) := by
  intro δ
  have hg1 : (1 : ℝ) < g := by exact_mod_cast (by omega : 1 < g)
  have hg0 : (0 : ℝ) < g := by linarith
  have hlg : 0 < Real.log g := Real.log_pos hg1
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hlr : Real.log ρ₁ < 0 := Real.log_neg hρ0 hρ1
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hlow : -(P : ℝ) / 2 * Real.log g ≤ Real.log ρ₁ := by
    have := Real.log_le_log (by positivity) hρg
    rwa [Real.log_rpow hg0] at this
  have hδ1 : δ ≤ 1 / 2 := by
    show -Real.log ρ₁ / (P * Real.log g) ≤ 1 / 2
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨hδ0, hδ1, ?_⟩
  -- `ρ₁ = g^{-Pδ}`
  have hρeq : ρ₁ = (g : ℝ) ^ (-(P : ℝ) * δ) := by
    rw [Real.rpow_def_of_pos hg0]
    have : Real.log g * (-(P : ℝ) * δ) = Real.log ρ₁ := by
      show Real.log g * (-(P : ℝ) * (-Real.log ρ₁ / (P * Real.log g))) = Real.log ρ₁
      field_simp
    rw [this, Real.exp_log hρ0]
  set θ : ℝ := (g : ℝ) ^ (1 - δ) with hθ
  have hθ1 : 1 < θ := Real.one_lt_rpow hg1 (by linarith)
  -- termwise bound
  have hterm : ∀ ℓ : ℕ, (g : ℝ) ^ ℓ * ρ₁ ^ (ℓ / P) ≤ (g : ℝ) ^ ((P : ℝ) * δ) * θ ^ ℓ := by
    intro ℓ
    have hm : (ℓ : ℝ) - P ≤ (P : ℝ) * ((ℓ / P : ℕ) : ℝ) := by
      have h1 := Nat.div_add_mod ℓ P
      have h2 := Nat.mod_lt ℓ hP
      have : (ℓ : ℝ) = P * ((ℓ / P : ℕ) : ℝ) + ((ℓ % P : ℕ) : ℝ) := by exact_mod_cast h1.symm
      have : ((ℓ % P : ℕ) : ℝ) ≤ P := by exact_mod_cast h2.le
      linarith
    rw [hρeq, ← Real.rpow_natCast ((g : ℝ) ^ _), ← Real.rpow_mul hg0.le, hθ,
      ← Real.rpow_natCast ((g : ℝ) ^ (1 - δ)), ← Real.rpow_mul hg0.le,
      ← Real.rpow_natCast (g : ℝ) ℓ, ← Real.rpow_add hg0, ← Real.rpow_add hg0]
    apply Real.rpow_le_rpow_of_exponent_le hg1.le
    nlinarith
  refine ⟨((g : ℝ) - 1) * (C * (g : ℝ) ^ ((P : ℝ) * δ) * ((g : ℝ) ^ (1 - δ) / (θ - 1))),
    fun L hL => ?_⟩
  set N := Nat.log g L + 1 with hN
  have hsum : ∑ ℓ ∈ range N, (g : ℝ) ^ ℓ * (C * ρ₁ ^ (ℓ / P)) ≤
      C * (g : ℝ) ^ ((P : ℝ) * δ) * (θ ^ N / (θ - 1)) := by
    calc _ = C * ∑ ℓ ∈ range N, (g : ℝ) ^ ℓ * ρ₁ ^ (ℓ / P) := by
            rw [mul_sum]; refine sum_congr rfl (fun ℓ _ => by ring)
      _ ≤ C * ∑ ℓ ∈ range N, (g : ℝ) ^ ((P : ℝ) * δ) * θ ^ ℓ :=
            mul_le_mul_of_nonneg_left (sum_le_sum (fun ℓ _ => hterm ℓ)) hC
      _ = C * (g : ℝ) ^ ((P : ℝ) * δ) * ((θ ^ N - 1) / (θ - 1)) := by
            rw [← mul_sum, geom_sum_eq hθ1.ne']; ring
      _ ≤ C * (g : ℝ) ^ ((P : ℝ) * δ) * (θ ^ N / (θ - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hgN : (g : ℝ) ^ N ≤ g * L := by
    have := Nat.pow_log_le_self g (by omega : L ≠ 0)
    rw [hN, pow_succ, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left g this
  have hθN : θ ^ N ≤ (g : ℝ) ^ (1 - δ) * (L : ℝ) ^ (1 - δ) := by
    rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le, mul_comm (1 - δ),
      Real.rpow_mul hg0.le, Real.rpow_natCast, ← Real.mul_rpow hg0.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hgN (by linarith)
  have hθ' : 0 < θ - 1 := by linarith
  calc _ ≤ ((g : ℝ) - 1) * (C * (g : ℝ) ^ ((P : ℝ) * δ) * (θ ^ N / (θ - 1))) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ ≤ ((g : ℝ) - 1) * (C * (g : ℝ) ^ ((P : ℝ) * δ) *
          ((g : ℝ) ^ (1 - δ) * (L : ℝ) ^ (1 - δ) / (θ - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hθN hθ'.le
    _ = _ := by ring

/-- **Theorem `thm:criterion`, power saving for the reduced sums** (D12 §6): if (eq:criterion)
fails then there are `δ ∈ (0, 1/2]` and `C'` with `|∑_{m<L} F_w(m)| ≤ C' L^{1-δ}` for all start
states `w`, all `L ≥ 1` and every truncation `T > log_g L` of the run product `F_w`. Here
`F_w(m) = ∏_j e(αφ(w_j, ε_j(m)) - γ g^j ε_j(m))` along the de Bruijn walk, with `γ(g^P-1) ∈ ℤ`.
The paper's `ρ₁` is `max(ρ₁, g^{-P/2})` with `ρ₁` from Gelfand's formula. -/
theorem power_saving_of_not_criterion (hg : 2 ≤ g) (α γ : ℝ) (φ : (Fin (k + 1) → ℕ) → ℤ)
    (hφ : φ 0 = 0) {P : ℕ} (hP : 0 < P) (hγ : ∃ z : ℤ, γ * ((g : ℝ) ^ P - 1) = z)
    (hcrit : ¬ Criterion g k α φ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C' : ℝ, ∀ (w : Fin k → Fin g) (T L : ℕ), 1 ≤ L →
      Nat.log g L + 1 ≤ T →
        ‖∑ m ∈ range L, runProd dbNext (wtC g α γ φ) T 0 w m‖ ≤ C' * (L : ℝ) ^ (1 - δ) := by
  obtain ⟨ρ₀, hρ0, hρ1, C, hC, hpow⟩ :=
    gelfand_bound _ (spectralRadius_lt_one hg α γ φ hφ hP hγ hcrit)
  have hg1 : (1 : ℝ) < g := by exact_mod_cast (by omega : 1 < g)
  have hgP : (g : ℝ) ^ (-(P : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hg1 (by
      have : (0 : ℝ) < P := by exact_mod_cast hP
      linarith)
  set ρ₁ := max ρ₀ ((g : ℝ) ^ (-(P : ℝ) / 2))
  have hpow' : ∀ k : ℕ, ‖matProd dbNext (wtC g α γ φ) 0 P ^ k‖ ≤ C * ρ₁ ^ k := fun k =>
    (hpow k).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ0.le (le_max_left _ _) k) hC)
  obtain ⟨hδ0, hδ1, C', hC'⟩ := geom_bound hg hP hC (lt_of_lt_of_le hρ0 (le_max_left _ _))
    (max_lt hρ1 hgP) (le_max_right _ _)
  refine ⟨_, hδ0, hδ1, C', fun w T L hL hT => ?_⟩
  have h1 := partial_sum_bound dbNext (wtC g α γ φ) (fun j w a => (wtC_norm α γ φ j w a).le)
    (wtC_periodic α γ φ hγ) C ρ₁ hpow' w T (Nat.log g L + 1) L hT
    (Nat.lt_pow_succ_log_self (by omega) L)
  exact h1.trans (hC' L hL)

end Main

/-! ## Remark `rem:criterion` (2) and (4) -/

section Remark

variable {g k : ℕ} [NeZero g]

/-- **Remark `rem:criterion`(2)**: the set of `α` for which (eq:criterion) holds is closed under
addition ("add the `ψ`'s and the `β`'s"). -/
theorem criterion_add {α₁ α₂ : ℝ} {φ : (Fin (k + 1) → ℕ) → ℤ} (h₁ : Criterion g k α₁ φ)
    (h₂ : Criterion g k α₂ φ) : Criterion g k (α₁ + α₂) φ := by
  obtain ⟨ψ₁, hψ₁, β₁, ⟨z₁, hz₁⟩, h₁⟩ := h₁
  obtain ⟨ψ₂, hψ₂, β₂, ⟨z₂, hz₂⟩, h₂⟩ := h₂
  refine ⟨ψ₁ + ψ₂, by simp [hψ₁, hψ₂], β₁ + β₂, ⟨z₁ + z₂, by push_cast; linarith⟩,
    fun w a => ?_⟩
  obtain ⟨n₁, hn₁⟩ := h₁ w a
  obtain ⟨n₂, hn₂⟩ := h₂ w a
  exact ⟨n₁ + n₂, by simp only [Pi.add_apply]; push_cast; linarith⟩

/-- Remark (2): closed under negation. -/
theorem criterion_neg {α : ℝ} {φ : (Fin (k + 1) → ℕ) → ℤ} (h : Criterion g k α φ) :
    Criterion g k (-α) φ := by
  obtain ⟨ψ, hψ, β, ⟨z, hz⟩, h⟩ := h
  refine ⟨-ψ, by simp [hψ], -β, ⟨-z, by push_cast; linarith⟩, fun w a => ?_⟩
  obtain ⟨n, hn⟩ := h w a
  exact ⟨-n, by simp only [Pi.neg_apply]; push_cast; linarith⟩

/-- Remark (2): holds for integer `α` (so it depends on `α` only modulo `1`; for `α = t/b` the
admissible `t` form a subgroup of `ℤ/bℤ`). -/
theorem criterion_int (m : ℤ) (φ : (Fin (k + 1) → ℕ) → ℤ) : Criterion g k (m : ℝ) φ :=
  ⟨0, rfl, 0, ⟨0, by simp⟩, fun w a => ⟨m * φ (blk w a), by simp⟩⟩

/-- The loop at a constant vertex `(c, …, c)`: (eq:criterion) forces
`α φ(c, …, c) ≡ β c (mod 1)`. -/
theorem criterion_loop {α : ℝ} {φ : (Fin (k + 1) → ℕ) → ℤ} (ψ : (Fin k → Fin g) → ℝ) (β : ℝ)
    (h : ∀ (w : Fin k → Fin g) (a : Fin g), ∃ n : ℤ,
      α * φ (blk w a) = ψ (dbNext w a) - ψ w + β * (blk w a 0 : ℝ) + n) (c : Fin g) :
    ∃ n : ℤ, α * φ (fun _ => (c : ℕ)) = β * (c : ℕ) + n := by
  obtain ⟨n, hn⟩ := h (fun _ => c) c
  have h1 : dbNext (fun _ : Fin k => c) c = fun _ => c := by
    funext i; simp only [dbNext, Fin.tail]
    rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hj⟩ | hj
    · rw [hj, Fin.snoc_castSucc]
    · rw [hj, Fin.snoc_last]
  have h2 : blk (fun _ : Fin k => c) c = fun _ => (c : ℕ) := by
    funext i; simp only [blk]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hj
    · rw [hj, Fin.snoc_castSucc]
    · rw [hj, Fin.snoc_last]
  rw [h1, h2, sub_self, zero_add] at hn
  exact ⟨n, hn⟩

/-- **Remark `rem:criterion`(4)**: `φ(a, a') = a a'` in base `3` with `α = 1/3` does not
satisfy (eq:criterion) (the loop at `(1)` has weight `1/3 - β ∉ ℤ` for `β ∈ {0, 1/2}`); hence,
by Theorem `thm:criterion`, `e(Φ_2/3)` does not correlate with periodic sequences. -/
theorem rem4_not_criterion :
    ¬ Criterion 3 1 (1 / 3) (fun x => (x 0 : ℤ) * (x 1 : ℤ)) := by
  rintro ⟨ψ, -, β, ⟨z, hz⟩, h⟩
  obtain ⟨n, hn⟩ := criterion_loop (α := 1 / 3) (φ := fun x => (x 0 : ℤ) * (x 1 : ℤ)) ψ β h (1 : Fin 3)
  norm_num at hn hz
  have : (2 : ℝ) = 3 * (z + 2 * n) := by linarith
  have h' : (2 : ℤ) = 3 * (z + 2 * n) := by exact_mod_cast this
  omega

end Remark

end D12Crit
end DigitSums

#print axioms DigitSums.D12Crit.blocksum
#print axioms DigitSums.D12Crit.sum_range_le_blocks
#print axioms DigitSums.D12Crit.gelfand_bound
#print axioms DigitSums.D12Crit.block_bound
#print axioms DigitSums.D12Crit.partial_sum_bound
#print axioms DigitSums.D12Crit.avg_eq
#print axioms DigitSums.D12Crit.all_top
#print axioms DigitSums.D12Crit.eigen_chain
#print axioms DigitSums.D12Crit.equality_case
#print axioms DigitSums.D12Crit.walk_ofFn
#print axioms DigitSums.D12Crit.psi_const
#print axioms DigitSums.D12Crit.criterion_of_eigen
#print axioms DigitSums.D12Crit.spectralRadius_lt_one
#print axioms DigitSums.D12Crit.saving_of_not_criterion
#print axioms DigitSums.D12Crit.geom_bound
#print axioms DigitSums.D12Crit.power_saving_of_not_criterion
#print axioms DigitSums.D12Crit.criterion_add
#print axioms DigitSums.D12Crit.criterion_neg
#print axioms DigitSums.D12Crit.criterion_int
#print axioms DigitSums.D12Crit.rem4_not_criterion
