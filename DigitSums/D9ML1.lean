import DigitSums.D9Combinatorics
import DigitSums.D9Contraction
import DigitSums.D9Finish5
import DigitSums.D9PairingWired

/-!
# D9 Section `sec:ml1-contraction` (ML-1: Carry-Transfer Contraction in Base `g`)

Formalizes all five numbered statements of `D9` Section `sec:ml1-contraction` (`V1` master lemma
ML-1, `notes/round4-2026-11-25/papers-staging/D9-carries/carries_every_base.tex`, lines 2881–3025)
by wrapping and citing the already-formalized theorems in `D9Combinatorics`, `D9Contraction`,
`D9Finish5`, and `D9PairingWired`, with zero `sorry`, zero axioms, and zero `native_decide`:

1. `ml1_lem_chain` (`ml1-lem:chain`): carry/borrow chain, digit bounds, `u ≤ n ↔ c_L = 0`,
   addition-carry identity `c_{j+1} = (u_j + v_j + c_j) / g`, and `s_g(u) - s_g(n - u) = ∑ (u_j - v_j)`.
2. `ml1_lem_phi` (`ml1-lem:phi`): `|φ_g(θ)| ≤ exp(-4 θ² / g)` for `g ≥ 2`, `|θ| ≤ 1/2`.
3. `ml1_lem_pairing_i`, `ml1_lem_pairing_ii`, and `ml1_lem_pairing_coset` (`ml1-lem:pairing`):
   universal 5-digit pairing (parts (i) and (ii)) and coset exponential-sum bounds for both
   all `K` blocks and `K_int` interior/above-`Q` blocks.
4. `ml1_lem_2step` (`ml1-lem:2step`): universal 2-step interior-digit Fourier contraction
   `‖M(b₁, z ω) M(b₂, z^g ω)‖_∞ ≤ 1 - 1 / (16 π² g⁷)`.
5. `ml1_lem_3step_add_matrix` and `ml1_lem_3step_add_Hbot` (`ml1-lem:3step-add`):
   3-step matrix contraction `‖M(b₁, z) M(b₂, z^g) M(b₃, z^{g²})‖_∞ ≤ 1 - 1 / (16 π² g⁹)` and
   exponential-sum contraction for `H_bot(w) e(θ w)` over `(ℤ/g^t ℤ)^×`.
-/

namespace DigitSums.D9ML1

open Finset
open DigitSums.D9Combinatorics
open DigitSums.D9Contraction
open DigitSums.D9Finish5
open DigitSums.D9PairingWired

/-! ## 1. Lemma `ml1-lem:chain` -/

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:chain` (whole statement).**
Wraps `D9Combinatorics.bgr_chain_spec` and adds the explicit addition-carry identity
`c_{j+1} = (u_j + v_j + c_j) / g`. -/
theorem ml1_lem_chain {g L n u : ℕ} (hg : 2 ≤ g) (hn : n < g ^ L) (hu : u < g ^ L) :
    (∀ j, borrowDigit g n u j < g) ∧
    (u + ∑ j ∈ range L, borrowDigit g n u j * g ^ j = n + borrowChain g n u L * g ^ L) ∧
    (u ≤ n ↔ borrowChain g n u L = 0) ∧
    (u ≤ n →
      (∀ j < L, dig g (n - u) j = borrowDigit g n u j) ∧
      (∀ j < L, borrowChain g n u (j + 1) =
        (dig g u j + borrowDigit g n u j + borrowChain g n u j) / g) ∧
      (digSum g L u : ℤ) - (digSum g L (n - u) : ℤ) =
        ∑ j ∈ range L, ((dig g u j : ℤ) - (borrowDigit g n u j : ℤ))) := by
  obtain ⟨hv, hsum, hiff, hle⟩ := bgr_chain_spec hg hn hu
  refine ⟨hv, hsum, hiff, fun hun => ?_⟩
  obtain ⟨hdig, hdiff⟩ := hle hun
  refine ⟨hdig, fun j _ => ?_, hdiff⟩
  have hstep := borrowDigit_step hg n u j
  have hnj : dig g n j < g := Nat.mod_lt _ (by omega)
  have hdiv : (dig g n j + g * borrowChain g n u (j + 1)) / g = borrowChain g n u (j + 1) := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hnj, zero_add]
  rw [hstep, hdiv]

/-! ## 2. Lemma `ml1-lem:phi` -/

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:phi` (whole statement).**
Directly cites `D9Contraction.phi_g_bound`. -/
theorem ml1_lem_phi {g : ℕ} (hg : 2 ≤ g) {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    ‖phi_g g θ‖ ≤ Real.exp (-4 * θ ^ 2 / (g : ℝ)) :=
  phi_g_bound hg hθ

/-! ## 3. Lemma `ml1-lem:pairing` -/

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:pairing`(i) (universal 5-digit pairing).**
Directly cites `D9Finish5.pairing_i`. -/
theorem ml1_lem_pairing_i {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4) :
    PairConcl g NI k c d ((g : ℤ) - 1) ∨ PairConcl g NI k c d (2 * ((g : ℤ) - 1)) :=
  pairing_i hg hNI hk c d hc hd

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:pairing`(ii) (interior digit pair).**
Directly cites `D9Finish5.pairing_ii`. -/
theorem ml1_lem_pairing_ii {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
    (h2 : 1 ≤ n2 g NI ∧ n2 g NI ≤ g - 2) (h3 : 1 ≤ n3 g NI ∧ n3 g NI ≤ g - 2) :
    PairConcl g NI k c d ((g : ℤ) - 1) :=
  pairing_ii hg hNI hk c d hc hd h2 h3

/-- Interior-or-above-`Q` block predicate from `ml1-lem:pairing`:
either `I_ℓ ⊂ [Q, λ)` (i.e. `Q ≤ j`), or `(N_{j+2}, N_{j+3}) ∈ {1, …, g-2}²`. -/
def IsIntBlock (g N Q j : ℕ) : Prop :=
  Q ≤ j ∨
    (1 ≤ n2 g (N / g ^ j % g ^ 5) ∧ n2 g (N / g ^ j % g ^ 5) ≤ g - 2 ∧
     1 ≤ n3 g (N / g ^ j % g ^ 5) ∧ n3 g (N / g ^ j % g ^ 5) ≤ g - 2)

instance (g N Q j : ℕ) : Decidable (IsIntBlock g N Q j) := by
  unfold IsIntBlock; infer_instance

private lemma isGoodBlock_of_isIntBlock {g N Q j : ℕ} (hg : 3 ≤ g)
    (h : IsIntBlock g N Q j) : IsGoodBlock g N Q j := by
  rcases h with hQ | ⟨h2l, h2u, h3l, h3u⟩
  · exact Or.inl hQ
  · exact Or.inr ⟨by omega, by omega⟩

private lemma filter_length_le_of_imp {α : Type*} (p q : α → Bool)
    (hpq : ∀ a, p a = true → q a = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => le_rfl
  | a :: rest => by
    have ih := filter_length_le_of_imp p q hpq rest
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a
      · exact ih
      · simp; omega
    · rw [hpq a hp]; simp; omega

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:pairing` (coset consequence, both bounds).**
Derives both the universal `K`-block bound and the `K_int` interior/above-`Q` bound directly from
`D9PairingWired.lem_bgr_pairing_coset`. -/
theorem ml1_lem_pairing_coset {g k lam Q N σ₀ y₀ : ℕ} (hg : 3 ≤ g) (hk : k = 1 ∨ k = 2)
    (hy₀ : y₀ < g ^ σ₀) (α : ℝ) (js : List ℕ) (h : Finset (Fin k) → ℕ)
    (hvalid : ValidBlocks σ₀ lam Q js)
    (hshifts : ShiftsMatchBlocks g k σ₀ (fun ε => h ε / g ^ σ₀) js)
    (hQσ : Q = 0 ∨ σ₀ ≤ Q) :
    ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k lam (min lam Q) N h (fun _ => 0) (fun _ => 0) (y₀ + g ^ σ₀ * x) : ℝ))‖ ≤
      (1 - (1 / ((g ^ 5 : ℕ) : ℝ)) * (distInt (2 * ((g : ℝ) - 1) * α)) ^ 2) ^ js.length ∧
    ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k lam (min lam Q) N h (fun _ => 0) (fun _ => 0) (y₀ + g ^ σ₀ * x) : ℝ))‖ ≤
      (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
        (js.filter (fun j => decide (IsIntBlock g N Q j))).length := by
  obtain ⟨h1, h2⟩ := lem_bgr_pairing_coset hg hk hy₀ α js h hvalid hshifts hQσ
  refine ⟨h1, le_trans h2 ?_⟩
  have hlen :
      (js.filter (fun j => decide (IsIntBlock g N Q j))).length ≤
        (js.filter (fun j => decide (IsGoodBlock g N Q j))).length :=
    filter_length_le_of_imp _ _ (fun j hj => by
      simp only [decide_eq_true_eq] at hj ⊢
      exact isGoodBlock_of_isIntBlock hg hj) js
  have hcos_le : |Real.cos (Real.pi * ((g : ℝ) - 1) * α)| ≤ 1 := Real.abs_cos_le_one _
  have hcos_nn : 0 ≤ |Real.cos (Real.pi * ((g : ℝ) - 1) * α)| := abs_nonneg _
  have hg5 : (2 : ℝ) ≤ ((g ^ 5 : ℕ) : ℝ) := by
    have : 2 ≤ g ^ 5 := by
      calc 2 ≤ 3 := by omega
        _ ≤ g := hg
        _ = g ^ 1 := (pow_one g).symm
        _ ≤ g ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hbase_nn :
      0 ≤ 1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|) := by
    have hdiv : 2 / ((g ^ 5 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hg5
    nlinarith
  have hbase_le :
      1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|) ≤ 1 := by
    have hdiv_nn : 0 ≤ 2 / ((g ^ 5 : ℕ) : ℝ) := by positivity
    nlinarith
  exact pow_le_pow_of_le_one hbase_nn hbase_le hlen

/-! ## 4. Lemma `ml1-lem:2step` -/

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:2step` (whole statement).**
Directly cites `D9Contraction.two_step_interior_contraction`. -/
theorem ml1_lem_2step {g b1 b2 k : ℕ} (hg : 3 ≤ g)
    (h1lo : 1 ≤ b1) (h1hi : b1 + 2 ≤ g) (h2lo : 1 ≤ b2) (h2hi : b2 + 2 ≤ g) (θ : ℝ) :
    let z := ee θ
    let ω := ee ((2 * (k : ℝ) + 1) / ((g : ℝ) - 1))
    infNorm (matM g b1 (z * ω) * matM g b2 (z ^ g * ω)) ≤
      1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 7) :=
  two_step_interior_contraction hg h1lo h1hi h2lo h2hi θ

/-! ## 5. Lemma `ml1-lem:3step-add` -/

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:3step-add` (first claim: 3-step matrix contraction).**
Directly cites `D9Contraction.three_step_add_contraction`. -/
theorem ml1_lem_3step_add_matrix {g b1 b2 b3 : ℕ} (hg : 3 ≤ g)
    (h1 : b1 < g) (h2 : b2 < g) (h3 : b3 < g)
    (hnf : ¬ (b1 = 0 ∧ b2 = 0) ∧ ¬ (b1 = g - 1 ∧ b2 = g - 1)) (θ : ℝ) :
    let z := ee θ
    infNorm (matM g b1 z * matM g b2 (z ^ g) * matM g b3 (z ^ (g ^ 2))) ≤
      1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9) :=
  three_step_add_contraction hg h1 h2 h3 hnf θ

/-- **Paper: D9 Section `sec:ml1-contraction`, Lemma `ml1-lem:3step-add` (second claim: `H_bot` exponential sum).**
Directly cites `D9PairingWired.lem_bgr_3step_add_Hbot`. -/
theorem ml1_lem_3step_add_Hbot {g t n : ℕ} (hg : 3 ≤ g) (ht : 4 ≤ t) (θ : ℝ) :
    ‖(1 / ((unitGroup g t).card : ℂ)) *
        ∑ w ∈ unitGroup g t, (Hbot g n t w : ℂ) * ee (θ * (w : ℝ))‖ ≤
      (1 - 1 / (16 * Real.pi ^ 2 * (g : ℝ) ^ 9)) ^
        ((countNonFlat g (digit g n) 1 (t - 2) - 1) / 3) :=
  lem_bgr_3step_add_Hbot hg ht θ

/-! ## Axiom audit -/

#print axioms ml1_lem_chain
#print axioms ml1_lem_phi
#print axioms ml1_lem_pairing_i
#print axioms ml1_lem_pairing_ii
#print axioms ml1_lem_pairing_coset
#print axioms ml1_lem_2step
#print axioms ml1_lem_3step_add_matrix
#print axioms ml1_lem_3step_add_Hbot

end DigitSums.D9ML1
