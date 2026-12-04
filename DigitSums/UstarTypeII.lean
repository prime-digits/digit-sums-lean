import DigitSums.UstarTypeIIa
import DigitSums.UstarTypeIIb

/-!
# Theorem U* (MU26), package U9: the end of the type II estimate (blueprint W42–W43)

Source: the note `paper3-uniform/note/sections/P4c.tex`, §`P4c:assembly` ("The end of the proof
of Proposition 2: (86)–(90)"), items (I1)–(I3), (E1)–(E5), (86*), (90*), (K86); the statement
of Proposition `P4a:prop2` ((47*)). Only `q = 2`.

Inputs (imported, not edited):
* (I1) `UstarTypeIIa.propA_num` (Proposition `P4a:propA`, `K_A ≤ 1060`, `K_B = 12160`);
* (I2)+(I3) `UstarTypeIIb.P4b_main_IIa` (Lemma `P4b:main`(e),(f), i.e. (84) with `K₈₄ = 3480`
  and (85), for P4a's `S₄`), fed with the same Vaaler pair (`UstarTypeIIa.exists_VPair`);
* `UstarTypeIIa.rem_choice_gamma` (Remark `P4a:rem-choice`, with `ρ' = ⌊γ(2ρ)/10⌋₊`, (87*)).

Main results:
* `triv_bound`, `range_trivial`, `rangeA`, `rangeB`: (E1)(A) and (E1)(B);
* `rangeC_fourth`: (E2)–(E5), i.e. (86*) and (90*) in range (C): `|S_II|⁴ ≤ K₈₆ C²(μ+ν)³ 2^{4μ+4ν-γ(2ρ)/5}`;
* `K86`, `K86_lt`: `K₈₆ = 1060 + 4·12160 + 40·3480/27000 + 80 < 49786`;
* `KII`, `KII_lt`: `K_II = max(2^{9/4}, K₈₆^{1/4}) < 14.938`;
* `prop2`: Proposition `P4a:prop2` ((47*)) for `S_II`;
* **`hypHII : HypHII KII`** (the interface `UstarPrimes.HypHII` of Part P5).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarTypeII

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools DigitSums.UstarTypeIIa

/-! ## Powers of two -/

theorem tp_nat (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm

theorem tp_div_le {a b : ℕ} {e : ℝ} (h : (a : ℝ) - b ≤ e) : (2 : ℝ) ^ a / 2 ^ b ≤ (2 : ℝ) ^ e := by
  rw [tp_nat a, tp_nat b, ← Real.rpow_sub (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem tp_mul_le {a : ℕ} {x e : ℝ} (h : (a : ℝ) + x ≤ e) : (2 : ℝ) ^ a * (2 : ℝ) ^ x ≤ 2 ^ e := by
  rw [tp_nat a, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem rpow_quarter_pow4 {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-! ## The constants -/

/-- `K₈₆ = K_A + 4K_B + 40K₈₄/27000 + 80` with the values `K_A ≤ 1060` (bound used),
`K_B = 12160`, `K₈₄ = 3480` of Parts P4a and P4b ((K86) of §`P4c:assembly`). -/
noncomputable def K86 : ℝ := 1060 + 4 * 12160 + 40 * 3480 / 27000 + 80

theorem K86_lt : K86 < 49786 := by unfold K86; norm_num

theorem K86_pos : 0 < K86 := by unfold K86; norm_num

/-- `K_II = max(2^{9/4}, K₈₆^{1/4})` (Proposition `P4a:prop2`, (E5)). -/
noncomputable def KII : ℝ := max ((2 : ℝ) ^ ((9 : ℝ) / 4)) (K86 ^ ((1 : ℝ) / 4))

theorem K86_le_KII_pow : K86 ≤ KII ^ 4 := by
  have h0 : 0 ≤ K86 ^ ((1 : ℝ) / 4) := by have := K86_pos; positivity
  have h1 : K86 ^ ((1 : ℝ) / 4) ≤ KII := le_max_right _ _
  calc K86 = (K86 ^ ((1 : ℝ) / 4)) ^ 4 := (rpow_quarter_pow4 K86_pos.le).symm
    _ ≤ KII ^ 4 := pow_le_pow_left₀ h0 h1 4

theorem two94_le_KII : (2 : ℝ) ^ ((9 : ℝ) / 4) ≤ KII := le_max_left _ _

/-- `K_II < 14.938` (the bound Part P5 needs; the note writes `K₈₆^{1/4} < 14.95`, `K_II < 15`). -/
theorem KII_lt : KII < 14.938 := by
  unfold KII
  refine max_lt ?_ ?_
  · calc (2 : ℝ) ^ ((9 : ℝ) / 4) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ < 14.938 := by norm_num
  · by_contra hcon
    push Not at hcon
    have h := pow_le_pow_left₀ (by norm_num) hcon 4
    rw [rpow_quarter_pow4 K86_pos.le] at h
    have := K86_lt
    norm_num at h
    linarith

theorem one_le_KII : 1 ≤ KII := by
  have : (1 : ℝ) ≤ (2 : ℝ) ^ ((9 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
  exact this.trans two94_le_KII

/-! ## (E1): the trivial ranges (A) and (B) -/

/-- `|S_II| ≤ MN < 2^{μ+ν}`. -/
theorem triv_bound {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ (Mexp M + Mexp N) := by
  have hN : 1 ≤ N := le_trans hM hMN
  have hMl : M < 2 ^ Mexp M := (Mexp_spec hM).2
  have hNl : N < 2 ^ Mexp N := (Mexp_spec hN).2
  unfold SII
  have : ‖∑ m ∈ dyad M, ∑ n ∈ dyad N, a m * b n * f (m * n) * ee (ϑ * ((m * n : ℕ) : ℝ))‖ ≤
      ∑ m ∈ dyad M, ∑ n ∈ dyad N, (1 : ℝ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun m _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun n _ => ?_))
    rw [norm_mul, norm_mul, norm_mul, hf, norm_ee, mul_one, mul_one]
    exact mul_le_one₀ (ha m) (norm_nonneg _) (hb n)
  refine this.trans ?_
  simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [pow_add]
  exact mul_le_mul ((card_dyad_le hM).trans hMl.le) ((card_dyad_le hN).trans hNl.le)
    (by positivity) (by positivity)

/-- The trivial bound gives (47*) whenever `γ(2ρ) ≤ g₀` and `K ≥ 2^{g₀/20}`. -/
theorem range_trivial {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1)
    (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) {g₀ K : ℝ}
    (hg : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) ≤ g₀) (hK : (2 : ℝ) ^ (g₀ / 20) ≤ K) :
    ‖SII f M N a b ϑ‖ ≤ K * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  set g := γ (2 * ((Mexp M / 15 : ℕ) : ℝ))
  set L : ℝ := ((Mexp M + Mexp N : ℕ) : ℝ)
  have h1 : ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ L := by
    have := triv_bound hf hM hMN ha hb ϑ
    rwa [tp_nat] at this
  have h2 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (g₀ / 20) * (2 : ℝ) ^ (L - g / 20) := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hL : (1 : ℝ) ≤ L := by
    have := one_le_Mexp M; simp only [L]; exact_mod_cast (by omega : 1 ≤ Mexp M + Mexp N)
  have h3 : (1 : ℝ) ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have h4 : (1 : ℝ) ≤ Real.sqrt C := by rw [Real.one_le_sqrt]; exact hC1
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have h5 : (2 : ℝ) ^ (g₀ / 20) ≤ K * Real.sqrt C * L ^ (3 / 4 : ℝ) := by
    have e1 : K ≤ K * Real.sqrt C := le_mul_of_one_le_right hK0 h4
    have e2 : K * Real.sqrt C ≤ K * Real.sqrt C * L ^ (3 / 4 : ℝ) :=
      le_mul_of_one_le_right (by positivity) h3
    linarith
  have h6 : (0 : ℝ) ≤ (2 : ℝ) ^ (L - g / 20) := by positivity
  calc ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ (g₀ / 20) * (2 : ℝ) ^ (L - g / 20) := h1.trans h2
    _ ≤ K * Real.sqrt C * L ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (L - g / 20) :=
        mul_le_mul_of_nonneg_right h5 h6

/-- **(E1)(A)**, `μ < 690` (M6): then `ρ ≤ 45` and `γ(2ρ) ≤ ρ ≤ 45` by (26), so the trivial bound
gives (47*) with the factor `2^{9/4}`. Contains Lemma `P4a:R0` (`μ ≤ 14`). -/
theorem rangeA {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    (hF : InF γ 10 f) {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (h690 : Mexp M < 690)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ ((9 : ℝ) / 4) * Real.sqrt C *
      ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  have hρ : Mexp M / 15 ≤ 45 := by omega
  have h26 := gamma_le_half (by norm_num) hf hF (2 * (Mexp M / 15))
  have hρr : ((Mexp M / 15 : ℕ) : ℝ) ≤ 45 := by exact_mod_cast hρ
  have hg : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) ≤ 45 := by
    push_cast at h26; linarith
  exact range_trivial hC1 hf hM hMN ha hb ϑ hg (le_of_eq (by norm_num))

/-- **(E1)(B)**, `γ(2ρ) < 10` (M1b, M2″): the trivial bound gives (47*) with the factor `2^{1/2}`.
(The note states it for `μ ≥ 690`; it holds for every `μ`.) -/
theorem rangeB {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hg : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) < 10)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.sqrt C *
      ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) :=
  range_trivial hC1 hf hM hMN ha hb ϑ hg.le (le_of_eq (by norm_num))

/-! ## (E2)–(E5): range (C) -/

/-- **(86*) and (90*) in range (C)** (`μ ≥ 690`, `γ(2ρ) ≥ 10`), with `ρ = ⌊μ/15⌋` (88),
`ρ' = ⌊γ(2ρ)/10⌋₊` (87*), `μ₂ = μ + 2ρ`, `μ₁ = μ - 2ρ`, `μ₀ = μ₁ - 2ρ'`, `H = 2^{μ₂-μ₀+2ρ}`, and one
Vaaler pair fed to both P4a and P4b:
`|S_II(ϑ)|⁴ ≤ K₈₆ C² (μ+ν)³ 2^{4μ+4ν-γ(2ρ)/5}`.
Paper: MU26 §`P4c:assembly`, (E2)–(E5), (86*), (90*). Of (46) only `μ ≤ ν` is used. -/
theorem rangeC_fourth {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N) (h690 : 690 ≤ Mexp M)
    (hg10 : 10 ≤ γ (2 * ((Mexp M / 15 : ℕ) : ℝ)))
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤ K86 * C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 3 *
      (2 : ℝ) ^ (4 * ((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 5) := by
  have hN : 1 ≤ N := le_trans hM hMN
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  set ρ := μ / 15 with hρdef
  set g := γ (2 * ((ρ : ℕ) : ℝ)) with hgdef
  set ρ' := ⌊g / 10⌋₊ with hρ'def
  -- (E2)
  have hρ2 : 2 ≤ ρ := by omega
  have hF1 : 15 * ρ ≤ μ := by omega
  have hF1' : μ ≤ 15 * ρ + 14 := by omega
  have hrc := rem_choice_gamma (c := 10) (by norm_num) hf hF (μ := μ) (by omega)
  have h48 : 1 ≤ ρ ∧ 7 * ρ ≤ μ := hrc.1
  have h59 : ρ' ≤ ρ := hrc.2.1
  have hH : 6 * ρ + 2 * ρ' ≤ μ := hrc.2.2
  have h10 : 10 * ρ' ≤ ρ := UstarLemma9.rho'_le_of_InF (by norm_num) hf hF ρ
  have hgρ : g ≤ ρ := by
    have h26 := gamma_le_half (by norm_num) hf hF (2 * ρ)
    push_cast at h26; simp only [hgdef]; linarith
  have hfl1 : (ρ' : ℝ) ≤ g / 10 := Nat.floor_le (by linarith)
  have hfl2 : g / 10 < (ρ' : ℝ) + 1 := Nat.lt_floor_add_one _
  -- the Vaaler pair
  set D := (μ + 2 * ρ) - (μ - 2 * ρ - 2 * ρ') with hDdef
  have hD : D = 4 * ρ + 2 * ρ' := by omega
  have hD1 : 1 ≤ D := by omega
  obtain ⟨A, B, hV, hA0, -, hA, -⟩ := exists_VPair (α := ((2 : ℝ) ^ D)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))) (H := 2 ^ (D + 2 * ρ))
    Nat.one_le_two_pow
  -- (I1)
  have hprop := propA_num hC1 hf hcarry hM hMN hμν ha hb ϑ h48 h59 hH hV
  -- (I2)+(I3)
  have hP4b := UstarTypeIIb.P4b_main_IIa (μ := μ) (ν := ν) (μ₀ := μ - 2 * ρ - 2 * ρ')
    (μ₁ := μ - 2 * ρ) (μ₂ := μ + 2 * ρ) (a := A) hC1 hmono hf hcarry hF hA0 hA hρ2 h59 rfl
    (by omega) (by omega) hF1' hF1 hμν (by linarith) (Mexp_spec hM).2 (by linarith)
    (Mexp_spec hN).2
  rw [← pow_add (2 : ℕ) (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ')) (2 * ρ)] at hP4b
  set S4s := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
    ‖S4 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N A
      (2 ^ (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ with hS4s
  -- real-valued facts
  set L : ℝ := ((μ + ν : ℕ) : ℝ) with hLdef
  have hLc : L = (μ : ℝ) + ν := by simp only [L]; push_cast; ring
  have hL1 : (1 : ℝ) ≤ L := by
    have := one_le_Mexp M; simp only [L]; exact_mod_cast (by omega : 1 ≤ μ + ν)
  have hμr : (15 : ℝ) * ρ ≤ μ := by exact_mod_cast hF1
  have hμνr : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have h10r : (10 : ℝ) * ρ' ≤ ρ := by exact_mod_cast h10
  have hρ0 : (0 : ℝ) ≤ ρ := by positivity
  have hC0 : 0 ≤ C := by linarith
  set Q : ℝ := (2 : ℝ) ^ (4 * L - g / 5) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  -- U₁
  have hU1 : (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ) ≤ Q := by
    apply tp_div_le; push_cast; rw [hLc]; linarith
  -- U₂ (the floor in M1b costs 2²)
  have hU2 : (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ') ≤ 4 * Q := by
    have e : 4 * Q = (2 : ℝ) ^ (4 * L - g / 5 + 2) := by
      rw [Real.rpow_add (by norm_num), hQdef]; norm_num; ring
    rw [e]; apply tp_div_le; push_cast; rw [hLc]; linarith
  -- the last term of (I1) through (I2)+(I3)
  have hDinv : 0 < (2 : ℝ) ^ ρ * 2 ^ (2 * ρ) := by positivity
  have hthird : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * S4s =
      40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * S4s) := by
    rw [div_eq_mul_inv]; ring
  have e1 : ((μ - 2 * ρ : ℕ) : ℝ) = μ - 2 * ρ := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e0 : ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ) = μ - 2 * ρ - 2 * ρ' := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  -- U₃
  have hU3 : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * ((UstarTypeIIb.K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
      (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * (((μ - 2 * ρ : ℕ) : ℝ) - ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ)) -
        γ (2 * (ρ : ℝ)) / 2)) ≤ 40 * 3480 / 27000 * C * L ^ 3 * Q := by
    rw [e1, e0, UstarTypeIIb.K84_eq]
    have hx : (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
        3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2) ≤ Q := by
      apply tp_mul_le; push_cast; rw [hLc]; simp only [hgdef] at hfl1 ⊢; push_cast at hfl1 ⊢
      linarith
    have hρ3 : (ρ : ℝ) ^ 3 ≤ L ^ 3 / 27000 := by
      have h30 : 30 * (ρ : ℝ) ≤ L := by rw [hLc]; linarith
      have := pow_le_pow_left₀ (by positivity) h30 3
      linarith [show (30 * (ρ : ℝ)) ^ 3 = 27000 * ρ ^ 3 by ring]
    have hpos : 0 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
        3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2) := by positivity
    calc 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((3480 : ℕ) : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) -
            γ (2 * (ρ : ℝ)) / 2))
        = 40 * 3480 * C * (ρ : ℝ) ^ 3 * ((2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
            3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2)) := by
          push_cast; ring
      _ ≤ 40 * 3480 * C * (L ^ 3 / 27000) * Q := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hρ3 (by positivity)) hx hpos
            (by positivity)
      _ = 40 * 3480 / 27000 * C * L ^ 3 * Q := by ring
  -- U₄
  have hU4 : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((μ + ν : ℕ) : ℝ) ^ 3 *
      2 ^ (μ + ν + 3 * (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ')) + 2 * ρ) *
        (((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) ≤ 80 * L ^ 3 * Q := by
    rw [← hDdef, hD]
    have i1 : ((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ ≤ ((2 : ℝ) ^ μ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have i2 : ((2 : ℝ) ^ ν)⁻¹ ≤ ((2 : ℝ) ^ μ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hμν)
    have hx : (2 : ℝ) ^ (3 * μ + 3 * ν + (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ)) / 2 ^ μ ≤ Q := by
      apply tp_div_le; push_cast; rw [hLc]; linarith
    have hpos : 0 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) * 2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) := by
      positivity
    calc 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((μ + ν : ℕ) : ℝ) ^ 3 *
          2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) *
            (((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ + ((2 : ℝ) ^ ν)⁻¹))
        ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (L ^ 3 *
          2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) * (2 * ((2 : ℝ) ^ μ)⁻¹)) := by
          gcongr; linarith
      _ = 80 * L ^ 3 * ((2 : ℝ) ^ (3 * μ + 3 * ν + (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ)) /
          2 ^ μ) := by rw [pow_add, div_eq_mul_inv]; ring
      _ ≤ 80 * L ^ 3 * Q := mul_le_mul_of_nonneg_left hx (by positivity)
  -- assembling (86*)
  have h40 : 0 ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) := by positivity
  have hthird_le : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * S4s ≤
      40 * 3480 / 27000 * C * L ^ 3 * Q + 80 * L ^ 3 * Q := by
    rw [hthird]
    refine (mul_le_mul_of_nonneg_left hP4b h40).trans ?_
    rw [mul_add]
    exact add_le_add hU3 hU4
  -- (90*)
  have hL3 : L ≤ L ^ 3 := by
    rw [pow_succ']; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL1)
  have hCL1 : C ^ 2 * L ≤ C ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_left hL3 (by positivity)
  have hC2 : C ≤ C ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hC0 hC1
  have hCL2 : C * L ≤ C ^ 2 * L ^ 3 := by
    calc C * L ≤ C ^ 2 * L := mul_le_mul_of_nonneg_right hC2 (by linarith)
      _ ≤ _ := hCL1
  have hCL3 : C * L ^ 3 ≤ C ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hCL4 : L ^ 3 ≤ C ^ 2 * L ^ 3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC1)
  have t1 : 1060 * C ^ 2 * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤
      1060 * (C ^ 2 * L ^ 3 * Q) := by
    calc 1060 * C ^ 2 * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤ 1060 * C ^ 2 * L * Q :=
          mul_le_mul_of_nonneg_left hU1 (by positivity)
      _ = 1060 * (C ^ 2 * L * Q) := by ring
      _ ≤ 1060 * (C ^ 2 * L ^ 3 * Q) := by gcongr
  have t2 : 12160 * C * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) ≤
      4 * 12160 * (C ^ 2 * L ^ 3 * Q) := by
    calc 12160 * C * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) ≤ 12160 * C * L * (4 * Q) :=
          mul_le_mul_of_nonneg_left hU2 (by positivity)
      _ = 4 * 12160 * (C * L * Q) := by ring
      _ ≤ 4 * 12160 * (C ^ 2 * L ^ 3 * Q) := by gcongr
  have t3 : 40 * 3480 / 27000 * C * L ^ 3 * Q ≤ 40 * 3480 / 27000 * (C ^ 2 * L ^ 3 * Q) := by
    calc 40 * 3480 / 27000 * C * L ^ 3 * Q = 40 * 3480 / 27000 * (C * L ^ 3 * Q) := by ring
      _ ≤ _ := by gcongr
  have t4 : 80 * L ^ 3 * Q ≤ 80 * (C ^ 2 * L ^ 3 * Q) := by
    calc 80 * L ^ 3 * Q = 80 * (L ^ 3 * Q) := by ring
      _ ≤ _ := by gcongr
  have hgoal : K86 * C ^ 2 * L ^ 3 * Q = (1060 + 4 * 12160 + 40 * 3480 / 27000 + 80) *
      (C ^ 2 * L ^ 3 * Q) := by unfold K86; ring
  rw [hgoal]
  linarith

/-! ## Proposition 2* and `HypHII` -/

/-- From `|S|⁴ ≤ K₈₆ C² (μ+ν)³ 2^{4(μ+ν) - γ/5}` to `|S| ≤ K_II C^{1/2} (μ+ν)^{3/4} 2^{μ+ν-γ/20}`. -/
theorem fourth_root {X C L g : ℝ} (_hX : 0 ≤ X) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : X ^ 4 ≤ K86 * C ^ 2 * L ^ 3 * (2 : ℝ) ^ (4 * L - g / 5)) :
    X ≤ KII * Real.sqrt C * L ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (L - g / 20) := by
  have hK : 0 ≤ KII := le_trans (by norm_num) one_le_KII
  have hT : 0 ≤ KII * Real.sqrt C * L ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (L - g / 20) := by positivity
  have e : (KII * Real.sqrt C * L ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (L - g / 20)) ^ 4 =
      KII ^ 4 * C ^ 2 * L ^ 3 * (2 : ℝ) ^ (4 * L - g / 5) := by
    have s1 : Real.sqrt C ^ 4 = C ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hC]
    have s2 : (L ^ (3 / 4 : ℝ)) ^ 4 = L ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; norm_num
    have s3 : ((2 : ℝ) ^ (L - g / 20)) ^ 4 = (2 : ℝ) ^ (4 * L - g / 5) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, s1, s2, s3]
  have hle : X ^ 4 ≤ (KII * Real.sqrt C * L ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (L - g / 20)) ^ 4 := by
    rw [e]
    refine h.trans ?_
    have : 0 ≤ C ^ 2 * L ^ 3 * (2 : ℝ) ^ (4 * L - g / 5) := by positivity
    have := mul_le_mul_of_nonneg_right K86_le_KII_pow this
    linarith [show K86 * C ^ 2 * L ^ 3 * (2 : ℝ) ^ (4 * L - g / 5) =
      K86 * (C ^ 2 * L ^ 3 * (2 : ℝ) ^ (4 * L - g / 5)) by ring,
      show KII ^ 4 * C ^ 2 * L ^ 3 * (2 : ℝ) ^ (4 * L - g / 5) =
      KII ^ 4 * (C ^ 2 * L ^ 3 * (2 : ℝ) ^ (4 * L - g / 5)) by ring]
  exact le_of_pow_le_pow_left₀ (by norm_num) hT hle

/-- **Proposition `P4a:prop2` (Proposition 2*)**, the uniform form of [MR15, Proposition 2] for
`q = 2`: for `C ≥ 1`, `γ` non-decreasing, `f ∈ 𝓕` (unimodular, carry constant `C`, (7) for
`κ ≤ 10λ`), real `1 ≤ M ≤ N` with `μ = Mexp M ≤ ν = Mexp N` (of (46) only this is used), and
`|a_m|, |b_n| ≤ 1`,
`|S_II(ϑ)| ≤ K_II C^{1/2} (μ+ν)^{3/4} 2^{μ+ν-γ(2⌊μ/15⌋)/20}` with `K_II = max(2^{9/4}, K₈₆^{1/4})`.
Paper: MU26 Part P4a, Proposition `P4a:prop2` ((47*)), proof completed in §`P4c:assembly`
((E1)–(E5)). Fully covered; no hypotheses beyond the statement. -/
theorem prop2 {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) (hF : InF γ 10 f)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ≤ KII * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  by_cases hA : Mexp M < 690
  · -- range (A)
    have h := rangeA hC1 hf hF hM hMN hA ha hb ϑ
    refine h.trans ?_
    have : 0 ≤ Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
      positivity
    have := mul_le_mul_of_nonneg_right two94_le_KII this
    simpa only [mul_assoc] using this
  by_cases hB : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) < 10
  · -- range (B)
    have hK : (2 : ℝ) ^ ((10 : ℝ) / 20) ≤ KII :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) two94_le_KII
    exact range_trivial hC1 hf hM hMN ha hb ϑ hB.le hK
  · -- range (C)
    push Not at hA hB
    have h4 := rangeC_fourth hC1 hmono hf hcarry hF hM hMN hμν hA hB ha hb ϑ
    have hL : (0 : ℝ) ≤ ((Mexp M + Mexp N : ℕ) : ℝ) := by positivity
    exact fourth_root (norm_nonneg _) (by linarith) hL h4

/-- **`HypHII` discharged**: the interface (H_II) of Part P5 (`UstarPrimes.HypHII`) holds with
`K_II = max(2^{9/4}, K₈₆^{1/4}) < 14.938`. Paper: MU26 Proposition `P4a:prop2`, as used in
Part P5. -/
theorem hypHII : UstarPrimes.HypHII KII := by
  intro C hC1 γ hmono f hf hcarry hF M N hM hMN _ hμν _ a b ha hb ϑ
  exact prop2 hC1 hmono hf hcarry hF hM hMN hμν ha hb ϑ

end DigitSums.UstarTypeII

#print axioms DigitSums.UstarTypeII.K86_lt
#print axioms DigitSums.UstarTypeII.KII_lt
#print axioms DigitSums.UstarTypeII.triv_bound
#print axioms DigitSums.UstarTypeII.rangeA
#print axioms DigitSums.UstarTypeII.rangeB
#print axioms DigitSums.UstarTypeII.rangeC_fourth
#print axioms DigitSums.UstarTypeII.fourth_root
#print axioms DigitSums.UstarTypeII.prop2
#print axioms DigitSums.UstarTypeII.hypHII
