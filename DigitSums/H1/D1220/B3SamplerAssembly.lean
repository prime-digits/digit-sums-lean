import DigitSums.H1.D1220.B3Sampler
import DigitSums.H1.D1220.B3Assembly

/-!
# D1220 / (b3): `Node_DecompHigh ⇐ Node_StructDecomp ∧ Node_SamplerTypeI ∧ Node_CellTriv`

Paper 1 v4.3, l.1790-1857.  On a shell, `F - T = Σ_E E + E_b` (Node (a)); the Type I sum is
subadditive; each high part costs `n^C N (M u^{1/2} + (M + M_0) b^{-cn})` (Node (b)), and the bad
specializations cost `n^{C_5}(Σ μ_z M_z + b^{2l'} n^{C_m} U_0 Q_0)` (eq:triv-cell), which is
`O(N n^{-A})` as `b^{2l'} U_0 Q_0 ≤ b^2 N^{1 - ε/2}` (`l' ≤ ⌈κ n⌉`, `κ ≤ ε/10^4`).
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-! ## Bookkeeping for `typeISum` -/

theorem typeISum_congr (W : ℕ) {G G' : ℕ → ℂ} (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ)
    (h : ∀ m ∈ I, G m = G' m) : typeISum W G I U0 Q0 α = typeISum W G' I U0 Q0 α := by
  unfold typeISum
  refine Finset.sum_congr rfl fun q _ => maxUnitNorm_congr fun a => ?_
  simp only [typeIDisc_eq_kernel]
  exact Finset.sum_congr rfl fun m hm => by rw [h m hm]

theorem typeISum_add_le (W : ℕ) (G H : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ) :
    typeISum W (fun m => G m + H m) I U0 Q0 α ≤ typeISum W G I U0 Q0 α + typeISum W H I U0 Q0 α := by
  have h := typeISum_le_sub_add W (fun m => G m + H m) H I U0 Q0 α
  have e : typeISum W (fun m => (G m + H m) - H m) I U0 Q0 α = typeISum W G I U0 Q0 α :=
    typeISum_congr W I U0 Q0 α fun m _ => by ring
  linarith

theorem typeISum_list_le {β : Type*} (W : ℕ) (Es : List β) (f : β → ℕ → ℂ) (I : Finset ℕ)
    (U0 Q0 : ℕ) (α : ℕ → ℂ) :
    typeISum W (fun m => (Es.map (fun e => f e m)).sum) I U0 Q0 α ≤
      (Es.map (fun e => typeISum W (f e) I U0 Q0 α)).sum := by
  induction Es with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    unfold typeISum
    refine Finset.sum_nonpos fun q _ => le_of_eq ?_
    have : (fun a => typeIDisc (fun _ => (0 : ℂ)) I U0 α q a) = fun _ => 0 := by
      funext a; simp [typeIDisc_eq_kernel]
    unfold maxUnitNorm
    simp [this]
  | cons e Es ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (typeISum_add_le W (f e) _ I U0 Q0 α).trans (add_le_add le_rfl ih)

theorem typeISum_eq_zero_of (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ)
    (h : U0 = 0 ∨ Q0 = 0) : typeISum W G I U0 Q0 α = 0 := by
  rcases h with h | h
  · unfold typeISum
    refine Finset.sum_eq_zero fun q _ => ?_
    have : (fun a => typeIDisc G I U0 α q a) = fun _ => 0 := by
      funext a; unfold typeIDisc; subst h; simp
    unfold maxUnitNorm; simp [this]
  · unfold typeISum; subst h; simp

/-! ## Exponential beats polynomial -/

theorem poly_mul_bpow_le (b : ℕ) (hb : 2 ≤ b) (K c : ℝ) (hc : 0 < c) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ K * (b : ℝ) ^ (-(c * n)) ≤ C' := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlog : 0 < Real.log b := Real.log_pos hb1
  set a := c * Real.log b with ha
  have hapos : 0 < a := mul_pos hc hlog
  set k := ⌈K⌉₊ with hk
  refine ⟨(k.factorial : ℝ) / a ^ k, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (n : ℝ) ^ K ≤ (n : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil K)
  rw [Real.rpow_natCast] at h1
  have h2 : (b : ℝ) ^ (-(c * n)) = Real.exp (-(a * n)) := by
    rw [Real.rpow_def_of_pos (by linarith), ha]; congr 1; ring
  have h3 := Real.pow_div_factorial_le_exp (x := a * n) (by positivity) k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hexp : 0 < Real.exp (a * n) := Real.exp_pos _
  rw [h2, Real.exp_neg]
  have h4 : (n : ℝ) ^ k ≤ (k.factorial : ℝ) / a ^ k * Real.exp (a * n) := by
    rw [div_le_iff₀ hfac, mul_pow] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hapos k, pow_pos hn0 k]
  calc (n : ℝ) ^ K * (Real.exp (a * n))⁻¹ ≤ (n : ℝ) ^ k * (Real.exp (a * n))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (k.factorial : ℝ) / a ^ k * Real.exp (a * n) * (Real.exp (a * n))⁻¹ :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (k.factorial : ℝ) / a ^ k := by field_simp

theorem poly_mul_bpow_le' (b : ℕ) (hb : 2 ≤ b) (K c A : ℝ) (hc : 0 < c) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ K * (b : ℝ) ^ (-(c * n)) ≤ C' * (n : ℝ) ^ (-A) := by
  obtain ⟨C', hC', h⟩ := poly_mul_bpow_le b hb (K + A) c hc
  refine ⟨C', hC', fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (n : ℝ) ^ K = (n : ℝ) ^ (K + A) * (n : ℝ) ^ (-A) := by
    rw [← Real.rpow_add hn0]; ring_nf
  rw [e]
  have := h n hn
  have hA : 0 ≤ (n : ℝ) ^ (-A) := by positivity
  calc (n : ℝ) ^ (K + A) * (n : ℝ) ^ (-A) * (b : ℝ) ^ (-(c * n))
      = ((n : ℝ) ^ (K + A) * (b : ℝ) ^ (-(c * n))) * (n : ℝ) ^ (-A) := by ring
    _ ≤ C' * (n : ℝ) ^ (-A) := mul_le_mul_of_nonneg_right this hA

/-! ## The collar and the cell count -/

theorem kappaQ1_pos {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) : 0 < kappaQ1 b ε := by
  have hlog : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  unfold kappaQ1
  refine lt_min (div_pos (lt_min (by norm_num) (by positivity)) (by positivity))
    (lt_min (by norm_num) (by positivity))

theorem kappaQ1_le {b : ℕ} {ε : ℝ} : kappaQ1 b ε ≤ ε / 10000 := by
  unfold kappaQ1; exact (min_le_right _ _).trans (min_le_right _ _)

theorem collar_le {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (collar b ε n : ℝ) ≤ ε / 10000 * n + 1 := by
  unfold collar
  have h0 : 0 ≤ kappaQ1 b ε * n := mul_nonneg (kappaQ1_pos hb hε).le (Nat.cast_nonneg _)
  have := Nat.ceil_lt_add_one h0
  have h2 : kappaQ1 b ε * n ≤ ε / 10000 * n :=
    mul_le_mul_of_nonneg_right kappaQ1_le (Nat.cast_nonneg _)
  linarith

/-- `b^{2l'} N^{1-ε} ≤ b^2 N b^{-(ε/2) n}` for `l' ≤ ⌈κ n⌉`. -/
theorem cells_level {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (n l' : ℕ)
    (hl : l' ≤ collar b ε n) :
    ((b ^ l' : ℕ) : ℝ) * ((b ^ l' : ℕ) : ℝ) * ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤
      (b : ℝ) ^ (2 : ℝ) * ((b ^ n : ℕ) : ℝ) * (b : ℝ) ^ (-(ε / 2 * n)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hl' : (l' : ℝ) ≤ ε / 10000 * n + 1 :=
    (Nat.cast_le.mpr hl).trans (collar_le hb hε n)
  simp only [Nat.cast_pow]
  have e1 : ((b : ℝ) ^ n) ^ (1 - ε) = (b : ℝ) ^ ((n : ℝ) * (1 - ε)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  have e2 : (b : ℝ) ^ l' * (b : ℝ) ^ l' = (b : ℝ) ^ ((2 * l' : ℝ)) := by
    rw [← pow_add, ← Real.rpow_natCast]; push_cast; ring_nf
  have e3 : (b : ℝ) ^ n = (b : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
  rw [e1, e2, e3, ← Real.rpow_add hb0, ← Real.rpow_add hb0, ← Real.rpow_add hb0]
  apply Real.rpow_le_rpow_of_exponent_le hb1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-! ## The assembly -/

/-- **`Node_DecompHigh` from the paper's ingredients** (l.1790-1857). -/
theorem node_decompHigh_of_parts (b r d C0 : ℕ)
    (hSD : Node_StructDecomp b r d) (hSam : Node_SamplerTypeI b r C0)
    (hCell : Node_CellTriv b r C0) : Node_DecompHigh b r d C0 := by
  intro hb hr hd hC0 ε A hε hε1 hA
  obtain ⟨D, κs, hD, hκ0, hκ1, hSD1⟩ := hSD hb hr hd ε hε hε1
  obtain ⟨w0, hw0, hSam1⟩ := hSam hb hr hC0 D κs ε hD hκ0 hκ1 hε hε1
  set w : ℝ := min w0 (1 / 2) with hw
  have hw0' : 0 < w := lt_min hw0 (by norm_num)
  have hw1 : w < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨h, S, b0, NE, hh, hSD2⟩ := hSD1 w hw0' hw1
  obtain ⟨C, c, hC, hc, hSam2⟩ := hSam1 w hw0' (min_le_left _ _) h S b0 hh
  obtain ⟨Cc, C5, hCc, hCell1⟩ := hCell hb hr hC0
  set A' : ℝ := A + C + max C5 0 + 1 with hA'
  have hA'pos : 0 < A' := by have := le_max_right C5 0; linarith
  obtain ⟨Kc, cT, Cm, hSD3⟩ := hSD2 A' hA'pos
  obtain ⟨K1, hK1, hK1b⟩ := poly_mul_bpow_le' b hb (C + Cm) c A hc
  obtain ⟨K2, hK2, hK2b⟩ := poly_mul_bpow_le' b hb (C5 + Cm) (ε / 2) A (by linarith)
  set CE : ℝ := C * (1 + K1) with hCE
  set CB : ℝ := Cc * (1 + (b : ℝ) ^ (2 : ℝ) * K2) with hCB
  refine ⟨Kc, cT, NE * CE + CB, by positivity, ?_⟩
  intro n hn nv hnv t Q Qs vs hQ hQs L R hL hLR hR U0 Q0 α hUQ hα
  obtain ⟨nB, Es, l', μ, Eb, T, hlen, hEs, hl2, hlc, hEb, hμ, hmass, hT, hid⟩ :=
    hSD3 n hn nv hnv t Q Qs vs hQ hQs
  refine ⟨T, hT, ?_⟩
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  set x : ℝ := (n : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by show (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hx0 : (0 : ℝ) < x := by linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hxA : 0 ≤ x ^ (-A) := by positivity
  set W := radNat (b * r)
  set I := Finset.Ico L R
  set clr := collar b ε n
  -- trivial case
  by_cases h0 : U0 = 0 ∨ Q0 = 0
  · rw [typeISum_eq_zero_of W _ I U0 Q0 α h0]; positivity
  push Not at h0
  -- the identity on `I`
  have hcongr : typeISum W (fun m => polyCellTest b r nv t Q Qs vs m - termEval b n clr T m) I U0 Q0 α
      = typeISum W (fun m => (Es.map (fun e => e.1 m)).sum + Eb m) I U0 Q0 α := by
    refine typeISum_congr W I U0 Q0 α fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    rw [hid m (by omega) (by omega)]; ring
  rw [hcongr]
  refine (typeISum_add_le W _ Eb I U0 Q0 α).trans ?_
  refine (add_le_add (typeISum_list_le W Es (fun e => e.1) I U0 Q0 α) le_rfl).trans ?_
  -- the high parts
  have hEach : ∀ e ∈ Es, typeISum W e.1 I U0 Q0 α ≤ CE * N * x ^ (-A) := by
    intro e he
    obtain ⟨hcls, hM, hM0, hu, hsav, hMM⟩ := hEs e he
    have hs := hSam2 n hn nB e.2.1 e.2.2.1 e.2.2.2 e.1 hM hM0 hu hcls L R hL hLR hR U0 Q0 α hUQ hα
    refine hs.trans ?_
    have hb2 : (0 : ℝ) ≤ (b : ℝ) ^ (-(c * n)) := by positivity
    have e1 : x ^ C * x ^ (-A') ≤ x ^ (-A) := by
      rw [← Real.rpow_add hx0]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := le_max_right C5 0; linarith
    have e2 : x ^ C * ((e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n))) ≤ K1 * x ^ (-A) := by
      calc x ^ C * ((e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n)))
          ≤ x ^ C * (x ^ Cm * (b : ℝ) ^ (-(c * n))) := by gcongr
        _ = x ^ (C + Cm) * (b : ℝ) ^ (-(c * n)) := by rw [Real.rpow_add hx0]; ring
        _ ≤ K1 * x ^ (-A) := hK1b n hn
    have e3 : x ^ C * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2)) ≤ x ^ (-A) :=
      (mul_le_mul_of_nonneg_left hsav (by positivity)).trans e1
    have : C * x ^ C * N * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2) + (e.2.1 + e.2.2.1) *
        (b : ℝ) ^ (-(c * n))) = C * N * (x ^ C * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2)) +
        x ^ C * ((e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n)))) := by ring
    rw [this, hCE]
    have := add_le_add e3 e2
    calc C * N * (x ^ C * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2)) +
          x ^ C * ((e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n))))
        ≤ C * N * (x ^ (-A) + K1 * x ^ (-A)) := by gcongr
      _ = C * (1 + K1) * N * x ^ (-A) := by ring
  have hHigh : (Es.map (fun e => typeISum W e.1 I U0 Q0 α)).sum ≤ NE * CE * N * x ^ (-A) := by
    have h1 : (Es.map (fun e => typeISum W e.1 I U0 Q0 α)).sum ≤
        (Es.map (fun _ => CE * N * x ^ (-A))).sum :=
      List.sum_le_sum fun e he => hEach e he
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
    have hCE0 : 0 ≤ CE * N * x ^ (-A) := by positivity
    calc _ ≤ (Es.length : ℝ) * (CE * N * x ^ (-A)) := h1
      _ ≤ (NE : ℝ) * (CE * N * x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hCE0
      _ = NE * CE * N * x ^ (-A) := by ring
  -- the bad specializations
  have hU : U0 ≤ b ^ n ∧ Q0 ≤ b ^ n := by
    have hNle : ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤ ((b ^ n : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
      calc ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = _ := Real.rpow_one _
    have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
    have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
    constructor
    · have : (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    · have : (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
  have hcb := hCell1 n hn l' hl2 μ Eb hEb L R hL hLR hR U0 Q0 α hU.1 hU.2 hα
  have hsplit : ∑ τ ∈ Finset.range (b ^ l'), ∑ ρ ∈ Finset.range (b ^ l'),
      μ τ ρ * (((b ^ (n - 2 * l') : ℕ) : ℝ) + (U0 : ℝ) * (Q0 : ℝ)) ≤
      cellMass b n l' μ + ((b ^ l' : ℕ) : ℝ) * ((b ^ l' : ℕ) : ℝ) * x ^ Cm *
        ((U0 : ℝ) * (Q0 : ℝ)) := by
    unfold cellMass
    simp only [mul_add, Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    have : ∀ τ ∈ Finset.range (b ^ l'), ∑ ρ ∈ Finset.range (b ^ l'), μ τ ρ * ((U0 : ℝ) * Q0)
        ≤ ∑ ρ ∈ Finset.range (b ^ l'), x ^ Cm * ((U0 : ℝ) * Q0) := fun τ _ =>
      Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_right (hμ τ ρ) (by positivity)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have hcl := cells_level hb hε n l' hlc
  have hbad : typeISum W Eb I U0 Q0 α ≤ CB * N * x ^ (-A) := by
    refine hcb.trans ?_
    have hm1 : x ^ C5 * cellMass b n l' μ ≤ N * x ^ (-A) := by
      calc x ^ C5 * cellMass b n l' μ ≤ x ^ C5 * (N * x ^ (-A')) :=
            mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = N * (x ^ C5 * x ^ (-A')) := by ring
        _ ≤ N * x ^ (-A) := by
          gcongr
          rw [← Real.rpow_add hx0]
          apply Real.rpow_le_rpow_of_exponent_le hx1
          have := le_max_left C5 0; linarith
    have hm2 : x ^ C5 * (((b ^ l' : ℕ) : ℝ) * ((b ^ l' : ℕ) : ℝ) * x ^ Cm *
        ((U0 : ℝ) * (Q0 : ℝ))) ≤ (b : ℝ) ^ (2 : ℝ) * K2 * N * x ^ (-A) := by
      have hb2 : 0 ≤ (b : ℝ) ^ (2 : ℝ) := by positivity
      calc x ^ C5 * (((b ^ l' : ℕ) : ℝ) * ((b ^ l' : ℕ) : ℝ) * x ^ Cm * ((U0 : ℝ) * (Q0 : ℝ)))
          ≤ x ^ C5 * x ^ Cm * (((b ^ l' : ℕ) : ℝ) * ((b ^ l' : ℕ) : ℝ) * N ^ (1 - ε)) := by
            have := mul_le_mul_of_nonneg_left hUQ
              (by positivity : (0 : ℝ) ≤ x ^ C5 * x ^ Cm * (((b ^ l' : ℕ) : ℝ) * ((b ^ l' : ℕ) : ℝ)))
            nlinarith
        _ ≤ x ^ C5 * x ^ Cm * ((b : ℝ) ^ (2 : ℝ) * N * (b : ℝ) ^ (-(ε / 2 * n))) :=
            mul_le_mul_of_nonneg_left hcl (by positivity)
        _ = (b : ℝ) ^ (2 : ℝ) * N * (x ^ (C5 + Cm) * (b : ℝ) ^ (-(ε / 2 * n))) := by
            rw [Real.rpow_add hx0]; ring
        _ ≤ (b : ℝ) ^ (2 : ℝ) * N * (K2 * x ^ (-A)) := by
            exact mul_le_mul_of_nonneg_left (hK2b n hn) (by positivity)
        _ = (b : ℝ) ^ (2 : ℝ) * K2 * N * x ^ (-A) := by ring
    calc Cc * x ^ C5 * ∑ τ ∈ Finset.range (b ^ l'), ∑ ρ ∈ Finset.range (b ^ l'),
          μ τ ρ * (((b ^ (n - 2 * l') : ℕ) : ℝ) + (U0 : ℝ) * (Q0 : ℝ))
        ≤ Cc * x ^ C5 * (cellMass b n l' μ + ((b ^ l' : ℕ) : ℝ) * ((b ^ l' : ℕ) : ℝ) * x ^ Cm *
            ((U0 : ℝ) * (Q0 : ℝ))) := by gcongr
      _ = Cc * (x ^ C5 * cellMass b n l' μ + x ^ C5 * (((b ^ l' : ℕ) : ℝ) *
            ((b ^ l' : ℕ) : ℝ) * x ^ Cm * ((U0 : ℝ) * (Q0 : ℝ)))) := by ring
      _ ≤ Cc * (N * x ^ (-A) + (b : ℝ) ^ (2 : ℝ) * K2 * N * x ^ (-A)) := by gcongr
      _ = CB * N * x ^ (-A) := by rw [hCB]; ring
  have := add_le_add hHigh hbad
  calc _ ≤ NE * CE * N * x ^ (-A) + CB * N * x ^ (-A) := this
    _ = (NE * CE + CB) * N * x ^ (-A) := by ring

/-- **(b3) from the non-circular nodes.** -/
theorem specB3_of_parts (b r d C0 : ℕ) (ε A : ℝ)
    (hTail : Node_Tail b r C0) (hSD : Node_StructDecomp b r d)
    (hSam : Node_SamplerTypeI b r C0) (hCell : Node_CellTriv b r C0)
    (hTerm : Node_Terminal b r C0) : SpecB3_typeI b r d C0 ε A :=
  specB3_of_nodes b r d C0 ε A hTail (node_decompHigh_of_parts b r d C0 hSD hSam hCell) hTerm

end D1220.B3
