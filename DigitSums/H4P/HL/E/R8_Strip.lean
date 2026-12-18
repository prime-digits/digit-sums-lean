import DigitSums.H4P.HL.E.R8_GoodBound

/-!
# Node R8, consumer bridge R8.8b (Duet E): the boundary strip (v7.3 l.407) from `MajorantM4`

Consumer: R15's `BoundaryStrip` (`D/R15_Contradiction.lean`, REPORTED), used in R15 only at
`B = ⌊K.Bpel⌋₊` (`vbuSmall_k_of_nodes`, REPORTED).

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## FINDING (against D's R15 statement, not against the paper)

`BoundaryStrip` quantifies over **every** `B` (`∀ Q B`, `b' ∈ Icc 1 B`). The paper's argument at
l.407 uses `q L_0 ≤ W^{-1} N_*`, which needs `q = q' W^{b'} ≤ Q A^{D_*}`-type control
(`b' ≤ B_Pel < D_*/κ - 1`). For `k = d` and `b'` near `(2D_* + d)/κ + d - 1`, `q L_0` is a
constant fraction of `N_*` (or exceeds it) and the strip is not small; the statement as written is
then not a consequence of the majorant (and is in general false: the strip carries a positive
proportion of `‖F_{k,u}^{(y)}‖²`). For `k < d` every fixed `B` works (`q L_0/N_* ≤ Q W^B/(2H')`).
Since R15 uses only `B = ⌊K.Bpel⌋₊`, we prove the restricted `BoundaryStripLe` below and the
corresponding instances `boundaryStrip_at` for `B ≤ ⌊K.Bpel⌋₊`. Recommendation to D: restrict
`BoundaryStrip` (and `ParsevalSum`, `ParsevalSharp`) to `B ≤ ⌊K.Bpel⌋₊`.

## The argument

For `g = F_{k,u}^{(y)}`, `|g(n)| ≤ C' μ_k^{(y)}(u + (n mod N_TZ))` for **every** `n`
(`abs_FkU_le`: `f` carries its own cut `(X', 2^{d+1} X']`). Hence
`|E_{t∈[L]} g(x+qt)|² ≤ C'² E_{t,t'∈[L]} μ(x+qt) μ(x+qt')` (`avgL_sq_le`), a `2`-form average
with `P_i(t) = e + q t_i`. The strip lies in `[1-qL, 0] ∪ (N_*-qL, N_*]`; the left piece is
shifted by `e = -qL` to `[1, qL]`. `MajorantM4` (`ε = 1`, `L = m = 2`) bounds each form average
by `2`, so the strip contributes `≤ 4C'² qL/N_*` per `(y,u)`; `StripParams` (the paper's own:
`qL_0/N_* ≤ Q W^{B_Pel - (2D_*+k)/κ - (d-1)} ≤ Q/W`, and `#Y #U ≤ 3(2^d+2) X'²`) closes it.

## Open (named `Prop` hypotheses; elementary, the paper's own)

* `StripParams` (R8.8b-par), `Strip2TZ` (R8.8b-sys), and `GBParams` (R8.8a-par).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R8

/-- R15's boundary strip, restricted to `b' ≤ ⌊B_Pel⌋` (see the FINDING above). -/
def BoundaryStripLe (K : KappaData) (κ : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 ⌊K.Bpel⌋₊,
      ∑ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
        (1 / (Ns d (w X) H : ℝ)) * ∑ x ∈ strip (Ns d (w X) H) (q' * primorial (w X) ^ b')
            (L0 K κ k (w X) H),
          avgL (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) (FkU d k (w X) X H b r y u) x ^ 2
        ≤ ε * Xp (w X) X ^ 2

/-- What R15 consumes: `BoundaryStrip`'s body at any `B ≤ ⌊K.Bpel⌋₊` (in particular at
`B = ⌊K.Bpel⌋₊`, the only value `vbuSmall_k_of_nodes` uses). -/
theorem boundaryStrip_at {K : KappaData} {κ : ℝ} {d k : ℕ} {η : ℝ} {w : ℝ → ℕ}
    (h : BoundaryStripLe K κ d k η w) (Q B : ℕ) (hB : B ≤ ⌊K.Bpel⌋₊) (ε : ℝ) (hε : 0 < ε) :
    EvU d η w fun X H b r =>
      ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 B,
        ∑ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
          (1 / (Ns d (w X) H : ℝ)) * ∑ x ∈ strip (Ns d (w X) H) (q' * primorial (w X) ^ b')
              (L0 K κ k (w X) H),
            avgL (q' * primorial (w X) ^ b') (L0 K κ k (w X) H) (FkU d k (w X) X H b r y u) x ^ 2
          ≤ ε * Xp (w X) X ^ 2 := by
  filter_upwards [h Q ε hε] with X hX
  intro H b r hv q' hq' b' hb'
  exact hX H b r hv q' hq' b' (mem_Icc.mpr ⟨(mem_Icc.mp hb').1, (mem_Icc.mp hb').2.trans hB⟩)

/-! ## The two-form system `x + e + q t_i` -/

/-- `P_i(t) = e + q t_i`, `i ∈ {0,1}`. -/
noncomputable def P2 (q : ℕ) (e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  fun i => MvPolynomial.C e + MvPolynomial.C (q : ℤ) * MvPolynomial.X i

theorem eval_P2 (q : ℕ) (e : ℤ) (tt : Fin 2 → ℤ) (i : Fin 2) :
    MvPolynomial.eval tt (P2 q e i) = e + (q : ℤ) * tt i := by
  simp [P2]

theorem card_box2 (L : ℕ) : #(boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L)) = L ^ 2 := by
  simp [boxM, Fintype.card_piFinset, Int.card_Icc, sq]

/-! ## Deterministic bounds -/

section Det

variable {d k w : ℕ} {X : ℝ} {H b r : ℕ} {χ : ℝ → ℝ} {R c : ℝ}

/-- `f ≠ 0` only on its cut `(X', 2^{d+1} X']`. -/
theorem fZ_support (hX' : 0 < Xp w X) (z : ℤ) (h : fZ d k w b r X z ≠ 0) :
    Xp w X < z ∧ (z : ℝ) ≤ 2 ^ (d + 1) * Xp w X := by
  unfold fZ C3.R5BU.fbu at h
  split_ifs at h with hc
  · have hpos : (0 : ℝ) < (z.toNat : ℕ) := by
      have : X / primorial w = Xp w X := rfl
      linarith [hc.1]
    have hz0 : 0 ≤ z := by
      by_contra hneg
      have : z.toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [this] at hpos; simp at hpos
    have hzc : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
    rw [hzc] at hc
    exact ⟨hc.1, hc.2⟩
  · exact absurd (mul_zero _) h

/-- **`|F_{k,u}^{(y)}(n)| ≤ 4c² μ_k^{(y)}(u + (n mod N_TZ))` for every `n`.** -/
theorem abs_FkU_le (hR : 1 ≤ R) (hc : 1 ≤ c) (hD : SlotDom d w X b r χ R c) (hkd : k ≤ d)
    (y u : ℤ) (Ntz : ℕ) (hNt : Ns d w H ≤ Ntz) (hX' : 0 < Xp w X) (n : ℤ) :
    |FkU d k w X H b r y u n| ≤ 4 * c ^ 2 * muP χ w R (bJ b r k) y (u + wrapN Ntz n) := by
  have hμ : 0 ≤ 4 * c ^ 2 * muP χ w R (bJ b r k) y (u + wrapN Ntz n) := by
    have := muP_ge χ w R hR (bJ b r k) y (u + wrapN Ntz n); positivity
  unfold FkU locU indN
  split_ifs with hn
  · rw [mul_one, wrapN_of_mem hNt (mem_Icc.mpr hn)]
    unfold Fy
    rw [if_pos rfl]
    have hμ' : 0 ≤ 4 * c ^ 2 * muP χ w R (bJ b r k) y (u + n) := by
      have := muP_ge χ w R hR (bJ b r k) y (u + n); positivity
    by_cases h1 : fZ d k w b r X (u + n) = 0
    · rw [h1, zero_mul, abs_zero]; exact hμ'
    by_cases h2 : fZ d k w b r X (u + n + y) = 0
    · rw [h2, mul_zero, abs_zero]; exact hμ'
    obtain ⟨a1, a2⟩ := fZ_support hX' _ h1
    obtain ⟨b1, b2⟩ := fZ_support hX' _ h2
    have e : (2 : ℝ) ^ (d + 1) ≤ 2 ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hX0 := hX'.le
    have a2' : ((u + n : ℤ) : ℝ) ≤ 2 ^ (d + 2) * Xp w X := a2.trans (by nlinarith)
    have b2' : ((u + n + y : ℤ) : ℝ) ≤ 2 ^ (d + 2) * Xp w X := b2.trans (by nlinarith)
    exact pair_le (fZ d k w b r X) k y (u + n) hR (by linarith)
      (abs_fZ_le d k X _ hR hc (hD k hkd _ a1 a2'))
      (abs_fZ_le d k X _ hR hc (hD k hkd _ b1 b2'))
  · rw [mul_zero, abs_zero]; exact hμ

/-- `|E_{t∈[L]} g(x+qt)|² ≤ C² E_{t,t'∈[L]} μ(x+qt) μ(x+qt')`, written over the box `[1,L]²`. -/
theorem avgL_sq_le (g μ : ℤ → ℝ) (Cp : ℝ) (hCp : 0 ≤ Cp) (hμ : ∀ n, 0 ≤ μ n)
    (hg : ∀ n, |g n| ≤ Cp * μ n) (q L : ℕ) (x : ℤ) :
    avgL q L g x ^ 2 ≤ Cp ^ 2 * ((1 / (L : ℝ)) ^ 2 *
      ∑ tt ∈ boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L), ∏ i, μ (x + (q : ℤ) * tt i)) := by
  set S : ℝ := ∑ t ∈ Icc 1 L, μ (x + (q : ℤ) * t)
  have hS0 : 0 ≤ S := sum_nonneg fun t _ => hμ _
  have hL0 : (0 : ℝ) ≤ 1 / (L : ℝ) := by positivity
  have habs : |avgL q L g x| ≤ 1 / (L : ℝ) * (Cp * S) := by
    unfold avgL
    rw [abs_mul, abs_of_nonneg hL0]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun t _ => hg _
  -- `S² = ∑_{(t,t')} μ(x+qt) μ(x+qt')`
  have hconv : S = ∑ s ∈ Icc ((0 : ℤ) + 1) (0 + (L : ℤ)), μ (x + (q : ℤ) * s) := by
    refine Finset.sum_nbij' (fun t => (t : ℤ)) (fun s => s.toNat) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_Icc] at ht ⊢; omega
    · intro s hs; rw [mem_Icc] at hs ⊢; omega
    · intro t _; simp
    · intro s hs; rw [mem_Icc] at hs; exact Int.toNat_of_nonneg (by omega)
    · intro t _; rfl
  have hsq : S ^ 2 = ∑ tt ∈ boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L),
      ∏ i, μ (x + (q : ℤ) * tt i) := by
    rw [boxM, ← Finset.prod_univ_sum (fun _ : Fin 2 => Icc ((0 : ℤ) + 1) (0 + (L : ℤ)))
      (fun _ s => μ (x + (q : ℤ) * s)), Fin.prod_univ_two, ← hconv, sq]
  calc avgL q L g x ^ 2 = |avgL q L g x| ^ 2 := (sq_abs _).symm
    _ ≤ (1 / (L : ℝ) * (Cp * S)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = Cp ^ 2 * ((1 / (L : ℝ)) ^ 2 * S ^ 2) := by ring
    _ = _ := by rw [hsq]

/-- **One strip piece.** For an interval `I` and a shift `e`,
`∑_{x∈I} |E_t g(x+e+qt)|² ≤ C² #I · formsAvg(I, [1,L]², e + q t_i)`. -/
theorem piece_le (g : ℤ → ℝ) (Cp : ℝ) (hCp : 0 ≤ Cp) (hR : 1 ≤ R) (y u : ℤ) (Ntz : ℕ)
    (hg : ∀ n, |g n| ≤ Cp * muP χ w R (bJ b r k) y (u + wrapN Ntz n)) (q L : ℕ) (hL : 1 ≤ L)
    (e : ℤ) (I : Finset ℤ) (hI : 0 < #I) :
    ∑ x ∈ I, avgL q L g (x + e) ^ 2 ≤ Cp ^ 2 * #I *
      formsAvg χ w R b r y u Ntz I (fun _ => 0) (fun _ => L) (P2 q e) (fun _ => k) := by
  set μ : ℤ → ℝ := fun n => muP χ w R (bJ b r k) y (u + wrapN Ntz n)
  have hμ : ∀ n, 0 ≤ μ n := fun n => by
    have := muP_ge χ w R hR (bJ b r k) y (u + wrapN Ntz n); simp only [μ]; linarith
  have hI' : (#I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  calc ∑ x ∈ I, avgL q L g (x + e) ^ 2
      ≤ ∑ x ∈ I, Cp ^ 2 * ((1 / (L : ℝ)) ^ 2 *
          ∑ tt ∈ boxM (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L), ∏ i, μ (x + e + (q : ℤ) * tt i)) :=
        sum_le_sum fun x _ => avgL_sq_le g μ Cp hCp hμ hg q L (x + e)
    _ = _ := by
        unfold formsAvg
        rw [card_box2]
        simp only [eval_P2, ← mul_sum]
        have hassoc : ∀ x : ℤ, ∀ tt : Fin 2 → ℤ, ∏ i, μ (x + e + (q : ℤ) * tt i) =
            ∏ i, muP χ w R (bJ b r k) y (u + wrapN Ntz (x + (e + (q : ℤ) * tt i))) := by
          intro x tt; refine Fintype.prod_congr _ _ fun i => ?_; simp only [μ, add_assoc]
        simp only [hassoc]
        push_cast
        field_simp

end Det

/-! ## The eventual statement -/

/-- **R8.8b-sys (open, elementary).** The `2`-form system `x + e + q t_i` satisfies `TZForms`
with `A^C`, for `q = q' W^{b'}` (`q' ≤ Q`, `b' ≤ B_Pel`), `|e| ≤ q L_0`, `N_TZ ≥ 8N_*`. -/
def Strip2TZ (K : KappaData) (κ' : ℝ) (d k : ℕ) (η κ Cc : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ Q : ℕ, EvU d η w fun X H _b _r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 ⌊K.Bpel⌋₊, ∀ e : ℤ,
      |e| ≤ ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℤ) →
      ∀ Ntz : ℕ, 8 * Ns d (w X) H ≤ Ntz →
        TZForms d (Apar κ (w X) ^ Cc) Ntz (fun _ : Fin 2 => (0 : ℤ)) (fun _ => L0 K κ' k (w X) H)
          (P2 (q' * primorial (w X) ^ b') e)

/-- **R8.8b-par (open, elementary; the paper's own, l.407).** For every constant `C`,
`Q` and `ε > 0`: for large `X`, uniformly, `1 ≤ L_0`, `(H_*')^{1/2} ≤ L_0 ≤ N_*`,
`q L_0 ≤ N_*` and `C q L_0 #Y #U ≤ ε N_* X'²` (from `q L_0 / N_* ≤ Q/W`, `W → ∞`). -/
def StripParams (K : KappaData) (κ' : ℝ) (d k : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ C : ℝ, ∀ Q : ℕ, ∀ ε : ℝ, 0 < ε → EvU d η w fun X H _b _r =>
    ∀ q' ∈ Icc 1 Q, ∀ b' ∈ Icc 1 ⌊K.Bpel⌋₊,
      1 ≤ L0 K κ' k (w X) H ∧
      (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ L0 K κ' k (w X) H ∧
      L0 K κ' k (w X) H ≤ Ns d (w X) H ∧
      q' * primorial (w X) ^ b' * L0 K κ' k (w X) H ≤ Ns d (w X) H ∧
      C * (q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) *
          #(yWin (Xp (w X) X)) * #(uWin (Xp (w X) X) (Ns d (w X) H)) ≤
        ε * Ns d (w X) H * Xp (w X) X ^ 2

/-- **R8.8b: the boundary strip from `MajorantM4`** (`L = m = 2`), conditional on the open
elementary sub-nodes `GBParams`, `Strip2TZ`, `StripParams`. -/
theorem boundaryStripLe_of_majorantM4 {K : KappaData} {κ' : ℝ} {d k : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) {η κ Cc B : ℝ} (hCc : 2 ≤ Cc) (hB : 0 ≤ B) {χ : ℝ → ℝ} (hχ : ChiAdm χ)
    {w : ℝ → ℕ} (hM : MajorantM4 d η 2 Cc κ χ w) (hP : GBParams d η κ B w)
    (hT : Strip2TZ K κ' d k η κ Cc w) (hSP : StripParams K κ' d k η w) :
    BoundaryStripLe K κ' d k η w := by
  intro Q ε hε
  set c : ℝ := max (B / χ 0 ^ 2) 1
  set Cp : ℝ := 4 * c ^ 2
  have hc : 1 ≤ c := le_max_right _ _
  have hCp : 0 ≤ Cp := by positivity
  filter_upwards [hM 1 one_pos, hP, hT Q, hSP (4 * Cp ^ 2) Q ε hε] with X hMX hPX hTX hSPX
  intro H b r hv q' hq' b' hb'
  obtain ⟨hR1, hN, hN1, hX', hdomP⟩ := hPX H b r hv
  obtain ⟨hL1, hLsq, hLN, hqLN, hfin⟩ := hSPX H b r hv q' hq' b' hb'
  set N := Ns d (w X) H
  set L := L0 K κ' k (w X) H
  set q := q' * primorial (w X) ^ b'
  have hq1 : 1 ≤ q := by
    have := (mem_Icc.mp hq').1
    have : 0 < primorial (w X) ^ b' := pow_pos (HL2a.primorial_pos _) _
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hqL : L ≤ q * L := Nat.le_mul_of_pos_left _ hq1
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * N) (by omega)
  have hNp : N ≤ p := by omega
  have hD := slotDom_of hχ hR1 hB hX' hdomP
  -- the per-`(y,u)` bound `4 C'² q L / N`
  have hper : ∀ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) N,
      (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L (FkU d k (w X) X H b r y u) x ^ 2 ≤
        4 * Cp ^ 2 * (q * L : ℕ) / N := by
    intro y hy u hu
    have hg := abs_FkU_le (H := H) hR1.le hc hD hkd y u p hNp hX'
    -- the form condition on an interval `I ⊆ [1,p]` with `#I = qL` and shift `e`
    have hFA : ∀ (I : Finset ℤ) (e : ℤ), (∃ a₁ a₂ : ℤ, I = Icc a₁ a₂) →
        I ⊆ Icc 1 (p : ℤ) → #I = q * L → |e| ≤ ((q * L : ℕ) : ℤ) →
        formsAvg χ (w X) (Rpar κ (w X) H) b r y u p I (fun _ => 0) (fun _ => L) (P2 q e)
          (fun _ => k) ≤ 2 := by
      intro I e hIcc hIsub hIcard he
      have h := hMX H b r hv y hy u hu p hp hp1.le (by omega) 2 2 (by norm_num) (by norm_num) (by norm_num)
        (by exact_mod_cast hCc) (fun _ => k) (fun _ => hkd) (fun _ => 0) (fun _ => L)
        (fun _ => ⟨hLsq, hLN.trans hNp⟩) I hIcc hIsub
        (by rw [hIcard]; exact hLsq.trans (by exact_mod_cast hqL))
        (P2 q e) (hTX H b r hv q' hq' b' hb' e (by convert he using 1 <;> simp only [q, L] <;> push_cast <;> ring) p hp1.le)
      have := (abs_le.mp h).2; linarith
    have hqLz : ((q * L : ℕ) : ℤ) ≤ N := by exact_mod_cast hqLN
    -- right piece `(N - qL, N]`, shift `0`
    set Ir : Finset ℤ := Icc ((N : ℤ) - (q * L : ℕ) + 1) N
    have hIr : #Ir = q * L := by simp only [Ir, Int.card_Icc]; omega
    -- left piece `[1-qL, 0]`, shifted to `[1, qL]` by `e = -qL`
    set Il : Finset ℤ := Icc 1 ((q * L : ℕ) : ℤ)
    have hIl : #Il = q * L := by simp only [Il, Int.card_Icc]; omega
    have hqLpos : 0 < q * L := Nat.mul_pos hq1 hL1
    have hRt := piece_le (χ := χ) (FkU d k (w X) X H b r y u) Cp hCp hR1.le y u p hg q L hL1 0 Ir
      (by rw [hIr]; exact hqLpos)
    have hLp := piece_le (χ := χ) (FkU d k (w X) X H b r y u) Cp hCp hR1.le y u p hg q L hL1
      (-((q * L : ℕ) : ℤ)) Il (by rw [hIl]; exact hqLpos)
    have hFr := hFA Ir 0 ⟨_, _, rfl⟩
      (Icc_subset_Icc (by omega) (by exact_mod_cast hNp)) hIr (by simp only [abs_zero]; positivity)
    have hFl := hFA Il (-((q * L : ℕ) : ℤ)) ⟨_, _, rfl⟩
      (Icc_subset_Icc le_rfl (by have : (N : ℤ) ≤ p := by exact_mod_cast hNp
                                 omega)) hIl (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)])
    -- the strip lies in the two pieces
    set A : ℤ → ℝ := fun x => avgL q L (FkU d k (w X) X H b r y u) x ^ 2
    have hA0 : ∀ x, 0 ≤ A x := fun x => sq_nonneg _
    have hsub : strip N q L ⊆ Icc (1 - ((q * L : ℕ) : ℤ)) 0 ∪ Ir := by
      intro x hx
      simp only [strip, U1win, mem_filter, mem_Icc] at hx
      simp only [Ir, mem_union, mem_Icc]
      omega
    have hdisj : Disjoint (Icc (1 - ((q * L : ℕ) : ℤ)) 0) Ir := by
      rw [disjoint_left]; intro x h1 h2; simp only [Ir, mem_Icc] at h1 h2; omega
    have hshift : ∑ x ∈ Icc (1 - ((q * L : ℕ) : ℤ)) 0, A x =
        ∑ x ∈ Il, A (x + -((q * L : ℕ) : ℤ)) := by
      refine Finset.sum_nbij' (fun x => x + ((q * L : ℕ) : ℤ))
        (fun x => x + -((q * L : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Il, mem_Icc] at hx ⊢; omega
      · intro x hx; simp only [Il, mem_Icc] at hx ⊢; omega
      · intro x _; ring
      · intro x _; ring
      · intro x _; congr 1; ring
    have hsum : ∑ x ∈ strip N q L, A x ≤ Cp ^ 2 * (q * L : ℕ) * 2 + Cp ^ 2 * (q * L : ℕ) * 2 := by
      calc ∑ x ∈ strip N q L, A x
          ≤ ∑ x ∈ Icc (1 - ((q * L : ℕ) : ℤ)) 0 ∪ Ir, A x :=
            sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hA0 x
        _ = ∑ x ∈ Il, A (x + -((q * L : ℕ) : ℤ)) + ∑ x ∈ Ir, A (x + 0) := by
            rw [sum_union hdisj, hshift]; simp only [add_zero]
        _ ≤ Cp ^ 2 * #Il * 2 + Cp ^ 2 * #Ir * 2 := by
            gcongr
            · exact hLp.trans (mul_le_mul_of_nonneg_left hFl (by positivity))
            · exact hRt.trans (mul_le_mul_of_nonneg_left hFr (by positivity))
        _ = _ := by rw [hIl, hIr]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    calc (1 / (N : ℝ)) * ∑ x ∈ strip N q L, A x
        ≤ (1 / (N : ℝ)) * (Cp ^ 2 * (q * L : ℕ) * 2 + Cp ^ 2 * (q * L : ℕ) * 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * Cp ^ 2 * (q * L : ℕ) / N := by ring
  -- sum over `(y,u)`
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hYsub : #(yWin (Xp (w X) X) \ D.R15.Ew (w X) X) ≤ #(yWin (Xp (w X) X)) :=
    card_le_card sdiff_subset
  calc ∑ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) N,
          (1 / (N : ℝ)) * ∑ x ∈ strip N q L, avgL q L (FkU d k (w X) X H b r y u) x ^ 2
      ≤ ∑ y ∈ yWin (Xp (w X) X) \ D.R15.Ew (w X) X, ∑ u ∈ uWin (Xp (w X) X) N,
          4 * Cp ^ 2 * (q * L : ℕ) / N :=
        sum_le_sum fun y hy => sum_le_sum fun u hu => hper y hy u hu
    _ = #(yWin (Xp (w X) X) \ D.R15.Ew (w X) X) * #(uWin (Xp (w X) X) N) *
          (4 * Cp ^ 2 * (q * L : ℕ) / N) := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ #(yWin (Xp (w X) X)) * #(uWin (Xp (w X) X) N) * (4 * Cp ^ 2 * (q * L : ℕ) / N) := by
        gcongr
    _ = (4 * Cp ^ 2 * (q * L : ℕ) * #(yWin (Xp (w X) X)) * #(uWin (Xp (w X) X) N)) / N := by
        ring
    _ ≤ (ε * N * Xp (w X) X ^ 2) / N := by
        gcongr
    _ = ε * Xp (w X) X ^ 2 := by field_simp

end H4P.HL.E.R8
