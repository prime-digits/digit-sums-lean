import DigitSums.H4P.HL.E.R8_Requested

/-!
# Node R8 (Duet E): `lem:majorant-m4`, the forms condition (case (b)) — main file

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, `lem:majorant-m4`, statement l.294–314,
proof l.316–330 (v7.1: l.448–468 / l.470–479). Objects and `MajorantM4` are Duet D's
(`D/R8_Majorant.lean`, REPORTED). Consumers in R15 (`D/R15_Contradiction.lean`):
`SecondMoment` (via D's `GoodBound` + `ExcSecondMoment`, `D/R8_SecondMoment.lean`),
`BoundaryStrip` (l.407 of v7.3), and the admissibility used by R9's `TransferT1`.

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## Sub-node plan (each paper step ↦ one Lean statement)

| node  | paper (v7.3)            | Lean                                                         | status |
|-------|-------------------------|--------------------------------------------------------------|--------|
| R8.0  | l.295–303 objects       | D: `ChiAdm`, `nuW`, `muP`, `wrapN`, `boxM`, `TZForms`, `formsAvg`, `MajorantM4` | REPORTED (D) |
| R8.1  | l.317 `|E_w^cont| = o(X')` | C3/R7: `card_EwCont_le`                                   | REPORTED (C3) |
| R8.2  | l.317 pointwise domination | D: `lamTilde_le_nuW'`; in R15's objects `E/R8_GoodBound.lean`: `abs_LtZ_le`, `abs_fZ_le`, `pair_le`, `slotDom_of`, `abs_Phi_le` | PROVED (compiled) |
| R8.3  | l.314 last clause (μ-products ↦ ν-products) | `prod_muP_eq`, `formsAvg_eq`, `majorantM4_of_nuForms` (here) | PROVED (compiled) |
| R8.4  | l.317–323 wraparound freezing, sieve expansion, CRT, remainder `R^{8L}(log R)^{2L}(H_*')^{-3/8}` | `SieveReduction` (here) | OPEN (paper's own) |
| R8.5  | l.325 local factors `ω_p` (singletons `1/p`, pair defects `O(p^{-2})` off an exceptional set with `∑ 1/p → 0`) | `LocalFactors` (here) | OPEN (paper's own) |
| R8.6  | l.325–329 Mellin/GY main term `= 1 + o(1)` | `Requested.GYMainTerm` (`E/R8_Requested.lean`) | NEW INPUT REQUEST |
| R8.6' | l.296 parameter sizes (`R → ∞`, `w ≤ log log R`) | `ParamFacts` (here) | OPEN (elementary) |
| R8.7  | assembly of the forms condition | `nuForms_of`, `Requested.mainTermUnif_of`, `Requested.majorantM4_of_steps` (here) | PROVED (compiled), CONDITIONAL on R8.4, R8.5, R8.6, R8.6' |
| R8.8a | l.389 `|Φ(y,u)| ≤ C_1` for `y ∉ E` (R15's `GoodBound`) | `E/R8_GoodBound.lean`: `goodBound_of_majorantM4` | PROVED (compiled), CONDITIONAL on `MajorantM4`, `GBParams`, `SystemTZ` (both OPEN, elementary) |
| R8.8b | l.407 boundary strip (R15's `BoundaryStrip`) | `E/R8_Strip.lean`: `boundaryStripLe_of_majorantM4`, `boundaryStrip_at` | PROVED (compiled), CONDITIONAL on `MajorantM4`, `GBParams`, `Strip2TZ`, `StripParams`; only for `b' ≤ B_Pel` (see FINDINGS) |
| R8.9  | l.384 the `y ∈ E` second moment from the same proof | `MajorantExc` (here), `E/R8_SecondMoment.lean`: `secondMoment_of_R8` | OPEN (`MajorantExc`, `ZeroShift`, `MeanSqExp`); assembly PROVED (compiled); `MajorantExc` now reduced to OPEN `SieveReductionAll`, `GYUpperLocal` in `R8b_Chain`; `ZeroShift`, `MeanSqExp` proved in `R8b_Exc` |

## Paper findings recorded while writing this file

* (gap, l.319) "the local density `β(D_tot)` … is completely independent of `t` and of all
  constant terms": `β` is independent of `t` and of a *common* shift of the constant terms,
  but not of the *relative* constant terms (two forms `x + P_i(m) + e`, `x + P_i(m) + e'` have
  `ω_p = 1/p` or `0` according as `p ∣ e - e'`; this is exactly the `p ∣ y` phenomenon, and the
  wrap integers `c_i N_TZ` also enter the relative constants). What the proof needs, and what
  `SieveReduction`/`MainTermUnif` below state, is that the main-term estimate is uniform in the
  wrap integers `c`.
* (missing citation / gap, l.325) the passage from the local-density bounds to
  `G = 1 + O(w^{-1/2} + (log w)^{-1})` with exceptional primes `> w` is asserted, and the
  published GY statement cited (GT10 App. D) has fixed coefficient height; see the request.
* (gap, l.325) for `|V| = 2`, forms `x + P_i(m)`, `x + P_{i'}(m)`: `ω_p(V) = p^{-1} Pr_m[(P_i -
  P_{i'})(m) ≡ const]`, which is `O_d(p^{-2})` by Schwartz–Zippel (not `p^{-2} + O(p^{-3})`);
  so the defect is `O_d(p^{-2})` as claimed, but the claim needs `p` not to divide *some*
  non-constant coefficient of `P_i - P_{i'}` (not "a" coefficient): fine as written if read so.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R8

/-! ## The hypotheses of the lemma on one system -/

/-- The hypotheses of `lem:majorant-m4` (l.307–312) on one system, apart from the condition on
`y` (which differs between `MajorantM4` and `MajorantExc`). -/
structure SysOK (d : ℕ) (Lmax Cc κ : ℝ) (w : ℕ) (X : ℝ) (H : ℕ) (u : ℤ) (Ntz : ℕ) {L m : ℕ}
    (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
    (P : Fin L → MvPolynomial (Fin m) ℤ) : Prop where
  hu : u ∈ uWin (Xp w X) (Ns d w H)
  hN : Ntz.Prime
  hN8 : 8 * Ns d w H ≤ Ntz
  hN16 : Ntz ≤ 16 * Ns d w H
  hL1 : 1 ≤ L
  hL : (L : ℝ) ≤ Lmax
  hm1 : 1 ≤ m
  hm : (m : ℝ) ≤ Cc
  hjj : ∀ i, jj i ≤ d
  hM : ∀ a, (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ M a ∧ M a ≤ Ntz
  hI : ∃ a₁ a₂ : ℤ, I = Icc a₁ a₂
  hIsub : I ⊆ Icc 1 (Ntz : ℤ)
  hIcard : (2 * (Hp w H : ℝ)) ^ (1 / 2 : ℝ) ≤ (#I : ℝ)
  hP : TZForms d (Apar κ w ^ Cc) Ntz t M P

/-! ## R8.3: products of `μ` are averages of products of `ν` -/

/-- The `ν`-factor indexed by `a = (i, s)`: `ν_{j_i}(u + ψ_i(x,m) mod N_TZ + s·y)`. -/
noncomputable def nuAt {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (P : Fin L → MvPolynomial (Fin m) ℤ) (jj : Fin L → ℕ) (x : ℤ) (mv : Fin m → ℤ)
    (a : Fin L × Bool) : ℝ :=
  nuW χ w R (bJ b r (jj a.1))
    (u + wrapN Ntz (x + MvPolynomial.eval mv (P a.1)) + (if a.2 then y else 0))

/-- `E_{x∈I} E_{m∈t+∏[M_a]} ∏_{a∈S} ν_a` (the "product of `ν(·)` and `ν(·+y)` factors" of
l.314). -/
noncomputable def nuAvg {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) (S : Finset (Fin L × Bool)) : ℝ :=
  (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) *
    ∑ x ∈ I, ∑ mv ∈ boxM t M, ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a

theorem prod_muP_eq {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (P : Fin L → MvPolynomial (Fin m) ℤ) (jj : Fin L → ℕ) (x : ℤ) (mv : Fin m → ℤ) :
    ∏ i, muP χ w R (bJ b r (jj i)) y (u + wrapN Ntz (x + MvPolynomial.eval mv (P i))) =
      (1 / 4 : ℝ) ^ L * ∑ S ∈ (univ : Finset (Fin L × Bool)).powerset,
        ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a := by
  classical
  have h1 : ∀ i : Fin L,
      muP χ w R (bJ b r (jj i)) y (u + wrapN Ntz (x + MvPolynomial.eval mv (P i))) =
        (1 / 4 : ℝ) * ∏ s : Bool, (1 + nuAt χ w R b r y u Ntz P jj x mv (i, s)) := by
    intro i
    rw [Fintype.prod_bool]
    simp only [nuAt, muP, if_true, Bool.false_eq_true, if_false, add_zero, ite_true, ite_false]
    ring
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,
    ← Fintype.prod_prod_type (f := fun a => 1 + nuAt χ w R b r y u Ntz P jj x mv a),
    Finset.prod_one_add]

/-- **R8.3.** `E ∏_i μ_i = 4^{-L} ∑_{S ⊆ [L]×{0,1}} E ∏_{a∈S} ν_a`. -/
theorem formsAvg_eq {L m : ℕ} (χ : ℝ → ℝ) (w : ℕ) (R : ℝ) (b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (I : Finset ℤ) (t : Fin m → ℤ) (M : Fin m → ℕ) (P : Fin L → MvPolynomial (Fin m) ℤ)
    (jj : Fin L → ℕ) :
    formsAvg χ w R b r y u Ntz I t M P jj =
      (1 / 4 : ℝ) ^ L * ∑ S ∈ (univ : Finset (Fin L × Bool)).powerset,
        nuAvg χ w R b r y u Ntz I t M P jj S := by
  classical
  unfold formsAvg nuAvg
  simp only [prod_muP_eq]
  set c : ℝ := (1 / (#I : ℝ)) * (1 / (#(boxM t M) : ℝ)) with hc
  set PS := (univ : Finset (Fin L × Bool)).powerset with hPS
  calc c * ∑ x ∈ I, ∑ mv ∈ boxM t M,
        (1 / 4 : ℝ) ^ L * ∑ S ∈ PS, ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a
      = (1 / 4 : ℝ) ^ L * (c * ∑ x ∈ I, ∑ mv ∈ boxM t M, ∑ S ∈ PS,
          ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a) := by
        simp_rw [← Finset.mul_sum]; ring
    _ = (1 / 4 : ℝ) ^ L * (c * ∑ S ∈ PS, ∑ x ∈ I, ∑ mv ∈ boxM t M,
          ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a) := by
        congr 2
        calc ∑ x ∈ I, ∑ mv ∈ boxM t M, ∑ S ∈ PS, ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a
            = ∑ x ∈ I, ∑ S ∈ PS, ∑ mv ∈ boxM t M,
                ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = (1 / 4 : ℝ) ^ L * ∑ S ∈ PS, c * ∑ x ∈ I, ∑ mv ∈ boxM t M,
          ∏ a ∈ S, nuAt χ w R b r y u Ntz P jj x mv a := by
        rw [Finset.mul_sum]

theorem quarter_pow_mul_card (L : ℕ) :
    (1 / 4 : ℝ) ^ L * (#((univ : Finset (Fin L × Bool)).powerset) : ℝ) = 1 := by
  rw [Finset.card_powerset, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  push_cast
  rw [show L * 2 = 2 * L by ring, pow_mul, ← mul_pow]
  norm_num

/-- If every `ν`-product average is within `ε` of `1`, so is the `μ`-product average. -/
theorem abs_formsAvg_sub_one_le {L m : ℕ} {χ : ℝ → ℝ} {w : ℕ} {R : ℝ} {b r : ℕ} {y u : ℤ}
    {Ntz : ℕ} {I : Finset ℤ} {t : Fin m → ℤ} {M : Fin m → ℕ}
    {P : Fin L → MvPolynomial (Fin m) ℤ} {jj : Fin L → ℕ} (ε : ℝ)
    (h : ∀ S : Finset (Fin L × Bool), |nuAvg χ w R b r y u Ntz I t M P jj S - 1| ≤ ε) :
    |formsAvg χ w R b r y u Ntz I t M P jj - 1| ≤ ε := by
  classical
  rw [formsAvg_eq]
  set PS := (univ : Finset (Fin L × Bool)).powerset with hPS
  have hcard := quarter_pow_mul_card L
  rw [← hPS] at hcard
  have e : (1 / 4 : ℝ) ^ L * ∑ S ∈ PS, nuAvg χ w R b r y u Ntz I t M P jj S - 1 =
      (1 / 4 : ℝ) ^ L * ∑ S ∈ PS, (nuAvg χ w R b r y u Ntz I t M P jj S - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub, hcard]
  have h4 : (0 : ℝ) < (1 / 4 : ℝ) ^ L := by positivity
  rw [e, abs_mul, abs_of_pos h4]
  calc (1 / 4 : ℝ) ^ L * |∑ S ∈ PS, (nuAvg χ w R b r y u Ntz I t M P jj S - 1)|
      ≤ (1 / 4 : ℝ) ^ L * ∑ _S ∈ PS, ε := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => h S)
    _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard, one_mul]

/-- The forms condition for every product of `ν`-factors (l.314, last clause), uniformly. -/
def NuForms (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (P : Fin L → MvPolynomial (Fin m) ℤ),
      SysOK d Lmax Cc κ (w X) X H u Ntz jj t M I P →
      ∀ S : Finset (Fin L × Bool),
        |nuAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj S - 1| ≤ ε

/-- **R8.3: `MajorantM4` from the `ν`-product forms condition.** -/
theorem majorantM4_of_nuForms {d : ℕ} {η Lmax Cc κ : ℝ} {χ : ℝ → ℝ} {w : ℝ → ℕ}
    (h : NuForms d η Lmax Cc κ χ w) : MajorantM4 d η Lmax Cc κ χ w := by
  intro ε hε
  filter_upwards [h ε hε] with X hX
  intro H b r hval y hy u hu Ntz hNp hN8 hN16 L m hL1 hL hm1 hm jj hjj t M hM I hI hIsub
    hIcard P hP
  exact abs_formsAvg_sub_one_le ε
    (hX H b r hval y hy u Ntz L m jj t M I P
      ⟨hu, hNp, hN8, hN16, hL1, hL, hm1, hm, hjj, hM, hI, hIsub, hIcard, hP⟩)

/-! ## R8.4–R8.6: sieve reduction, local factors, main term -/

/-- The lifted form `L_a(x, m) = W(u + x + P_i(m) - c_i N_TZ + s·y) + b_{j_i}` (l.319), with wrap
integers `c`, reduced mod `p`. -/
noncomputable def formModP {L m : ℕ} (p : ℕ) (w b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (P : Fin L → MvPolynomial (Fin m) ℤ) (jj : Fin L → ℕ) (c : Fin L → ℤ) (a : Fin L × Bool)
    (xm : ZMod p × (Fin m → ZMod p)) : ZMod p :=
  ((primorial w : ℤ) : ZMod p) *
      (((u + (if a.2 then y else 0) - c a.1 * Ntz : ℤ) : ZMod p) + xm.1 +
        MvPolynomial.eval xm.2 (MvPolynomial.map (Int.castRingHom (ZMod p)) (P a.1))) +
    ((bJ b r (jj a.1) : ℤ) : ZMod p)

open scoped Classical in
/-- The local density `ω_p(V) = E_{(x,m) ∈ (ℤ/p)^{1+m}} ∏_{a∈V} 1_{p ∣ L_a(x,m)}` (l.325) of the
sub-system `S` at wrap integers `c`. -/
noncomputable def omegaSys {L m : ℕ} (w b r : ℕ) (y u : ℤ) (Ntz : ℕ)
    (P : Fin L → MvPolynomial (Fin m) ℤ) (jj : Fin L → ℕ) (c : Fin L → ℤ)
    (S : Finset (Fin L × Bool)) (p : ℕ) (V : Finset S) : ℝ :=
  if h : p = 0 then 0 else
    haveI : NeZero p := ⟨h⟩
    (#(univ.filter fun xm : ZMod p × (Fin m → ZMod p) =>
        ∀ a ∈ V, formModP p w b r y u Ntz P jj c a.1 xm = 0) : ℝ) / (p : ℝ) ^ (m + 1)

/-- **R8.4 (paper's own, l.317–323; OPEN).** Wraparound freezing on `T = ⌊(H_*')^{1/8}⌋`-cells
(exceptional cells cost `O(A^C T^{-1} X^ε)` by the divisor bound), expansion of the `ν`'s into
the enveloping sieve, CRT for the box counts, and the remainder
`O(R^{8L}(log R)^{2L}(H_*')^{1/8}/(H_*')^{1/2}) = o(1)` (`8κL ≤ 1/4`, D's
`sieve_remainder_exponent`): if the GY main term is within `δ` of `1` for all wrap integers,
then the `ν`-average is within `δ + ε`. -/
def SieveReduction (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (P : Fin L → MvPolynomial (Fin m) ℤ),
      SysOK d Lmax Cc κ (w X) X H u Ntz jj t M I P →
      ∀ (S : Finset (Fin L × Bool)) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
        (∀ c : Fin L → ℤ,
          |GYSum χ (Rpar κ (w X) H) (w X) (omegaSys (w X) b r y u Ntz P jj c S) - 1| ≤ δ) →
        |nuAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj S - 1| ≤ δ + ε

/-- **R8.5 (paper's own, l.325; OPEN).** The local densities of every sub-system satisfy the GY
hypotheses, with an exceptional set (primes `> w` dividing `y` or a fixed non-zero non-constant
coefficient of some `P_i - P_{i'}`) whose `∑ 1/p ≤ w^{-1/2} + O(1/log w) → 0`. -/
def LocalFactors (d : ℕ) (η Lmax Cc κ : ℝ) (w : ℝ → ℕ) : Prop :=
  ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (P : Fin L → MvPolynomial (Fin m) ℤ),
      SysOK d Lmax Cc κ (w X) X H u Ntz jj t M I P →
      ∀ (S : Finset (Fin L × Bool)) (c : Fin L → ℤ),
        GYLocal (w X) K δ (omegaSys (w X) b r y u Ntz P jj c S)

/-- **R8.6' (elementary; OPEN).** `w ≥ w₀`, `R ≥ R₀` and `w ≤ log log R` for large `X` (from
`w → ∞`, `W ≤ (log log X)^{1/100}`, `R = (H_*')^κ ≥ X^{κη/2}`). -/
def ParamFacts (d : ℕ) (η κ : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ (w₀ : ℕ) (R₀ : ℝ), EvU d η w fun X H _b _r =>
    w₀ ≤ w X ∧ R₀ ≤ Rpar κ (w X) H ∧ (w X : ℝ) ≤ Real.log (Real.log (Rpar κ (w X) H))

/-- The GY main term is `1 + o(1)` uniformly (the output of R8.5 + R8.6). -/
def MainTermUnif (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X,
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (P : Fin L → MvPolynomial (Fin m) ℤ),
      SysOK d Lmax Cc κ (w X) X H u Ntz jj t M I P →
      ∀ (S : Finset (Fin L × Bool)) (c : Fin L → ℤ),
        |GYSum χ (Rpar κ (w X) H) (w X) (omegaSys (w X) b r y u Ntz P jj c S) - 1| ≤ δ

/-- **R8.7 (assembly).** The `ν`-forms condition from R8.4 and the uniform main term. -/
theorem nuForms_of {d : ℕ} {η Lmax Cc κ : ℝ} {χ : ℝ → ℝ} {w : ℝ → ℕ}
    (hSR : SieveReduction d η Lmax Cc κ χ w) (hMT : MainTermUnif d η Lmax Cc κ χ w) :
    NuForms d η Lmax Cc κ χ w := by
  intro ε hε
  have hδ : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  filter_upwards [hSR (ε / 2) (by linarith), hMT (min (ε / 2) 1) hδ] with X hS hT
  intro H b r hval y hy u Ntz L m jj t M I P hsys S
  have h := hS H b r hval y hy u Ntz L m jj t M I P hsys S (min (ε / 2) 1) hδ.le
    (min_le_right _ _) (fun c => hT H b r hval y hy u Ntz L m jj t M I P hsys S c)
  have : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  linarith

/-! ## R8.9: the extension used for the exceptional shifts (l.384) -/

/-- **R8.9 (paper's own claim, l.384: "the same proof therefore bounds this average by
`≪ e^{c_d S(y)}` for every `y ≠ 0`"; OPEN).** -/
def MajorantExc (d : ℕ) (η Lmax Cc κ : ℝ) (χ : ℝ → ℝ) (w : ℝ → ℕ) : Prop :=
  ∃ C c : ℝ, EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X), y ≠ 0 →
    ∀ (u : ℤ) (Ntz L m : ℕ) (jj : Fin L → ℕ) (t : Fin m → ℤ) (M : Fin m → ℕ) (I : Finset ℤ)
      (P : Fin L → MvPolynomial (Fin m) ℤ),
      SysOK d Lmax Cc κ (w X) X H u Ntz jj t M I P →
        formsAvg χ (w X) (Rpar κ (w X) H) b r y u Ntz I t M P jj ≤
          C * Real.exp (c * SwR (w X) y.natAbs)

namespace Requested

/-- **R8.7, CONDITIONAL on the NEW INPUT REQUEST `GYMainTerm`** (and on R8.5, R8.6'). -/
theorem mainTermUnif_of (hGY : GYMainTerm) {d : ℕ} {η Lmax Cc κ : ℝ} {χ : ℝ → ℝ}
    {w : ℝ → ℕ} (hχ : ChiAdm χ) (hLF : LocalFactors d η Lmax Cc κ w)
    (hPF : ParamFacts d η κ w) : MainTermUnif d η Lmax Cc κ χ w := by
  obtain ⟨K, hK⟩ := hLF
  intro δ hδ
  obtain ⟨δ₀, hδ₀, w₀, R₀, hGYc⟩ := hGY (2 * ⌈Lmax⌉₊) χ hχ K δ hδ
  filter_upwards [hK δ₀ hδ₀, hPF w₀ R₀] with X hKX hPX
  intro H b r hval y hy u Ntz L m jj t M I P hsys S c
  obtain ⟨hw₀, hR₀, hll⟩ := hPX H b r hval
  have hLc : L ≤ ⌈Lmax⌉₊ := by
    have h1 : (L : ℝ) ≤ (⌈Lmax⌉₊ : ℝ) := hsys.hL.trans (Nat.le_ceil Lmax)
    exact_mod_cast h1
  have hcard : Fintype.card S ≤ 2 * ⌈Lmax⌉₊ := by
    rw [Fintype.card_coe]
    calc #S ≤ Fintype.card (Fin L × Bool) := Finset.card_le_univ S
      _ = L * 2 := by simp
      _ ≤ 2 * ⌈Lmax⌉₊ := by omega
  exact hGYc (w X) hw₀ (Rpar κ (w X) H) hR₀ hll S hcard _
    (hKX H b r hval y hy u Ntz L m jj t M I P hsys S c)

/-- **`lem:majorant-m4`, case (b) (`MajorantM4`), CONDITIONAL** on the NEW INPUT REQUEST
`GYMainTerm` (R8.6) and on the paper's own open steps R8.4 (`SieveReduction`), R8.5
(`LocalFactors`) and R8.6' (`ParamFacts`). -/
theorem majorantM4_of_steps (hGY : GYMainTerm) {d : ℕ} {η Lmax Cc κ : ℝ} {χ : ℝ → ℝ}
    {w : ℝ → ℕ} (hχ : ChiAdm χ) (hSR : SieveReduction d η Lmax Cc κ χ w)
    (hLF : LocalFactors d η Lmax Cc κ w) (hPF : ParamFacts d η κ w) :
    MajorantM4 d η Lmax Cc κ χ w :=
  majorantM4_of_nuForms (nuForms_of hSR (mainTermUnif_of hGY hχ hLF hPF))

end Requested

end H4P.HL.E.R8
