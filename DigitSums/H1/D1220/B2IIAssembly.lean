import DigitSums.H1.D1220.B2IINodes
import DigitSums.H1.D1220.B3SamplerAssembly

/-!
# D1220.B2 — assembly `SignedTypeII s ⇐ Node_StructDecomp ∧ TypeIIPieces s`

Paper 1 v4.3, proof of `thm:level-signed`, l.2011 and l.2033–2081, with the shell reduction of
l.1500–1503: the low tail, then the shells `[b^{j-1}, b^j)` with `n - ⌊εn/4⌋ < j ≤ n` (at most
`n` of them); on each shell `F = Σ_E E + E_b + T` (prop:struct-decomp, an identity of digit
functions), and the two displays are subadditive in the test function and in the interval.
-/

namespace D1220.B2

open SpecB1B5 ArithmeticFunction
open scoped BigOperators Classical
open Finset

/-! ## 1. Subadditive functionals -/

/-- A functional of (test function, interval) that is nonnegative, local, subadditive and
additive over partitions of the interval. -/
structure GoodFun (Φ : (ℕ → ℂ) → Finset ℕ → ℝ) : Prop where
  nonneg : ∀ G I, 0 ≤ Φ G I
  congr : ∀ G G' I, (∀ m ∈ I, G m = G' m) → Φ G I = Φ G' I
  add : ∀ G H I, Φ (fun m => G m + H m) I ≤ Φ G I + Φ H I
  zero : ∀ I, Φ (fun _ => 0) I = 0
  split : ∀ (G : ℕ → ℂ) (I : Finset ℕ) (P : ℕ → Prop) (_ : DecidablePred P) (key : ℕ → ℕ)
    (J : Finset ℕ), (∀ m ∈ I, ¬ P m → key m ∈ J) →
    Φ G I ≤ Φ G (I.filter P) + ∑ j ∈ J, Φ G ((I.filter (fun m => ¬ P m)).filter (fun m => key m = j))

theorem goodFun_wf (w : ℕ → ℝ) (W : ℕ) (a : ℤ) (Q0 : ℝ) (lam : ℕ → ℂ) :
    GoodFun (fun G I => wfL w W G I a Q0 lam) where
  nonneg G I := wfL_nonneg w W G I a Q0 lam
  congr G G' I h := wfL_congr w W I a Q0 lam h
  add G H I := wfL_add_le w W G H I a Q0 lam
  zero I := wfL_zero w W I a Q0 lam
  split G I P _ key J hkey := by
    convert wfL_split w W G I a Q0 lam P key J hkey

theorem goodFun_unf (w : ℕ → ℝ) (W : ℕ) (Qt : ℕ) :
    GoodFun (fun G I => unfL w W G I Qt) where
  nonneg G I := unfL_nonneg w W G I Qt
  congr G G' I h := unfL_congr w W I Qt h
  add G H I := unfL_add_le w W G H I Qt
  zero I := unfL_zero w W I Qt
  split G I P _ key J hkey := by
    convert unfL_split w W G I Qt P key J hkey

theorem GoodFun.list_le {Φ : (ℕ → ℂ) → Finset ℕ → ℝ} (hΦ : GoodFun Φ) {β : Type*} (Es : List β)
    (f : β → ℕ → ℂ) (I : Finset ℕ) :
    Φ (fun m => (Es.map (fun e => f e m)).sum) I ≤ (Es.map (fun e => Φ (f e) I)).sum := by
  induction Es with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (hΦ.zero I).le
  | cons e Es ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hΦ.add (f e) _ I).trans (add_le_add le_rfl ih)

/-- The family of functionals in `BothLE`: the `eq:full-level-wf` sums for admissible data and
the `eq:full-level-unfactored` sum. -/
def Fam (s : SW) (b r B C0 : ℕ) (ε : ℝ) (n : ℕ) : Set ((ℕ → ℂ) → Finset ℕ → ℝ) :=
  {Φ | (∃ (a : ℤ) (Q0 : ℝ) (lam : ℕ → ℂ), WFData b C0 n ε a Q0 lam ∧
      Φ = fun G I => wfL (wII s b r B ε n) (radNat (b * r)) G I a Q0 lam) ∨
    Φ = fun G I => unfL (wII s b r B ε n) (radNat (b * r)) G I (Qthird b n ε)}

theorem fam_good {s : SW} {b r B C0 : ℕ} {ε : ℝ} {n : ℕ} {Φ} (h : Φ ∈ Fam s b r B C0 ε n) :
    GoodFun Φ := by
  rcases h with ⟨a, Q0, lam, _, rfl⟩ | rfl
  · exact goodFun_wf _ _ a Q0 lam
  · exact goodFun_unf _ _ _

theorem bothLE_iff (s : SW) (b r B C0 : ℕ) (ε : ℝ) (n : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (X : ℝ) :
    BothLE s b r B C0 ε n G I X ↔ ∀ Φ ∈ Fam s b r B C0 ε n, Φ G I ≤ X := by
  constructor
  · rintro ⟨h1, h2⟩ Φ (⟨a, Q0, lam, hd, rfl⟩ | rfl)
    · exact h1 a Q0 lam hd
    · exact h2
  · intro h
    exact ⟨fun a Q0 lam hd => h _ (Or.inl ⟨a, Q0, lam, hd, rfl⟩), h _ (Or.inr rfl)⟩

/-! ## 2. Arithmetic -/

/-- `n^P j^{-A'} ≤ 2^{A'} n^{-Y}` for `n/2 ≤ j`, `P + Y ≤ A'`. -/
theorem shell_rpow {n j : ℕ} (hn : 1 ≤ n) (hj : (n : ℝ) / 2 ≤ j) {P Y A' : ℝ} (hA' : 0 ≤ A')
    (hPY : P + Y ≤ A') :
    (n : ℝ) ^ P * (j : ℝ) ^ (-A') ≤ (2 : ℝ) ^ A' * (n : ℝ) ^ (-Y) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (j : ℝ) ^ (-A') ≤ ((n : ℝ) / 2) ^ (-A') :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hj (by linarith)
  have h2 : ((n : ℝ) / 2) ^ (-A') = (2 : ℝ) ^ A' * (n : ℝ) ^ (-A') := by
    rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have h3 : (n : ℝ) ^ P * (n : ℝ) ^ (-A') ≤ (n : ℝ) ^ (-Y) := by
    rw [← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hP : 0 ≤ (n : ℝ) ^ P := by positivity
  calc (n : ℝ) ^ P * (j : ℝ) ^ (-A') ≤ (n : ℝ) ^ P * ((2 : ℝ) ^ A' * (n : ℝ) ^ (-A')) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hP
    _ = (2 : ℝ) ^ A' * ((n : ℝ) ^ P * (n : ℝ) ^ (-A')) := by ring
    _ ≤ (2 : ℝ) ^ A' * (n : ℝ) ^ (-Y) := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem rpow_le_abs {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (X : ℝ) :
    (j : ℝ) ^ X ≤ (n : ℝ) ^ |X| := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjn' : (j : ℝ) ≤ n := by exact_mod_cast hjn
  calc (j : ℝ) ^ X ≤ (j : ℝ) ^ |X| := Real.rpow_le_rpow_of_exponent_le hj1 (le_abs_self X)
    _ ≤ (n : ℝ) ^ |X| := Real.rpow_le_rpow (by linarith) hjn' (abs_nonneg X)

theorem rpow_le_abs' {n : ℕ} (hn : 1 ≤ n) (X : ℝ) : (n : ℝ) ^ X ≤ (n : ℝ) ^ |X| :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_abs_self X)

/-! ## 3. One shell -/

/-- **One shell.** For a functional of the family on a shell piece, the decomposition of
`Node_StructDecomp` and the bounds of the pieces give `≪ N n^{-(A+1)}`. -/
theorem shell_bound (s : SW) (hP : TypeIIPiecesHCT s)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d)
    (b r d C0 : ℕ) (ε A : ℝ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hC0 : 1 ≤ C0)
    (hε : 0 < ε) (hε1 : ε < 1 / 100) (hA : 0 < A) :
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ K : ℝ, 0 < K ∧
      ∀ (n j : ℕ), 1 ≤ n →
      ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
        (vs : Fin t → ℤ), Q.totalDegree ≤ d → (∀ i, (Qs i).totalDegree ≤ d) →
      ∀ (L R : ℕ), ShellIv b n j ε L R →
      ∀ Φ ∈ Fam s b r B C0 ε n,
        Φ (polyCellTest b r n t Q Qs vs) (Ico L R) ≤ K * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-(A + 1)) := by
  obtain ⟨D, κs, hD, hκs, hκs1, hSDw⟩ := hSD b r d hb hr hd ε hε hε1
  obtain ⟨w0, hw0, hHigh⟩ := hP.high b r C0 ε hb hr hC0 hε hε1 D κs hD hκs hκs1
  set w := min w0 (1 / 2) with hw
  have hwpos : 0 < w := lt_min hw0 (by norm_num)
  have hw1 : w < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨h, S, b0, NE, hh, hSDA⟩ := hSDw w hwpos hw1
  obtain ⟨Cx, c, hc, BH, hBH⟩ := hHigh w hwpos (min_le_left _ _) h S b0 hh
  obtain ⟨C5, BC, hBC⟩ := hP.cell b r C0 ε hb hr hC0 hε hε1
  set A' : ℝ := A + 1 + |Cx| + |C5| with hA'
  have hA'0 : 0 < A' := by
    have := abs_nonneg Cx; have := abs_nonneg C5; linarith
  obtain ⟨Kc, cT, Cm, hSDB⟩ := hSDA A' hA'0
  obtain ⟨BT, hBT⟩ := hP.term b r C0 ε (A + 1) Kc cT hb hr hC0 hε hε1 (by linarith)
  obtain ⟨C', hC', hpb⟩ := D1220.B3.poly_mul_bpow_le' b hb (|Cx| + |Cm|) c (A + 1) hc
  refine ⟨max (max BH BC) BT, fun B hB => ?_⟩
  obtain ⟨CH, hCH, hHighB⟩ := hBH B (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hB))
  obtain ⟨CC, hCC, hCellB⟩ := hBC B (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hB))
  obtain ⟨CT, hCT, hTermB⟩ := hBT B (le_trans (le_max_right _ _) hB)
  set K : ℝ := (NE : ℝ) * (CH * ((2 : ℝ) ^ A' + C')) + CC * (2 : ℝ) ^ A' + CT with hK
  have h2A : 0 < (2 : ℝ) ^ A' := by positivity
  refine ⟨K, by positivity, ?_⟩
  intro n j hn t Q Qs vs hQ hQs L R hsh Φ hΦmem
  have hΦ := fam_good hΦmem
  obtain ⟨hj1, hjn, hjε, hLj, hLR, hRj⟩ := hsh
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hjhalf : (n : ℝ) / 2 ≤ j := by nlinarith
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set np : ℝ := (n : ℝ) ^ (-(A + 1)) with hnp
  have hnp0 : 0 ≤ np := by positivity
  obtain ⟨nB, Es, l', μz, Eb, T, hlen, hEs, hl2, hlcol, hcb, hμ, hcm, hTwf, hid⟩ :=
    hSDB j hj1 n hjn t Q Qs vs hQ hQs
  set F := polyCellTest b r n t Q Qs vs
  set TE := D1220.B3.termEval b j (D1220.B3.collar b ε j) T
  have hcongr : Φ F (Ico L R) =
      Φ (fun m => (fun m => (Es.map (fun e => e.1 m)).sum + Eb m) m + TE m) (Ico L R) := by
    refine hΦ.congr _ _ _ fun m hm => ?_
    rw [Finset.mem_Ico] at hm
    exact hid m (le_trans hLj hm.1) (lt_of_lt_of_le hm.2 hRj)
  have hshell : ShellIv b n j ε L R := ⟨hj1, hjn, hjε, hLj, hLR, hRj⟩
  -- high parts
  have hE : ∀ e ∈ Es, Φ e.1 (Ico L R) ≤ CH * ((2 : ℝ) ^ A' + C') * N * np := by
    intro e he
    obtain ⟨hcls, hM, hM0, hu, hMu, hMM⟩ := hEs e he
    have hbnd := (bothLE_iff s b r B C0 ε n e.1 (Ico L R) _).1
      (hHighB n j hn nB e.2.1 e.2.2.1 e.2.2.2 e.1 hM hM0 hu hcls L R hshell) Φ hΦmem
    refine hbnd.trans ?_
    have hbc : 0 ≤ (b : ℝ) ^ (-(c * n)) := by positivity
    have h1 : (n : ℝ) ^ Cx * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2)) ≤ (2 : ℝ) ^ A' * np := by
      calc (n : ℝ) ^ Cx * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2))
          ≤ (n : ℝ) ^ |Cx| * (j : ℝ) ^ (-A') :=
            mul_le_mul (rpow_le_abs' hn Cx) hMu (by positivity) (by positivity)
        _ ≤ (2 : ℝ) ^ A' * np := shell_rpow hn hjhalf hA'0.le (by
            have := abs_nonneg C5; linarith)
    have h2 : (n : ℝ) ^ Cx * ((e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n))) ≤ C' * np := by
      calc (n : ℝ) ^ Cx * ((e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n)))
          ≤ (n : ℝ) ^ |Cx| * ((n : ℝ) ^ |Cm| * (b : ℝ) ^ (-(c * n))) := by
            apply mul_le_mul (rpow_le_abs' hn Cx) _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (hMM.trans (rpow_le_abs hj1 hjn Cm)) hbc
        _ = (n : ℝ) ^ (|Cx| + |Cm|) * (b : ℝ) ^ (-(c * n)) := by
            rw [Real.rpow_add (by linarith)]; ring
        _ ≤ C' * np := hpb n hn
    have hnC : 0 ≤ (n : ℝ) ^ Cx := by positivity
    calc CH * (n : ℝ) ^ Cx * N * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2) +
          (e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n)))
        = CH * N * ((n : ℝ) ^ Cx * (e.2.1 * e.2.2.2 ^ ((1 : ℝ) / 2)) +
          (n : ℝ) ^ Cx * ((e.2.1 + e.2.2.1) * (b : ℝ) ^ (-(c * n)))) := by ring
      _ ≤ CH * N * ((2 : ℝ) ^ A' * np + C' * np) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = CH * ((2 : ℝ) ^ A' + C') * N * np := by ring
  have hEsum : Φ (fun m => (Es.map (fun e => e.1 m)).sum) (Ico L R) ≤
      (NE : ℝ) * (CH * ((2 : ℝ) ^ A' + C') * N * np) := by
    refine (hΦ.list_le Es (fun e => e.1) (Ico L R)).trans ?_
    have := List.sum_le_length_nsmul (Es.map (fun e => Φ e.1 (Ico L R)))
      (CH * ((2 : ℝ) ^ A' + C') * N * np) (by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact hE e he)
    rw [List.length_map, nsmul_eq_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity))
  -- bad specializations
  have hEb : Φ Eb (Ico L R) ≤ CC * (2 : ℝ) ^ A' * N * np := by
    have hbnd := (bothLE_iff s b r B C0 ε n Eb (Ico L R) _).1
      (hCellB n j hn l' hl2 hlcol μz Eb hcb L R hshell) Φ hΦmem
    refine hbnd.trans ?_
    have hbj : ((b ^ j : ℕ) : ℝ) ≤ N := by
      have : b ^ j ≤ b ^ n := Nat.pow_le_pow_right (by omega : 0 < b) hjn
      rw [hN]; exact_mod_cast this
    have hj0 : 0 ≤ (j : ℝ) ^ (-A') := by positivity
    calc CC * (n : ℝ) ^ C5 * D1220.B3.cellMass b j l' μz
        ≤ CC * (n : ℝ) ^ |C5| * (N * (j : ℝ) ^ (-A')) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_abs' hn C5) hCC.le)
            (hcm.trans (mul_le_mul_of_nonneg_right hbj hj0)) _ (by positivity)
          -- cellMass is nonnegative
          unfold D1220.B3.cellMass
          exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg (hcb.1 _ _) (by positivity)
      _ = CC * N * ((n : ℝ) ^ |C5| * (j : ℝ) ^ (-A')) := by ring
      _ ≤ CC * N * ((2 : ℝ) ^ A' * np) :=
          mul_le_mul_of_nonneg_left (shell_rpow hn hjhalf hA'0.le (by
            have := abs_nonneg Cx; linarith)) (by positivity)
      _ = CC * (2 : ℝ) ^ A' * N * np := by ring
  -- terminal part
  have hTE : Φ TE (Ico L R) ≤ CT * N * np :=
    (bothLE_iff s b r B C0 ε n TE (Ico L R) _).1
      (hTermB n j hn L R hshell T hTwf) Φ hΦmem
  rw [hcongr]
  have hadd1 := hΦ.add (fun m => (Es.map (fun e => e.1 m)).sum + Eb m) TE (Ico L R)
  have hadd2 := hΦ.add (fun m => (Es.map (fun e => e.1 m)).sum) Eb (Ico L R)
  calc Φ (fun m => (fun m => (Es.map (fun e => e.1 m)).sum + Eb m) m + TE m) (Ico L R)
      ≤ (NE : ℝ) * (CH * ((2 : ℝ) ^ A' + C') * N * np) + CC * (2 : ℝ) ^ A' * N * np +
          CT * N * np := by
        refine hadd1.trans (add_le_add (hadd2.trans (add_le_add hEsum hEb)) hTE)
    _ = K * N * np := by rw [hK]; ring

/-! ## 4. All shells and the tail -/

theorem node_IITailF_of_tail {s : SW} (h : Node_IITail s) : Node_IITailF s := by
  intro b r d C0 ε A hb hr _ hC0 hε hε1 hA
  obtain ⟨B0, hB0⟩ := h b r C0 ε A hb hr hC0 hε hε1 hA
  refine ⟨B0, fun B hB => ?_⟩
  obtain ⟨C, hC, hC'⟩ := hB0 B hB
  exact ⟨C, hC, fun n hn t Q Qs vs _ _ L R hL hLR hR =>
    hC' n hn _ (D1220.B3.norm_polyCellTest_le b r n t Q Qs vs) L R hL hLR hR⟩

/-- **Both displays for `ν^♭_II · F`**, from `Node_StructDecomp`, the tail `Node_IITailF` and the
three remaining pieces. -/
theorem both_of_HCT (s : SW) (hP : TypeIIPiecesHCT s) (htail : Node_IITailF s)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d)
    (b r d C0 : ℕ) (ε A : ℝ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hC0 : 1 ≤ C0)
    (hε : 0 < ε) (hε1 : ε < 1 / 100) (hA : 0 < A) :
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
        (vs : Fin t → ℤ), Q.totalDegree ≤ d → (∀ i, (Qs i).totalDegree ≤ d) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
        BothLE s b r B C0 ε n (polyCellTest b r n t Q Qs vs) (Ico L R)
          (C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)) := by
  obtain ⟨B1, hB1⟩ := htail b r d C0 ε A hb hr hd hC0 hε hε1 hA
  obtain ⟨B2, hB2⟩ := shell_bound s hP hSD b r d C0 ε A hb hr hd hC0 hε hε1 hA
  refine ⟨max B1 B2, fun B hB => ?_⟩
  obtain ⟨C1, hC1, htail⟩ := hB1 B (le_of_max_le_left hB)
  obtain ⟨K, hK, hshellB⟩ := hB2 B (le_of_max_le_right hB)
  refine ⟨C1 + K, by positivity, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR
  rw [bothLE_iff]
  intro Φ hΦmem
  have hΦ := fam_good hΦmem
  have hb1 : 1 < b := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set F : ℕ → ℂ := polyCellTest b r n t Q Qs vs
  set sc : ℕ := ⌊ε * n / 4⌋₊ with hsc
  have hs_le : (sc : ℝ) ≤ ε * n / 4 := Nat.floor_le (by positivity)
  have hsn : sc ≤ n := by
    have : (sc : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hkey : ∀ m ∈ Finset.Ico L R, ¬ (m < b ^ (n - sc)) →
      Nat.log b m + 1 ∈ Finset.Ioc (n - sc) n := by
    intro m hm hX
    rw [Finset.mem_Ico] at hm
    simp only [not_lt] at hX
    have hm0 : m ≠ 0 := by omega
    have h1 : n - sc ≤ Nat.log b m := Nat.le_log_of_pow_le hb1 hX
    have h2 : Nat.log b m < n := Nat.log_lt_of_lt_pow hm0 (by omega)
    rw [Finset.mem_Ioc]; omega
  have hsplit := hΦ.split F (Finset.Ico L R) (fun m => m < b ^ (n - sc)) inferInstance
    (fun m => Nat.log b m + 1) (Finset.Ioc (n - sc) n) hkey
  have hT : Φ F ((Finset.Ico L R).filter (fun m => m < b ^ (n - sc))) ≤
      C1 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) :=
    (bothLE_iff s b r B C0 ε n F _ _).1
      (htail n hn t Q Qs vs hQ hQs L R hL hLR hR) Φ hΦmem
  have hshell : ∀ j ∈ Finset.Ioc (n - sc) n,
      Φ F (((Finset.Ico L R).filter (fun m => ¬ (m < b ^ (n - sc)))).filter
          (fun m => Nat.log b m + 1 = j))
        ≤ K * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-(A + 1)) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hj1 : 1 ≤ j := by omega
    have hjn : j ≤ n := hj.2
    have hPQ : b ^ (j - 1) ≤ b ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have hXP : b ^ (n - sc) ≤ b ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have key_iff : ∀ m, m ≠ 0 → (Nat.log b m + 1 = j ↔ b ^ (j - 1) ≤ m ∧ m < b ^ j) := by
      intro m hm
      have h := Nat.log_eq_iff (b := b) (m := j - 1) (n := m) (Or.inr ⟨hb1, hm⟩)
      rw [Nat.sub_add_cancel hj1] at h
      constructor
      · intro hlog; exact h.1 (by omega)
      · intro hm'; have := h.2 hm'; omega
    set L' := min (max L (b ^ (j - 1))) (b ^ j) with hL'
    set R' := max L' (min R (b ^ j)) with hR'
    have hpiece : ((Finset.Ico L R).filter (fun m => ¬ (m < b ^ (n - sc)))).filter
        (fun m => Nat.log b m + 1 = j) = Finset.Ico L' R' := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico]
      generalize hPv : b ^ (j - 1) = P at *
      generalize hQv : b ^ j = Qv at *
      generalize hXv : b ^ (n - sc) = X at *
      constructor
      · rintro ⟨⟨⟨hLm, hmR⟩, hXm⟩, hk⟩
        have hm0 : m ≠ 0 := by omega
        rw [key_iff m hm0] at hk
        omega
      · rintro ⟨h1, h2⟩
        have hm0 : m ≠ 0 := by omega
        rw [key_iff m hm0]
        omega
    rw [hpiece]
    have hL'1 : b ^ (j - 1) ≤ L' := by
      simp only [hL']; exact le_min (le_max_right _ _) hPQ
    have hL'R' : L' ≤ R' := le_max_left _ _
    have hR'2 : R' ≤ b ^ j := by
      simp only [hR', hL']; exact max_le (min_le_right _ _) (min_le_right _ _)
    have hjR : (n : ℝ) - ε * n / 4 ≤ j := by
      have : ((n - sc : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hj.1
      rw [Nat.cast_sub hsn] at this
      linarith
    exact hshellB n j hn t Q Qs vs hQ hQs L' R' ⟨hj1, hjn, hjR, hL'1, hL'R', hR'2⟩ Φ hΦmem
  have hsum : ∑ j ∈ Finset.Ioc (n - sc) n,
      Φ F (((Finset.Ico L R).filter (fun m => ¬ (m < b ^ (n - sc)))).filter
          (fun m => Nat.log b m + 1 = j))
        ≤ (n : ℝ) * (K * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-(A + 1))) := by
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.sub_le n (n - sc)
  have harith : (n : ℝ) * (K * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-(A + 1))) =
      K * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by
    have : (n : ℝ) ^ (-A) = (n : ℝ) * (n : ℝ) ^ (-(A + 1)) := by
      rw [show (-A) = 1 + (-(A + 1)) by ring, Real.rpow_add hnR, Real.rpow_one]
    rw [this]; ring
  rw [harith] at hsum
  have := add_le_add hT hsum
  calc Φ F (Finset.Ico L R) ≤ _ := hsplit
    _ ≤ C1 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) + K * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := this
    _ = (C1 + K) * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by ring

/-- **Both displays for `ν^♭_II · F`**, from `Node_StructDecomp` and the four pieces. -/
theorem both_of_pieces (s : SW) (hP : TypeIIPieces s)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d)
    (b r d C0 : ℕ) (ε A : ℝ) (hb : 2 ≤ b) (hr : 2 ≤ r) (hd : 1 ≤ d) (hC0 : 1 ≤ C0)
    (hε : 0 < ε) (hε1 : ε < 1 / 100) (hA : 0 < A) :
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (t : ℕ) (Q : MvPolynomial (Fin n) ℤ) (Qs : Fin t → MvPolynomial (Fin n) ℤ)
        (vs : Fin t → ℤ), Q.totalDegree ≤ d → (∀ i, (Qs i).totalDegree ≤ d) →
      ∀ (L R : ℕ), 1 ≤ L → L ≤ R → R ≤ b ^ n →
        BothLE s b r B C0 ε n (polyCellTest b r n t Q Qs vs) (Ico L R)
          (C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)) :=
  both_of_HCT s hP.toHCT (node_IITailF_of_tail hP.tail) hSD b r d C0 ε A hb hr hd hC0 hε hε1 hA

/-- **N_II from the tail and three pieces.** `SignedTypeII s` follows from
`prop:struct-decomp` (`Node_StructDecomp`, shared with the (b3) row), `Node_IITailF` and the three
Type II pieces `TypeIIPiecesHCT`. -/
theorem signedTypeII_of_HCT (s : SW) (hP : TypeIIPiecesHCT s) (htail : Node_IITailF s)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d) : SignedTypeII s := by
  constructor
  · intro b r d C0 ε A hb hr hd hC0 hε hε1 hA
    obtain ⟨B0, hB0⟩ := both_of_HCT s hP htail hSD b r d C0 ε A hb hr hd hC0 hε hε1 hA
    refine ⟨B0, fun B hB => ?_⟩
    obtain ⟨C, hC, h⟩ := hB0 B hB
    refine ⟨C, hC, ?_⟩
    intro n hn t Q Qs vs hQ hQs L R hL hLR hR a ha Q0 lam hQ01 hQ0 hwf
    exact (h n hn t Q Qs vs hQ hQs L R hL hLR hR).1 a Q0 lam ⟨ha, hQ01, hQ0, hwf⟩
  · intro b r d ε A hb hr hd hε hε1 hA
    obtain ⟨B0, hB0⟩ := both_of_HCT s hP htail hSD b r d 1 ε A hb hr hd le_rfl hε hε1 hA
    refine ⟨B0, fun B hB => ?_⟩
    obtain ⟨C, hC, h⟩ := hB0 B hB
    refine ⟨C, hC, ?_⟩
    intro n hn t Q Qs vs hQ hQs L R hL hLR hR
    exact (h n hn t Q Qs vs hQ hQs L R hL hLR hR).2

/-- **N_II from the named pieces.** `SignedTypeII s` (both displays for `ν^♭_II`) follows from
`prop:struct-decomp` (`Node_StructDecomp`, shared with the (b3) row) and the four Type II
pieces. -/
theorem signedTypeII_of_pieces (s : SW) (hP : TypeIIPieces s)
    (hSD : ∀ b r d : ℕ, D1220.B3.Node_StructDecomp b r d) : SignedTypeII s :=
  signedTypeII_of_HCT s hP.toHCT (node_IITailF_of_tail hP.tail) hSD

end D1220.B2
