import DigitSums.H1.D1220.B2IIAssembly
import DigitSums.H1.D1220.B3TerminalAssembly

/-!
# D1220.B2 — `Node_IITerminal` split into endpoint cylinders and one interior cylinder

Paper 1 v4.3, proof of `thm:level-signed`, second bullet (l.2050–2081) and the closing lines
(l.2079–2081: "each terminal term is `O(M_f n^{-A'})` once `B` is large; summing as in the proof
of Theorem `thm:level-base` completes the proof"), with the endpoint cells of l.2037–2038
("bad specializations and endpoint cells cost the same by [Shiu1980]").

* **`Node_IITermEndpoint`**: the cylinders of `T` whose top cell is not contained in `[L,R)`
  contribute `≪ N n^{-A}` (Shiu, no cancellation).
* **`Node_IIPerCyl`**: one well-formed cylinder `f` on an interior top cell (coefficient `1`):
  both displays for `ν^♭_II f` are `≪ M_z n^{-A'}`, `M_z = b^{j-2l}`, for every `A'` once `B`
  is large (in terms of `A'` and `K_c`).  This is the per-cylinder statement the paper proves
  (deep cells, the `τ_{2C₀}(q) > n^{B₀}` truncation, `P_{>Q₁}` by the signed Steps 3–4 of
  prop:term-full, `P_{1<q^*≤Q₁} = P(νf) − P(ν^♯f) − P(ν^♭_sm f) − P(ν^♭_I f)`); its further split
  is recorded in `B2IITermSplit_wip.lean`.
* **Proved here**: linearity in the terminal combination and the summation over cylinders,
  `node_IITerminal_of_parts : Node_IITermEndpoint s → Node_IIPerCyl s → Node_IITerminal s`
  (`Σ_f |c_f| ≤ b^{2l} j^{c_T}`, `b^{2l} M_z ≤ b² N`, `A' = A + |c_T|`).
-/

namespace D1220.B2

open SpecB1B5 Finset
open scoped BigOperators Classical
open D1220.B3 (TwCyl termEval TermWF collar)

/-! ## 1. The nodes -/

/-- **`Node_IITermEndpoint`** (l.2037–2038, endpoint cells): the cylinders of a well-formed
terminal combination whose top cell is not contained in `[L, R)` contribute `≪ N n^{-A}` to both
displays for `ν^♭_II`. -/
def Node_IITermEndpoint (s : SW) : Prop :=
  ∀ (b r C0 : ℕ) (ε A Kc cT : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n j : ℕ), 1 ≤ n → ∀ (L R : ℕ), ShellIv b n j ε L R →
      ∀ T : List (ℂ × TwCyl), TermWF b r j (collar b ε j) (Kc * Real.log j) cT T →
        BothLE s b r B C0 ε n
          (termEval b j (collar b ε j)
            (T.filter (fun p => decide (¬ p.2.Interior b j (collar b ε j) L R))))
          (Ico L R) (C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A))

/-- **`Node_IIPerCyl`** (l.2050–2081, "each terminal term is `O(M_f n^{-A'})` once `B` is
large"): one well-formed twisted end-block cylinder `f` on an interior top cell of the shell:
both displays for `ν^♭_II f` are `≪ M_z n^{-A'}`, `M_z = b^{j-2l}` (`M_f ≤ M_z`). -/
def Node_IIPerCyl (s : SW) : Prop :=
  ∀ (b r C0 : ℕ) (ε Kc A' : ℝ), 2 ≤ b → 2 ≤ r → 1 ≤ C0 → 0 < ε → ε < 1 / 100 → 0 < A' →
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ (n j : ℕ), 1 ≤ n → ∀ (L R : ℕ), ShellIv b n j ε L R →
      ∀ f : TwCyl, f.WF b r j (collar b ε j) (Kc * Real.log j) →
        f.Interior b j (collar b ε j) L R →
        BothLE s b r B C0 ε n (f.eval b j (collar b ε j)) (Ico L R)
          (C * ((b ^ (j - 2 * collar b ε j) : ℕ) : ℝ) * (n : ℝ) ^ (-A'))

/-! ## 2. Homogeneity of the functionals -/

theorem deltaDisc_smul (w : ℕ → ℝ) (c : ℂ) (G : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    deltaDisc w (fun m => c * G m) I q a = c * deltaDisc w G I q a := by
  unfold deltaDisc
  beta_reduce
  have h1 : ∀ J : Finset ℕ, ∑ m ∈ J, (w m : ℂ) * (c * G m) = c * ∑ m ∈ J, (w m : ℂ) * G m :=
    fun J => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, h1]
  ring

theorem fam_smul {s : SW} {b r B C0 : ℕ} {ε : ℝ} {n : ℕ} {Φ} (h : Φ ∈ Fam s b r B C0 ε n)
    (c : ℂ) (G : ℕ → ℂ) (I : Finset ℕ) : Φ (fun m => c * G m) I ≤ ‖c‖ * Φ G I := by
  rcases h with ⟨a, Q0, lam, _, rfl⟩ | rfl
  · simp only [wfL]
    simp_rw [deltaDisc_smul]
    rw [← norm_mul, Finset.mul_sum]
    exact le_of_eq (congrArg norm (Finset.sum_congr rfl fun q _ => by ring))
  · simp only [unfL]
    simp_rw [deltaDisc_smul]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => D1220.B3.maxUnitNorm_mul_le q c _

theorem fam_termEval_le {s : SW} {b r B C0 : ℕ} {ε : ℝ} {n : ℕ} {Φ}
    (h : Φ ∈ Fam s b r B C0 ε n) (b' j l : ℕ) (T : List (ℂ × TwCyl)) (I : Finset ℕ) :
    Φ (termEval b' j l T) I ≤ (T.map (fun p => ‖p.1‖ * Φ (p.2.eval b' j l) I)).sum := by
  have hl := (fam_good h).list_le T (fun p m => p.1 * p.2.eval b' j l m) I
  refine le_trans (le_of_eq ?_) (hl.trans (List.sum_le_sum fun p _ => fam_smul h p.1 _ I))
  rfl

/-! ## 3. Assembly -/

/-- **`Node_IITerminal` from the endpoint node and the per-cylinder node.** -/
theorem node_IITerminal_of_parts (s : SW) (hE : Node_IITermEndpoint s)
    (hP : Node_IIPerCyl s) : Node_IITerminal s := by
  intro b r C0 ε A Kc cT hb hr hC0 hε hε1 hA
  obtain ⟨BE, hBE⟩ := hE b r C0 ε A Kc cT hb hr hC0 hε hε1 hA
  obtain ⟨BP, hBP⟩ := hP b r C0 ε Kc (A + |cT|) hb hr hC0 hε hε1 (by positivity)
  refine ⟨max BE BP, fun B hB => ?_⟩
  obtain ⟨CE, hCE, hEb⟩ := hBE B (le_of_max_le_left hB)
  obtain ⟨CP, hCP, hPb⟩ := hBP B (le_of_max_le_right hB)
  refine ⟨CE + CP * (b : ℝ) ^ 2, by positivity, ?_⟩
  intro n j hn L R hsh T hT
  rw [bothLE_iff]
  intro Φ hΦmem
  have hΦ := fam_good hΦmem
  have ⟨hj1, hjn, _, _, _, _⟩ := hsh
  set l := collar b ε j with hl
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set Tint := T.filter (fun p => decide (p.2.Interior b j l L R)) with hTint
  set Tend := T.filter (fun p => decide (¬ p.2.Interior b j l L R)) with hTend
  have hsplit : Φ (termEval b j l T) (Ico L R) ≤
      Φ (termEval b j l Tint) (Ico L R) + Φ (termEval b j l Tend) (Ico L R) := by
    rw [hΦ.congr _ (fun m => termEval b j l Tint m + termEval b j l Tend m) _
      (fun m _ => D1220.B3.termEval_split b j l T (fun f => f.Interior b j l L R) m)]
    exact hΦ.add _ _ _
  have hend : Φ (termEval b j l Tend) (Ico L R) ≤ CE * N * (n : ℝ) ^ (-A) :=
    (bothLE_iff s b r B C0 ε n _ _ _).1 (hEb n j hn L R hsh T hT) Φ hΦmem
  set Mz : ℝ := ((b ^ (j - 2 * l) : ℕ) : ℝ) with hMz
  set PB : ℝ := CP * Mz * (n : ℝ) ^ (-(A + |cT|)) with hPB
  have hint : Φ (termEval b j l Tint) (Ico L R) ≤ (T.map (fun p => ‖p.1‖)).sum * PB := by
    refine (fam_termEval_le hΦmem b j l Tint (Ico L R)).trans ?_
    refine (D1220.B3.list_sum_le_mul Tint (fun p => ‖p.1‖) _ PB (fun p => norm_nonneg _)
      fun p hp => ?_).trans ?_
    · rw [List.mem_filter] at hp
      exact (bothLE_iff s b r B C0 ε n _ _ _).1
        (hPb n j hn L R hsh p.2 (hT.1 p hp.1) (by simpa using hp.2)) Φ hΦmem
    · have hPB0 : 0 ≤ PB := by positivity
      exact mul_le_mul_of_nonneg_right
        (D1220.B3.list_filter_sum_le T _ (fun p => norm_nonneg _) _) hPB0
  have hmass := D1220.B3.termMass_le hT
  have hcells := D1220.B3.cells_mass_le hb hε hε1 j
  have hbjn : ((b ^ j : ℕ) : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Nat.pow_le_pow_right (by omega) hjn
  have hjc : (j : ℝ) ^ cT ≤ (n : ℝ) ^ |cT| := rpow_le_abs hj1 hjn cT
  have hpw : (n : ℝ) ^ |cT| * (n : ℝ) ^ (-(A + |cT|)) = (n : ℝ) ^ (-A) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hB2 : 0 ≤ ((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) := by positivity
  have hnA : 0 ≤ (n : ℝ) ^ (-(A + |cT|)) := by positivity
  have hint' : (T.map (fun p => ‖p.1‖)).sum * PB ≤ CP * (b : ℝ) ^ 2 * N * (n : ℝ) ^ (-A) := by
    have hPB0 : 0 ≤ PB := by positivity
    calc (T.map (fun p => ‖p.1‖)).sum * PB
        ≤ ((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT * PB :=
          mul_le_mul_of_nonneg_right hmass hPB0
      _ = CP * (((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) * Mz) *
            ((j : ℝ) ^ cT * (n : ℝ) ^ (-(A + |cT|))) := by rw [hPB]; ring
      _ ≤ CP * ((b : ℝ) ^ 2 * N) * ((n : ℝ) ^ |cT| * (n : ℝ) ^ (-(A + |cT|))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (hcells.trans (mul_le_mul_of_nonneg_left hbjn (by positivity))) hCP.le)
            (mul_le_mul_of_nonneg_right hjc hnA) (by positivity) (by positivity)
      _ = CP * (b : ℝ) ^ 2 * N * (n : ℝ) ^ (-A) := by rw [hpw]; ring
  calc Φ (termEval b j l T) (Ico L R) ≤ _ := hsplit
    _ ≤ CP * (b : ℝ) ^ 2 * N * (n : ℝ) ^ (-A) + CE * N * (n : ℝ) ^ (-A) :=
        add_le_add (hint.trans hint') hend
    _ = (CE + CP * (b : ℝ) ^ 2) * N * (n : ℝ) ^ (-A) := by ring

end D1220.B2
