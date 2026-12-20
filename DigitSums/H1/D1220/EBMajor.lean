import Mathlib
import DigitSums.H1.D1220.EBRows

/-!
# D1220.EB — concrete major arcs: kernel form and freezing (paper l. 1431–1440)

On the concrete `majorPart w b n C λ = N⁻¹ Σ_k W(k/N) F(k/N) G_λ(−k/N)` (`EBArcs`):

* `majKer w P N v a t = N⁻¹ Σ_{k<N} w(vN(k/N − a/v)/P) e(tk/N)` (the `(v,a)` arc kernel) and
  `majKerT … t = e(−ta/v) majKer … t = N⁻¹ Σ_k w(vN(k/N − a/v)/P) e(t(k/N − a/v))`
  (the paper's `K_v`, before the continuous approximation `K_v(t) = H_v⁻¹ ŵ(t/H_v)`).
* `majorPart_eq_kernel` (identity): `majorPart = Σ_{v≤P} Σ_{(a,v)=1} Σ_{m<N} Σ_{y<N}
  g(m) Λ(y) λ(y) e((y−m)a/v) K_{v,a}(y − m)`  (expansion of `F`, `G_λ`, and `W`).
* Freezing (`m ↦ m_I = Y⌊m/Y⌋`, `Y = b^{⌊n/2⌋}`, paper l. 1440):
  `frozenPart` uses `K_{v,a}(y − m_I)`, `freezePart` the difference; `majorPart_split_freeze`:
  `majorPart = frozenPart + freezePart` (identity).
* `freezeTot`, `frozenTot` (arc totals); `majorTot_le_freeze` : `majorTot ≤ freezeTot + frozenTot`.
* Refined package `NodesHypF`: `d.freeze` pinned to the concrete `freezeTot`; the freezing node
  `Node_FreezeC` is on the concrete object; `Node_MajorSplitF : frozenTot ≤ Σ_η a_η Inner(η)` is
  the remaining character expansion (digitsII (4.2)–(4.8), grouping by `η`).
  `rows_of_nodesF : NodesHypF → rows 4.3 ∧ 4.2`.
-/

open Finset
open scoped BigOperators Classical

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock

/-- `(v,a)` arc kernel `N⁻¹ Σ_{k<N} w(vN(k/N − a/v)/P) e(tk/N)`. -/
def majKer (w : ℝ → ℝ) (P N v a : ℕ) (t : ℤ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ k ∈ range N,
    (w ((v : ℝ) * N * ((k : ℝ) / N - (a : ℝ) / v) / P) : ℂ) * ee ((k : ℝ) * (t : ℝ) / N)

/-- Demodulated kernel `K_{v,a}(t) = N⁻¹ Σ_k w(vN(k/N − a/v)/P) e(t(k/N − a/v))`. -/
def majKerT (w : ℝ → ℝ) (P N v a : ℕ) (t : ℤ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ k ∈ range N,
    (w ((v : ℝ) * N * ((k : ℝ) / N - (a : ℝ) / v) / P) : ℂ) *
      ee ((t : ℝ) * ((k : ℝ) / N - (a : ℝ) / v))

lemma majKer_eq (w : ℝ → ℝ) (P N v a : ℕ) (t : ℤ) :
    majKer w P N v a t = ee ((t : ℝ) * (a : ℝ) / v) * majKerT w P N v a t := by
  unfold majKer majKerT
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ee ((k : ℝ) * (t : ℝ) / N) =
      ee ((t : ℝ) * (a : ℝ) / v) * ee ((t : ℝ) * ((k : ℝ) / N - (a : ℝ) / v)) := by
    rw [← ee_add]; congr 1; ring
  rw [h]; ring

/-- Prime weight `Λ(y) λ(y)`. -/
def lamW {d : ℕ} (lam : DirichletCharacter ℂ d) (y : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt y : ℂ) * lam (y : ZMod d)

lemma distrib5 {β γ δ ε : Type*} (sv : Finset β) (sa : β → Finset γ) (sm : Finset δ)
    (sy : Finset ε) (c : ℂ) (W : β → γ → ℂ) (X : δ → ℂ) (Y : ε → ℂ) :
    c * ((∑ v ∈ sv, ∑ a ∈ sa v, W v a) * ((∑ m ∈ sm, X m) * (∑ y ∈ sy, Y y))) =
      ∑ v ∈ sv, ∑ a ∈ sa v, ∑ m ∈ sm, ∑ y ∈ sy, c * W v a * X m * Y y := by
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma comm5 {κ β γ δ ε : Type*} (sk : Finset κ) (sv : Finset β) (sa : β → Finset γ)
    (sm : Finset δ) (sy : Finset ε) (T : κ → β → γ → δ → ε → ℂ) :
    ∑ k ∈ sk, ∑ v ∈ sv, ∑ a ∈ sa v, ∑ m ∈ sm, ∑ y ∈ sy, T k v a m y =
      ∑ v ∈ sv, ∑ a ∈ sa v, ∑ m ∈ sm, ∑ y ∈ sy, ∑ k ∈ sk, T k v a m y := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]

/-- **Kernel form of the major arcs** (exact). -/
theorem majorPart_eq_kernel (w : ℝ → ℝ) (b n : ℕ) (C : TwCyl) {d : ℕ}
    (lam : DirichletCharacter ℂ d) :
    majorPart w b n C lam =
      ∑ v ∈ Icc 1 (Pn n), ∑ a ∈ (Icc 0 v).filter (fun a => Nat.Coprime a v),
        ∑ m ∈ range (b ^ n), ∑ y ∈ range (b ^ n),
          C.g b m * lamW lam y * majKer w (Pn n) (b ^ n) v a ((m : ℤ) - y) := by
  unfold majorPart majW Glam FT
  simp only [Complex.ofReal_sum]
  rw [Finset.mul_sum]
  simp only [distrib5]
  rw [comm5]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
  unfold majKer lamW
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hD : ee ((k : ℝ) * (((m : ℤ) - y : ℤ) : ℝ) / (b ^ n : ℕ)) =
      ee ((m : ℝ) * ((k : ℝ) / (b ^ n : ℕ))) * ee ((y : ℝ) * -((k : ℝ) / (b ^ n : ℕ))) := by
    rw [← ee_add]; congr 1; push_cast; ring
  rw [hD]; ring

/-! ### Freezing on aligned blocks of length `Y = b^{⌊n/2⌋}` -/

/-- Block length `Y = b^{⌊n/2⌋}`. -/
def Yb (b n : ℕ) : ℕ := b ^ (n / 2)

/-- Frozen point `m_I = Y⌊m/Y⌋` of the aligned block containing `m`. -/
def mI (b n m : ℕ) : ℕ := Yb b n * (m / Yb b n)

/-- Frozen major part: `K_{v,a}(m − y)` replaced by `K_{v,a}(m_I − y)` (the phase `e((m−y)a/v)` kept). -/
def frozenPart (w : ℝ → ℝ) (b n : ℕ) (C : TwCyl) {d : ℕ} (lam : DirichletCharacter ℂ d) : ℂ :=
  ∑ v ∈ Icc 1 (Pn n), ∑ a ∈ (Icc 0 v).filter (fun a => Nat.Coprime a v),
    ∑ m ∈ range (b ^ n), ∑ y ∈ range (b ^ n),
      C.g b m * lamW lam y * (ee ((((m : ℤ) - y : ℤ) : ℝ) * (a : ℝ) / v) *
        majKerT w (Pn n) (b ^ n) v a ((mI b n m : ℤ) - y))

/-- Freezing error. -/
def freezePart (w : ℝ → ℝ) (b n : ℕ) (C : TwCyl) {d : ℕ} (lam : DirichletCharacter ℂ d) : ℂ :=
  ∑ v ∈ Icc 1 (Pn n), ∑ a ∈ (Icc 0 v).filter (fun a => Nat.Coprime a v),
    ∑ m ∈ range (b ^ n), ∑ y ∈ range (b ^ n),
      C.g b m * lamW lam y * (ee ((((m : ℤ) - y : ℤ) : ℝ) * (a : ℝ) / v) *
        (majKerT w (Pn n) (b ^ n) v a ((m : ℤ) - y) -
          majKerT w (Pn n) (b ^ n) v a ((mI b n m : ℤ) - y)))

/-- **Freezing split (exact)**: `Major(λ) = Frozen(λ) + FreezeErr(λ)`. -/
theorem majorPart_split_freeze (w : ℝ → ℝ) (b n : ℕ) (C : TwCyl) {d : ℕ}
    (lam : DirichletCharacter ℂ d) :
    majorPart w b n C lam = frozenPart w b n C lam + freezePart w b n C lam := by
  rw [majorPart_eq_kernel]
  unfold frozenPart freezePart
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
  rw [majKer_eq]; ring

/-- Concrete freezing total. -/
def freezeTot (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) : ℝ :=
  arcTot (fun lam => freezePart w b n C lam) n W0

/-- Concrete frozen major total. -/
def frozenTot (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) : ℝ :=
  arcTot (fun lam => frozenPart w b n C lam) n W0

theorem majorTot_le_freeze (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) :
    majorTot w b n W0 C ≤ freezeTot w b n W0 C + frozenTot w b n W0 C := by
  unfold majorTot freezeTot frozenTot arcTot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (by positivity)
  show ‖majorPart w b n C ψ‖ ≤ ‖freezePart w b n C ψ‖ + ‖frozenPart w b n C ψ‖
  rw [majorPart_split_freeze w b n C ψ, add_comm]
  exact norm_add_le _ _

/-! ### Refined package: freezing concrete -/

/-- Freezing node on the concrete object (paper l. 1440: cost `O(M_f D P³ N^{-1/2} n^{O(1)})`). -/
def Node_FreezeC (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) (C0 : ℝ) : Prop :=
  freezeTot w b n W0 C ≤ Mf b n C * Real.exp (-(n : ℝ) / 80000) * (n : ℝ) ^ C0

/-- Remaining major-arc node: character expansion of the *frozen* major arcs and grouping by `η`
([digitsII (4.2)–(4.8)], l. 1431–1447). -/
def Node_MajorSplitF (d : CMData) (w : ℝ → ℝ) (b n W0 : ℕ) (C : TwCyl) : Prop :=
  frozenTot w b n W0 C ≤ ∑ η ∈ d.etas, d.a η * d.inner η

/-- `NodesHypM'` with the freezing pinned to the concrete `freezeTot`. -/
def NodesHypF : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧ ∃ w : ℝ → ℝ, IsBump w ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → RadMultiple b r0 W0 →
    ∃ Cc C1 C2 T0 : ℝ, 0 ≤ Cc ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ T0 ∧
    ∀ K E : ℝ, 0 < K → 0 < E → ∃ CK : ℝ, 0 ≤ CK ∧ ∃ n0 : ℕ,
      ∀ n : ℕ, n0 ≤ n → 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : DigitSums.H1.EndBlock.TwCyl,
        IsTwEndBlock b n κ r0 C →
        Lit_VinogradovShift w b n Cc ∧ Node_SampledL1 b n C Cc ∧
        Node_FreezeC w b n W0 C (2 * Cc) ∧
        ∃ (d : CMData) (m' : ℕ) (G : ℕ → DigitSums.H1.EndBlock.TwCyl),
          (∀ u, IsSubcell b n r0 m' (G u)) ∧
          (∀ u v, SameInterior n m' (G u) (G v)) ∧ d.Bstar = BstarFam b r0 n m' G ∧
          Node_MajorSplitF d w b n W0 C ∧
          Node_aBound d n C1 ∧ Lit_LeafGood d n K CK ∧ Node_Inner d n (Mf b n C) C2 T0 ∧
          Lit_BadConductor d n E

theorem nodesHypM'_of_F (h : NodesHypF) : NodesHypM' := by
  intro b hb
  obtain ⟨κs, hκs, w, hw, h1⟩ := h b hb
  refine ⟨κs, hκs, w, hw, fun r0 W0 hr0 hcop hW => ?_⟩
  obtain ⟨Cc, C1, C2, T0, hCc, hC1, hC2, hT0, h2⟩ := h1 r0 W0 hr0 hcop hW
  refine ⟨Cc, C1, C2, T0, hCc, hC1, hC2, hT0, fun K E hK hE => ?_⟩
  obtain ⟨CK, hCK, n0, h3⟩ := h2 K E hK hE
  refine ⟨CK, hCK, n0, fun n hn hn1 κ hκ C hC => ?_⟩
  obtain ⟨hV, hL, hFr, d, m', G, hG, hS, hB, hmaj, ha, hgood, hin, hbad⟩ :=
    h3 n hn hn1 κ hκ C hC
  refine ⟨hV, hL, { d with freeze := freezeTot w b n W0 C }, m', G, hG, hS, hB, ?_, hFr, ha,
    hgood, hin, hbad⟩
  show majorTot w b n W0 C ≤ freezeTot w b n W0 C + ∑ η ∈ d.etas, d.a η * d.inner η
  have := majorTot_le_freeze w b n W0 C
  unfold Node_MajorSplitF at hmaj
  linarith

/-- **Rows 4.3 and 4.2 from `NodesHypF`** (minor arcs, digital step, and freezing concrete). -/
theorem rows_of_nodesF (h : NodesHypF) : Spec_BaseEndblockChar ∧ Spec_BaseEndblock :=
  rows_of_nodesM'' (nodesHypM'_of_F h)

end D1220.EB

#print axioms D1220.EB.majorPart_eq_kernel
#print axioms D1220.EB.majorPart_split_freeze
#print axioms D1220.EB.rows_of_nodesF
