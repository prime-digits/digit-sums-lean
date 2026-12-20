import DigitSums.H4P.HL.UR.CubeBox.IntMCQFinal
import DigitSums.H4.GowersCS

/-!
# Duet D (20 Dec), d = 2: `TerminalCfgQ` reduced to an averaged Gowers bound for label products

G3-CORNERS §17 (15.4). `TerminalCfgQ` bounds, for every carry array `κ(ω, ι)`, the grid average
over `φ` of the label-product cube

  `cfgCube(φ) = E_h |E_v Π_ω cpow_ω A_ω(v + ω·h)|`,  `A_ω(y) = Π_ι conj^{ε_ι} f(y + ⌊σ_ι φ⌋ + κ(ω,ι))`.

Here (no `sorry`):
* `labProd` (`A_ω` with carry vector `c = κ(ω, ·)`), `norm_labProd` (`= 1`);
* `cube_family_sq`: the cube of any family, squared, is at most the `(K'+1)`-dimensional Gowers
  inner product of the family (the `H4.cube_carry_sq` proof for a family);
* **`cfgCube_pow_le`**: `cfgCube(φ)^{2^{K'+2}} ≤ ‖A_0‖_{U^{K'+1}}^{2^{K'+1}}` (Gowers–Cauchy–Schwarz
  `H4.gcs`, then all other vertex norms are `≤ 1`): the carry array, the absolute value and all
  vertices but `0` disappear;
* `LabelGowersQ` (OPEN, strictly smaller than `TerminalCfgQ`): the grid average over `φ` of
  `‖Π_ι conj^{ε_ι} f(· + ⌊σ_ι φ⌋ + c_ι)‖_{U^k}^{2^k}` is `≤ C L^{-c}` (`2 ≤ k ≤ Kmax + 1`);
* **`terminalCfgQ_of_labelGowers : LabelGowersQ → TerminalCfgQ`** (PROVED; power mean over the
  grid, exponent `p = 2^{Kmax+2}`);
* the `γ`-guarded forms (`TerminalCfgQ` is false at `γ = 0`, `IntMCQD_Counter`):
  `TerminalCfgQγ`, `LabelGowersQγ`, `TermAvgQγ`, `terminalCfgQγ_of_labelGowersγ`, and
  `mcSingleQ_of_openγ` (the d = 2 assembly with the guarded terminal node).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC

/-- the label product at one cube vertex, with carry vector `c` (`= κ(ω, ·)` in `cfgCube`). -/
noncomputable def labProd (b : ℕ) (γ : ℝ) (Lx : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (c : (Fin q → Bool) → ℕ) (y : ZMod (b ^ Lx)) : ℂ :=
  ∏ ι : Fin q → Bool, conjPow (ε ι)
    (H4.Spec.e (γ * ((Nat.digits b (y + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod (b ^ Lx))
      + (c ι : ZMod (b ^ Lx))).val).sum : ℝ)))

theorem norm_labProd (b : ℕ) (γ : ℝ) (Lx : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (c : (Fin q → Bool) → ℕ) (y : ZMod (b ^ Lx)) :
    ‖labProd b γ Lx σ ε φ c y‖ = 1 := by
  unfold labProd
  rw [norm_prod]
  refine Finset.prod_eq_one fun ι _ => ?_
  rw [norm_conjPow, H4.GCSAux.norm_e']

/-- a Gowers inner product of functions bounded by `1` has norm `≤ 1`. -/
theorem gip_norm_le_one (s L : ℕ) [NeZero L] (F : (Fin s → Bool) → ZMod L → ℂ)
    (hF : ∀ ω y, ‖F ω y‖ ≤ 1) : ‖H4.gip s L F‖ ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  unfold H4.gip
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ x : ZMod L, ∑ h : Fin s → ZMod L, ∏ ω : Fin s → Bool,
      H4.cpow ω (F ω (H4.cvert x h ω))‖ ≤ (L : ℝ) ^ (s + 1) := by
    calc _ ≤ ∑ x : ZMod L, ∑ h : Fin s → ZMod L, (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_))
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by
            rw [H4.GCSAux.norm_cpow]; exact hF _ _
      _ = (L : ℝ) ^ (s + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, Fintype.card_fun,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          push_cast
          ring
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact hsum

theorem gnorm_le_one (s L : ℕ) [NeZero L] (hs : 1 ≤ s) (f : ZMod L → ℂ)
    (hf : ∀ y, ‖f y‖ ≤ 1) : H4.gnorm s L f ≤ 1 := by
  unfold H4.gnorm
  have h0 := (H4.gcube_real_nonneg s L hs f).2
  have h1 : (H4.gcube s L f).re ≤ 1 :=
    (Complex.re_le_norm _).trans (gip_norm_le_one s L _ fun _ y => hf y)
  exact Real.rpow_le_one h0 h1 (by positivity)

theorem gnorm_nonneg' (s L : ℕ) [NeZero L] (hs : 1 ≤ s) (f : ZMod L → ℂ) :
    0 ≤ H4.gnorm s L f := by
  unfold H4.gnorm
  exact Real.rpow_nonneg (H4.gcube_real_nonneg s L hs f).2 _

/-- **PROVED**: the `H4.cube_carry_sq` inequality for a family of functions (one per vertex). -/
theorem cube_family_sq (L K' : ℕ) [NeZero L] (A : (Fin K' → Bool) → ZMod L → ℂ) :
    ((L : ℝ)⁻¹ ^ K' * ∑ hh : Fin K' → ZMod L,
      ‖((L : ℂ))⁻¹ * ∑ x : ZMod L, ∏ ω : Fin K' → Bool, H4.cpow ω (A ω (H4.cvert x hh ω))‖) ^ 2
      ≤ ‖H4.gip (K' + 1) L (fun ω' => A (Fin.tail ω'))‖ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set Pf' : (Fin K' → ZMod L) → ℂ := fun hh =>
    ∑ x : ZMod L, ∏ ω : Fin K' → Bool, H4.cpow ω (A ω (H4.cvert x hh ω)) with hPf'
  have hsplit := H4.GCSAux.gip_split (s := K') (L := L) 0 (fun ω' => A (Fin.tail ω'))
  have hG : ∀ b : Bool, (fun ω : Fin K' → Bool =>
      A (Fin.tail (Fin.insertNth (0 : Fin (K' + 1)) b ω : Fin (K' + 1) → Bool))) = A := by
    intro b; funext ω; rw [Fin.insertNth_zero', Fin.tail_cons]
  simp only [hG] at hsplit
  have hPf : ∀ hh, H4.GCSAux.Pf K' L A hh = Pf' hh := fun hh => rfl
  simp only [hPf, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hsplit
  rw [hsplit]
  have hcard : ((Finset.univ : Finset (Fin K' → ZMod L)).card : ℝ) = (L : ℝ) ^ K' := by
    simp [Finset.card_univ, ZMod.card]
  have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K' → ZMod L)))
    (f := fun hh => ‖Pf' hh‖)
  rw [hcard] at hCS
  have e1 : (L : ℝ)⁻¹ ^ K' * ∑ hh : Fin K' → ZMod L, ‖((L : ℂ))⁻¹ * Pf' hh‖
      = (L : ℝ)⁻¹ ^ (K' + 1) * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ := by
    simp only [norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
    ring
  rw [e1]
  have e2 : ‖((L : ℂ) ^ (K' + 1 + 1))⁻¹ * ∑ hh : Fin K' → ZMod L, ((‖Pf' hh‖ ^ 2 : ℝ) : ℂ)‖
      = (L : ℝ)⁻¹ ^ (K' + 2) * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ ^ 2 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    ring
  push_cast at e2 ⊢
  rw [e2, mul_pow]
  calc ((L : ℝ)⁻¹ ^ (K' + 1)) ^ 2 * (∑ hh : Fin K' → ZMod L, ‖Pf' hh‖) ^ 2
      ≤ ((L : ℝ)⁻¹ ^ (K' + 1)) ^ 2 * ((L : ℝ) ^ K' * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = (L : ℝ)⁻¹ ^ (K' + 2) * ∑ hh : Fin K' → ZMod L, ‖Pf' hh‖ ^ 2 := by
        have hL0 : (L : ℝ) ≠ 0 := hL.ne'
        simp only [inv_pow]
        field_simp
        ring

/-- **PROVED**: per shift parameter, the label-product cube is controlled by the Gowers norm of
the vertex-`0` label product: `cfgCube^2 ≤ ‖A_0‖_{U^{K'+1}}`. -/
theorem cfgCube_sq_le_gnorm (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) [NeZero (b ^ Lx)] :
    cfgCube b hb γ Lx K' σ ε φ κ ^ 2
      ≤ H4.gnorm (K' + 1) (b ^ Lx) (labProd b γ Lx σ ε φ (κ (fun _ => false))) := by
  set A : (Fin K' → Bool) → ZMod (b ^ Lx) → ℂ := fun ω => labProd b γ Lx σ ε φ (κ ω) with hA
  have hcube : cfgCube b hb γ Lx K' σ ε φ κ = ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K' *
      ∑ hh : Fin K' → ZMod (b ^ Lx), ‖(((b ^ Lx : ℕ) : ℂ))⁻¹ * ∑ x : ZMod (b ^ Lx),
        ∏ ω : Fin K' → Bool, H4.cpow ω (A ω (H4.cvert x hh ω))‖ := rfl
  rw [hcube]
  refine (cube_family_sq (b ^ Lx) K' A).trans ?_
  refine (H4.gcs (K' + 1) (b ^ Lx) (by omega) _).trans ?_
  have hle : ∀ ω' : Fin (K' + 1) → Bool, H4.gnorm (K' + 1) (b ^ Lx) (A (Fin.tail ω')) ≤ 1 :=
    fun ω' => gnorm_le_one _ _ (by omega) _ fun y => (norm_labProd _ _ _ _ _ _ _ y).le
  have hnn : ∀ ω' : Fin (K' + 1) → Bool, 0 ≤ H4.gnorm (K' + 1) (b ^ Lx) (A (Fin.tail ω')) :=
    fun ω' => gnorm_nonneg' _ _ (by omega) _
  have hmem : (fun _ => false : Fin (K' + 1) → Bool) ∈ (Finset.univ : Finset _) :=
    Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem]
  have htail : (Fin.tail (fun _ => false : Fin (K' + 1) → Bool)) = (fun _ => false) := rfl
  rw [htail]
  have hrest : ∏ ω' ∈ Finset.univ.erase (fun _ => false : Fin (K' + 1) → Bool),
      H4.gnorm (K' + 1) (b ^ Lx) (A (Fin.tail ω')) ≤ 1 :=
    Finset.prod_le_one₀ (fun ω' _ => hnn ω') fun ω' _ => hle ω'
  calc H4.gnorm (K' + 1) (b ^ Lx) (A fun _ => false) *
        ∏ ω' ∈ Finset.univ.erase (fun _ => false : Fin (K' + 1) → Bool),
          H4.gnorm (K' + 1) (b ^ Lx) (A (Fin.tail ω'))
      ≤ H4.gnorm (K' + 1) (b ^ Lx) (A fun _ => false) * 1 :=
        mul_le_mul_of_nonneg_left hrest (hnn (fun _ => false))
    _ = _ := mul_one _

theorem cfgCube_le_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) : cfgCube b hb γ Lx K' σ ε φ κ ≤ 1 := by
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  have h := cfgCube_sq_le_gnorm b hb γ Lx K' σ ε φ κ
  have h1 := gnorm_le_one (K' + 1) (b ^ Lx) (by omega)
    (labProd b γ Lx σ ε φ (κ (fun _ => false))) fun y => (norm_labProd _ _ _ _ _ _ _ y).le
  have h0 := cfgCube_nonneg b hb γ Lx K' σ ε φ κ
  nlinarith

/-- **PROVED**: `cfgCube(φ)^{2^{K'+2}} ≤ ‖A_0‖_{U^{K'+1}}^{2^{K'+1}}` (as `gcube.re`). -/
theorem cfgCube_pow_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) [NeZero (b ^ Lx)] :
    cfgCube b hb γ Lx K' σ ε φ κ ^ (2 ^ (K' + 2))
      ≤ (H4.gcube (K' + 1) (b ^ Lx) (labProd b γ Lx σ ε φ (κ (fun _ => false)))).re := by
  set g := (H4.gcube (K' + 1) (b ^ Lx) (labProd b γ Lx σ ε φ (κ (fun _ => false)))).re with hg
  have hg0 : 0 ≤ g := (H4.gcube_real_nonneg (K' + 1) (b ^ Lx) (by omega) _).2
  have h := cfgCube_sq_le_gnorm b hb γ Lx K' σ ε φ κ
  have h0 := cfgCube_nonneg b hb γ Lx K' σ ε φ κ
  unfold H4.gnorm at h
  rw [← hg] at h
  have hn : (2 ^ (K' + 1) : ℕ) ≠ 0 := by positivity
  have hexp : ((1 : ℝ) / 2 ^ (K' + 1)) = (((2 ^ (K' + 1) : ℕ) : ℝ))⁻¹ := by push_cast; ring
  rw [hexp] at h
  have h2 := pow_le_pow_left₀ (by positivity) h (2 ^ (K' + 1))
  rw [Real.rpow_inv_natCast_pow hg0 hn, ← pow_mul] at h2
  have e : 2 * 2 ^ (K' + 1) = 2 ^ (K' + 2) := by rw [pow_succ 2 (K' + 1)]; ring
  rwa [e] at h2

/-- **The label-product Gowers bound** (OPEN; strictly smaller than `TerminalCfgQ`: no carry
array, no absolute value, one function): the grid average over the shift parameter of the
`U^k`-norm (`2^k`-th power) of the label product is power-small in `L = b^{Lx}`. Mathematical
route (G3-CORNERS §17 addendum, `IntMCQD` report): `r = |labels| - 1` further Cauchy–Schwarz
steps in the shift variable (generalised von Neumann for the forms `v + ω·h + σ_ι W`, pairwise
independent since `σ` is injective) bound it by a `U^{k+r}`-type norm of `f` with directions
dilated by `σ_ι - σ_ι' ≠ 0`; those directions range over the subgroups `gcd(σ_ι - σ_ι', L)ℤ/L`
(`≤ 2L^{ε₀}`), and digit-sum Gowers norms with one direction in `b^jℤ/L` are those on
`ℤ/(L/b^j)` (low digits split off), so `H4.carry_automaton` gives the decay. -/
def LabelGowersQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  ∀ Kmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ k, 2 ≤ k → k ≤ Kmax + 1 → ∀ Lx : ℕ, ∀ σ : (Fin q → Bool) → ℤ, Function.Injective σ →
    (∀ ι, ((|σ ι| : ℤ) : ℝ) ≤ ((b : ℝ) ^ Lx) ^ ε₀) → ∀ ε : (Fin q → Bool) → ℕ,
    ∀ G : ℕ, 1 ≤ G → ∀ c' : (Fin q → Bool) → ℕ,
      haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
      ((G * b ^ Lx : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (G * b ^ Lx),
        (H4.gcube k (b ^ Lx) (labProd b γ Lx σ ε ((j : ℝ) / G) c')).re
          ≤ C * ((b : ℝ) ^ Lx) ^ (-c)

/-- the per-`(K', Lx, …)` step of the reduction: `cfgCarry^p ≤` the averaged Gowers quantity. -/
theorem cfgCarry_pow_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K' : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (G : ℕ) (hG : 1 ≤ G)
    (κ : (Fin K' → Bool) → (Fin q → Bool) → ℕ) (p : ℕ) (hp : 2 ^ (K' + 2) ≤ p)
    [NeZero (b ^ Lx)] :
    cfgCarry b hb γ Lx K' σ ε G κ ^ p ≤ ((G * b ^ Lx : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (G * b ^ Lx),
        (H4.gcube (K' + 1) (b ^ Lx) (labProd b γ Lx σ ε ((j : ℝ) / G) (κ (fun _ => false)))).re := by
  set N : ℕ := G * b ^ Lx with hN
  have hNpos : 0 < N := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set a : ℕ → ℝ := fun j => cfgCube b hb γ Lx K' σ ε ((j : ℝ) / G) κ with ha
  have hw : ∑ j ∈ Finset.range N, ((N : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hNr.ne']
  have hpm := Real.pow_arith_mean_le_arith_mean_pow (Finset.range N) (fun _ => ((N : ℝ))⁻¹) a
    (fun _ _ => by positivity) hw (fun j _ => cfgCube_nonneg _ _ _ _ _ _ _ _ _) p
  have hcar : cfgCarry b hb γ Lx K' σ ε G κ = ∑ j ∈ Finset.range N, ((N : ℝ))⁻¹ * a j := by
    unfold cfgCarry; rw [Finset.mul_sum]
  rw [hcar]
  refine hpm.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
  have h0 := cfgCube_nonneg b hb γ Lx K' σ ε ((j : ℝ) / G) κ
  have h1 := cfgCube_le_one b hb γ Lx K' σ ε ((j : ℝ) / G) κ
  exact (pow_le_pow_of_le_one h0 h1 hp).trans (cfgCube_pow_le b hb γ Lx K' σ ε _ κ)

/-- **PROVED**: `LabelGowersQ → TerminalCfgQ`. -/
theorem terminalCfgQ_of_labelGowers (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ)
    (h : LabelGowersQ b hb γ q) : TerminalCfgQ b hb γ q := by
  intro Kmax
  obtain ⟨c, hc, ε₀, hε₀, C, hC, H⟩ := h Kmax
  set p : ℕ := 2 ^ (Kmax + 2) with hp
  have hp0 : (0 : ℝ) < p := by positivity
  refine ⟨c / p, div_pos hc hp0, ε₀, hε₀, C ^ ((p : ℝ)⁻¹), Real.rpow_nonneg hC _, ?_⟩
  intro K' hK1 hK2 Lx σ hσ hσb ε G hG κ
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  have hpK : 2 ^ (K' + 2) ≤ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 := cfgCarry_pow_le b hb γ Lx K' σ ε G hG κ p hpK
  have h2 := H (K' + 1) (by omega) (by omega) Lx σ hσ hσb ε G hG (κ (fun _ => false))
  have h3 := h1.trans h2
  set t := cfgCarry b hb γ Lx K' σ ε G κ with ht
  have ht0 : 0 ≤ t := by
    unfold t cfgCarry
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => cfgCube_nonneg _ _ _ _ _ _ _ _ _)
  have hX : (0 : ℝ) < (b : ℝ) ^ Lx := by positivity
  have hpn : (p : ℕ) ≠ 0 := by positivity
  have e1 : t = (t ^ p) ^ ((p : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ht0 hpn).symm
  rw [e1]
  calc (t ^ p) ^ ((p : ℝ)⁻¹) ≤ (C * ((b : ℝ) ^ Lx) ^ (-c)) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg ht0 _) h3 (by positivity)
    _ = C ^ ((p : ℝ)⁻¹) * ((b : ℝ) ^ Lx) ^ (-(c / p)) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
        congr 2
        ring

/-! ### The `γ`-guarded forms (the fix of `IntMCQD_Counter`) -/

/-- the generic-`γ` condition of `H4.terminal_uniform` / `IntMCD.mcSingle_deg3_holds`. -/
def GammaOK (b : ℕ) (γ : ℝ) : Prop := ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z

/-- `TerminalCfgQ`, claimed only for generic `γ` (the corrected node). -/
def TerminalCfgQγ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  GammaOK b γ → TerminalCfgQ b hb γ q

/-- `LabelGowersQ`, claimed only for generic `γ`. -/
def LabelGowersQγ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  GammaOK b γ → LabelGowersQ b hb γ q

/-- `TermAvgQ`, claimed only for generic `γ` (the corrected node). -/
def TermAvgQγ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ) : Prop :=
  GammaOK b γ → TermAvgQ b hb γ q

theorem terminalCfgQγ_of_labelGowersγ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (q : ℕ)
    (h : LabelGowersQγ b hb γ q) : TerminalCfgQγ b hb γ q :=
  fun hγ => terminalCfgQ_of_labelGowers b hb γ q (h hγ)

/-- **App. G, d = 2 assembly with the corrected terminal node** (PROVED, conditional on
`HighMCQ`, `Eq9MCQ`, `BlockDelMCQ`, `TermAvgQγ`; generic `γ` as for `d ≥ 3`). -/
theorem mcSingleQ_of_openγ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (hH : HighMCQ b γ 1 q) (h9 : Eq9MCQ b q) (hbd : BlockDelMCQ b hb γ 1 q)
    (hta : TermAvgQγ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c η :=
  mcSingleQ_of_low b hb γ q (samplingMCQ_holds b hb γ 1 q) hH h9 hbd (hta hγ)

end H4P.HL.UR.DC.IntMCQ

#print axioms H4P.HL.UR.DC.IntMCQ.norm_labProd
#print axioms H4P.HL.UR.DC.IntMCQ.cube_family_sq
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCube_sq_le_gnorm
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCube_le_one
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCube_pow_le
#print axioms H4P.HL.UR.DC.IntMCQ.cfgCarry_pow_le
#print axioms H4P.HL.UR.DC.IntMCQ.terminalCfgQ_of_labelGowers
#print axioms H4P.HL.UR.DC.IntMCQ.terminalCfgQγ_of_labelGowersγ
#print axioms H4P.HL.UR.DC.IntMCQ.mcSingleQ_of_openγ
