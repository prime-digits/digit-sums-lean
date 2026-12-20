import DigitSums.H4P.HL.UR.CubeBox.Q11843Bridge

/-!
# G1 of the App. G plan: the Fejér cube cut into fixed offsets

`PureDigitCubeRest` (Q11843Bridge) asks for Fejér-weighted local `q`-cubes.  Here the cube is cut
into fixed offset vectors `s : Fin q → ℤ`.  When the `2^q` corner offsets `ω·s` are distinct
(`NonDeg s`), the inner cube sum is a *signed corner sum* `cornerSum` — the plain sum of the
difference basis with one corner replaced by `2^q` corners at distinct offsets `≤ X^η`.  The
degenerate offset vectors carry Fejér mass `≤ 4^q / J` (`degMass_le`).

* `MCSingle`, `MCPair`: the fixed-offset bounds (savings before `P`);
* `PureDigitCubeRestMC`: `MCSingle`/`MCPair` for `d ≥ 2`, `NonResPair` (Fejér form) for `d = 1`
  (fixed offsets are false for linear `P`: offsets `{0,1,2,3}`, base 2, give `|mean| ≈ 0.995`,
  `scripts/mctest.py`);
* `pureDigitCubeRest_of_mc : PureDigitCubeRestMC → PureDigitCubeRest` (proved).
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC.MultiCorner

open H4P.HL.UR.DC H4P.HL.UR.DC.CubeBox

/-- Corner offset `ω·s = ∑_{j : ω j} s j`. -/
def cornerOff {q : ℕ} (s : Fin q → ℤ) (ω : Fin q → Bool) : ℤ :=
  ∑ j : Fin q, if ω j then s j else 0

/-- Non-degenerate offset vector: the `2^q` corner offsets are distinct. -/
def NonDeg {q : ℕ} (s : Fin q → ℤ) : Prop := Function.Injective (cornerOff s)

noncomputable instance {q : ℕ} (s : Fin q → ℤ) : Decidable (NonDeg s) := Classical.dec _

/-- Signed corner sum `∑_{lo ≤ y < hi} ∏_ω C^{|ω|} F(a + y + ω·s)`. -/
noncomputable def cornerSum (F : ℕ → ℂ) {q : ℕ} (a : ℕ) (s : Fin q → ℤ) (lo hi : ℤ) : ℂ :=
  ∑ y ∈ Ico lo hi, ∏ ω : Fin q → Bool, conjPow (cubeWeight ω) (F (a + (y + cornerOff s ω).toNat))

/-- `x ↦ e(γ s_b(P(kx)))`. -/
noncomputable def digF (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k : ℕ) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ))

/-- `x ↦ e(γ s_b(P(k₁x)) − γ s_b(P(k₂x)))`. -/
noncomputable def digF2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) - γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ))

/-- **Fixed-offset single bound** (savings `c, η` before `P`): for every non-degenerate offset
vector with entries `≤ X^η`, the signed corner sum over all bases whose corners lie in
`[a, a + Y) ⊆ [X, 2X]` is `≤ C X^{1-c}`, uniformly in `k ≤ X^{u₀}`. -/
def MCSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u₀ c η : ℝ) : Prop :=
  ∃ C : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a Y : ℕ, X ≤ a → a + Y ≤ 2 * X →
    ∀ s : Fin q → ℤ, NonDeg s → (∀ j, ((|s j| : ℤ) : ℝ) ≤ (X : ℝ) ^ η) →
      ‖cornerSum (digF b P γ k) a s (shiftLow s) ((Y : ℤ) - shiftHigh s)‖ ≤ C * (X : ℝ) ^ (1 - c)

/-- **Fixed-offset pair bound** over the non-resonant pairs (savings before `P`). -/
def MCPair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u c η : ℝ) : Prop :=
  ∃ C : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ s : Fin q → ℤ, NonDeg s → (∀ j, ((|s j| : ℤ) : ℝ) ≤ (X : ℝ) ^ η) →
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter
          (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂),
        ‖cornerSum (digF2 b P γ k₁ k₂) (a k₁ k₂) s (shiftLow s)
            (((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℤ) - shiftHigh s)‖
        ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c)

/-! ### The window/corner bridge -/

lemma shiftLow_nonneg {q : ℕ} (s : Fin q → ℤ) : 0 ≤ shiftLow s :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma shiftHigh_nonneg {q : ℕ} (s : Fin q → ℤ) : 0 ≤ shiftHigh s :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem sum_cubeProdZ_win_eq (F : ℕ → ℂ) {q : ℕ} (a Y : ℕ) (s : Fin q → ℤ) :
    ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win F a Y) y s =
      cornerSum F a s (shiftLow s) ((Y : ℤ) - shiftHigh s) := by
  have h0 := shiftLow_nonneg s
  have h1 := shiftHigh_nonneg s
  unfold cornerSum
  rw [← Finset.sum_subset (s₁ := Ico (shiftLow s) ((Y : ℤ) - shiftHigh s))
    (s₂ := Ico (0 : ℤ) Y) (f := fun y => cubeProdZ (win F a Y) y s)]
  · refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_Ico] at hy
    exact cubeProdZ_win_eq_of_inside F a Y s y hy.1 hy.2
  · intro y hy
    rw [Finset.mem_Ico] at hy ⊢
    omega
  · intro y _ hy
    rw [Finset.mem_Ico] at hy
    apply cubeProdZ_win_eq_zero_of_outside
    by_contra hc
    push Not at hc
    exact hy ⟨hc.1, hc.2⟩

lemma inner_norm_le_one (F : ℕ → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) {q : ℕ} (a Y : ℕ) (s : Fin q → ℤ) :
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win F a Y) y s‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos Y with h0 | hYp
  · subst h0; simp
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hYp
  have hsum : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win F a Y) y s‖ ≤ Y := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ y ∈ Ico (0 : ℤ) Y, ‖cubeProdZ (win F a Y) y s‖ ≤ 1 := by
      intro y _; unfold cubeProdZ
      exact prod_norm_le_one _ _ fun ω _ => by
        rw [norm_conjPow]; exact win_norm_le_one F hF a Y _
    refine (Finset.sum_le_sum this).trans ?_; simp
  calc (Y : ℝ)⁻¹ * ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win F a Y) y s‖ ≤ (Y : ℝ)⁻¹ * Y :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hY0.ne'

lemma inner_norm_eq (F : ℕ → ℂ) {q : ℕ} (a Y : ℕ) (s : Fin q → ℤ) :
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ (win F a Y) y s‖ =
      (Y : ℝ)⁻¹ * ‖cornerSum F a s (shiftLow s) ((Y : ℤ) - shiftHigh s)‖ := by
  rw [norm_mul, norm_inv, Complex.norm_natCast, sum_cubeProdZ_win_eq]

/-! ### Fejér mass of the degenerate offset vectors -/

lemma fejerWeight_le_inv (J : ℕ) (hJ : 1 ≤ J) (s : ℤ) : fejerWeight J s ≤ 1 / J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold fejerWeight
  split_ifs with h
  · have habs : (0 : ℝ) ≤ (|s| : ℝ) := by exact_mod_cast abs_nonneg s
    rw [div_le_div_iff₀ (by positivity) hJ0]
    nlinarith
  · positivity

/-- the Fejér weight of an offset vector. -/
noncomputable def W {q : ℕ} (J : ℕ) (s : Fin q → ℤ) : ℝ := ∏ j : Fin q, fejerWeight J (s j)

lemma W_nonneg {q : ℕ} (J : ℕ) (s : Fin q → ℤ) : 0 ≤ W J s :=
  Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j)

/-- the offset box `(-J, J)^q`. -/
def T (q J : ℕ) : Finset (Fin q → ℤ) := Fintype.piFinset (fun _ : Fin q => Ioo (-(J : ℤ)) J)

lemma sum_W (q J : ℕ) (hJ : 1 ≤ J) : ∑ s ∈ T q J, W J s = 1 := by
  unfold T W
  rw [← Finset.prod_univ_sum, fejerWeight_sum_eq_one J hJ]; simp

/-- One collision `ω·s = ω'·s` (`ω ≠ ω'`) carries Fejér mass `≤ 1/J`. -/
lemma collision_mass_le {q : ℕ} (J : ℕ) (hJ : 1 ≤ J) (ω ω' : Fin q → Bool) (hne : ω ≠ ω') :
    ∑ s ∈ (T q J).filter (fun s => cornerOff s ω = cornerOff s ω'), W J s ≤ 1 / J := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
  set D := (T q J).filter (fun s => cornerOff s ω = cornerOff s ω') with hD
  let π : (Fin q → ℤ) → (Fin q → ℤ) := fun s => Function.update s j₀ 0
  let g : Fin q → ℤ → ℝ := fun j v => if j = j₀ then (if v = 0 then 1 else 0) else fejerWeight J v
  let G : (Fin q → ℤ) → ℝ := fun t => ∏ j : Fin q, g j (t j)
  have hG0 : ∀ t, 0 ≤ G t := fun t => Finset.prod_nonneg fun j _ => by
    dsimp only [g]; split_ifs <;> first | exact fejerWeight_nonneg J _ | norm_num
  -- the split at `j₀`
  have hsplit : ∀ (ω : Fin q → Bool) (s : Fin q → ℤ),
      cornerOff s ω = (if ω j₀ then s j₀ else 0) +
        ∑ j ∈ Finset.univ.erase j₀, (if ω j then s j else 0) := fun ω s => by
    unfold cornerOff
    exact (Finset.add_sum_erase _ (fun j => if ω j then s j else 0) (Finset.mem_univ j₀)).symm
  have hrest : ∀ (ω : Fin q → Bool) (s t : Fin q → ℤ), π s = π t →
      ∑ j ∈ Finset.univ.erase j₀, (if ω j then s j else 0) =
        ∑ j ∈ Finset.univ.erase j₀, (if ω j then t j else 0) := fun ω s t hst => by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≠ j₀ := Finset.ne_of_mem_erase hj
    have := congrFun hst j
    simp only [π, Function.update_of_ne hj'] at this
    rw [this]
  -- injectivity of `π` on `D`
  have hinj : Set.InjOn π (D : Set (Fin q → ℤ)) := by
    intro s hs t ht hst
    simp only [hD, Finset.coe_filter, Set.mem_ofPred_eq] at hs ht
    funext j
    by_cases hj : j = j₀
    · subst hj
      have e1 := hs.2; have e2 := ht.2
      rw [hsplit ω s, hsplit ω' s] at e1
      rw [hsplit ω t, hsplit ω' t] at e2
      rw [hrest ω s t hst, hrest ω' s t hst] at e1
      cases hω : ω j <;> cases hω' : ω' j <;> rw [hω, hω'] at e1 e2 <;> rw [hω, hω'] at hj₀ <;>
        first
        | exact absurd rfl hj₀
        | (simp only [Bool.false_eq_true, ite_true, ite_false] at e1 e2; linarith)
    · have := congrFun hst j
      simp only [π, Function.update_of_ne hj] at this
      exact this
  -- pointwise bound `W s ≤ (1/J) G(π s)`
  have hpt : ∀ s, W J s ≤ 1 / J * G (π s) := fun s => by
    unfold W
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    have hGs : G (π s) = ∏ j ∈ Finset.univ.erase j₀, fejerWeight J (s j) := by
      dsimp only [G]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      simp only [g, π, Function.update_self, ite_true, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj' : j ≠ j₀ := Finset.ne_of_mem_erase hj
      simp [hj']
    rw [hGs]
    exact mul_le_mul_of_nonneg_right (fejerWeight_le_inv J hJ _)
      (Finset.prod_nonneg fun j _ => fejerWeight_nonneg J (s j))
  have hmem : ∀ s ∈ D, π s ∈ T q J := fun s hs => by
    rw [hD, Finset.mem_filter] at hs
    unfold T at hs ⊢
    rw [Fintype.mem_piFinset] at hs ⊢
    intro j
    by_cases hj : j = j₀
    · subst hj; simp only [π, Function.update_self, Finset.mem_Ioo]; omega
    · simp only [π, Function.update_of_ne hj]; exact hs.1 j
  have hTG : ∑ t ∈ T q J, G t = 1 := by
    unfold T
    dsimp only [G]
    rw [← Finset.prod_univ_sum]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = j₀
    · simp only [g, hj, ite_true]
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_Ioo, if_pos (show (-(J : ℤ)) < 0 ∧ (0 : ℤ) < J by omega)]
    · simp only [g, hj, ite_false]; exact fejerWeight_sum_eq_one J hJ
  calc ∑ s ∈ D, W J s ≤ ∑ s ∈ D, 1 / J * G (π s) := Finset.sum_le_sum fun s _ => hpt s
    _ = 1 / J * ∑ t ∈ D.image π, G t := by rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 1 / J * ∑ t ∈ T q J, G t := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hG0 t
        intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
        exact hmem s hs
    _ = 1 / J := by rw [hTG, mul_one]

/-- **Degenerate mass**: the offset vectors with two equal corner offsets carry Fejér mass
`≤ 4^q / J`. -/
theorem degMass_le (q J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s), W J s ≤ (4 : ℝ) ^ q / J := by
  classical
  set O := (Finset.univ : Finset (Fin q → Bool)).offDiag with hO
  have hle : ∀ s ∈ (T q J).filter (fun s => ¬ NonDeg s),
      W J s ≤ ∑ p ∈ O, if cornerOff s p.1 = cornerOff s p.2 then W J s else 0 := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨ω, ω', heq, hne⟩ : ∃ ω ω', cornerOff s ω = cornerOff s ω' ∧ ω ≠ ω' := by
      by_contra hc; push Not at hc
      exact hs.2 fun ω ω' h => hc ω ω' h
    have hp : (ω, ω') ∈ O := by rw [hO, Finset.mem_offDiag]; exact ⟨mem_univ _, mem_univ _, hne⟩
    calc W J s = (if cornerOff s (ω, ω').1 = cornerOff s (ω, ω').2 then W J s else 0) := by
          simp [heq]
      _ ≤ _ := Finset.single_le_sum (f := fun p : (Fin q → Bool) × (Fin q → Bool) =>
            if cornerOff s p.1 = cornerOff s p.2 then W J s else 0)
          (fun p _ => by split_ifs <;> first | exact W_nonneg J s | exact le_rfl) hp
  calc ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s), W J s
      ≤ ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s),
          ∑ p ∈ O, (if cornerOff s p.1 = cornerOff s p.2 then W J s else 0) :=
        Finset.sum_le_sum hle
    _ ≤ ∑ s ∈ T q J, ∑ p ∈ O, (if cornerOff s p.1 = cornerOff s p.2 then W J s else 0) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => ?_
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact W_nonneg J s | exact le_rfl
    _ = ∑ p ∈ O, ∑ s ∈ (T q J).filter (fun s => cornerOff s p.1 = cornerOff s p.2), W J s := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ O, (1 / J : ℝ) := Finset.sum_le_sum fun p hp => by
        rw [hO, Finset.mem_offDiag] at hp
        exact collision_mass_le J hJ p.1 p.2 hp.2.2
    _ = O.card * (1 / J : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ q / J := by
        have hc : (O.card : ℝ) ≤ 4 ^ q := by
          have : O.card ≤ 4 ^ q := by
            rw [hO, Finset.offDiag_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin]
            have h4 : (2 ^ q) * (2 ^ q) = 4 ^ q := by rw [← mul_pow]; norm_num
            rw [← h4]; exact Nat.sub_le _ _
          exact_mod_cast this
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hc (by positivity)

/-! ### Real-power bookkeeping -/

lemma floor_facts (X : ℕ) (hX : 1 ≤ X) (η : ℝ) (hη : 0 ≤ η) :
    1 ≤ ⌊(X : ℝ) ^ η⌋₊ ∧ (⌊(X : ℝ) ^ η⌋₊ : ℝ) ≤ (X : ℝ) ^ η ∧
      (X : ℝ) ^ η ≤ 2 * (⌊(X : ℝ) ^ η⌋₊ : ℝ) := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have ht1 : 1 ≤ (X : ℝ) ^ η := Real.one_le_rpow hXr hη
  have hJ1 : 1 ≤ ⌊(X : ℝ) ^ η⌋₊ := Nat.one_le_floor_iff _ |>.2 ht1
  have hJ1r : (1 : ℝ) ≤ (⌊(X : ℝ) ^ η⌋₊ : ℝ) := by exact_mod_cast hJ1
  refine ⟨hJ1, Nat.floor_le (by linarith), ?_⟩
  have := Nat.lt_floor_add_one ((X : ℝ) ^ η)
  linarith

/-- `4^q/J ≤ 2·4^q X^{-c₁}` for `J = ⌊X^{η'}⌋`, `c₁ ≤ η'`. -/
lemma deg_bound (X : ℕ) (hX : 1 ≤ X) (q : ℕ) (η' c₁ : ℝ) (hη' : 0 ≤ η') (hc : c₁ ≤ η') :
    (4 : ℝ) ^ q / (⌊(X : ℝ) ^ η'⌋₊ : ℝ) ≤ 2 * 4 ^ q * (X : ℝ) ^ (-c₁) := by
  obtain ⟨hJ1, -, ht2⟩ := floor_facts X hX η' hη'
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hJ0 : (0 : ℝ) < (⌊(X : ℝ) ^ η'⌋₊ : ℝ) := by exact_mod_cast hJ1
  have ht0 : (0 : ℝ) < (X : ℝ) ^ η' := Real.rpow_pos_of_pos hX0 _
  have h1 : (1 : ℝ) / (⌊(X : ℝ) ^ η'⌋₊ : ℝ) ≤ 2 * (X : ℝ) ^ (-η') := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ hJ0]
    have : 2 * ((X : ℝ) ^ η')⁻¹ * (⌊(X : ℝ) ^ η'⌋₊ : ℝ) ≥ 2 * ((X : ℝ) ^ η')⁻¹ * ((X : ℝ) ^ η' / 2) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 * ((X : ℝ) ^ η')⁻¹ * ((X : ℝ) ^ η' / 2) = 1 := by field_simp
    linarith
  have h3 : (X : ℝ) ^ (-η') ≤ (X : ℝ) ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  have h4 : (0 : ℝ) ≤ 4 ^ q := by positivity
  calc (4 : ℝ) ^ q / (⌊(X : ℝ) ^ η'⌋₊ : ℝ) = 4 ^ q * (1 / (⌊(X : ℝ) ^ η'⌋₊ : ℝ)) := by ring
    _ ≤ 4 ^ q * (2 * (X : ℝ) ^ (-η')) := mul_le_mul_of_nonneg_left h1 h4
    _ ≤ 4 ^ q * (2 * (X : ℝ) ^ (-c₁)) := mul_le_mul_of_nonneg_left (by linarith) h4
    _ = 2 * 4 ^ q * (X : ℝ) ^ (-c₁) := by ring

/-- `Y⁻¹ X^{1-c} ≤ X^{-c₁}` when `X^{1-c₁} < Y` and `2c₁ ≤ c`. -/
lemma long_bound (X : ℕ) (hX : 1 ≤ X) (Y c c₁ : ℝ) (hY : (X : ℝ) ^ (1 - c₁) < Y)
    (hc : c₁ ≤ c / 2) : Y⁻¹ * (X : ℝ) ^ (1 - c) ≤ (X : ℝ) ^ (-c₁) := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hp : (0 : ℝ) < (X : ℝ) ^ (1 - c₁) := Real.rpow_pos_of_pos hX0 _
  have hY0 : 0 < Y := lt_trans hp hY
  calc Y⁻¹ * (X : ℝ) ^ (1 - c) ≤ ((X : ℝ) ^ (1 - c₁))⁻¹ * (X : ℝ) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ hY0 hp).2 hY.le) (by positivity)
    _ = (X : ℝ) ^ ((1 - c) - (1 - c₁)) := by
        rw [Real.rpow_sub hX0 (1 - c) (1 - c₁), div_eq_mul_inv, mul_comm]
    _ ≤ (X : ℝ) ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hXr (by linarith)

lemma digF_norm (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k x : ℕ) : ‖digF b P γ k x‖ ≤ 1 := by
  unfold digF; rw [norm_e]

lemma digF2_norm (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ x : ℕ) : ‖digF2 b P γ k₁ k₂ x‖ ≤ 1 := by
  unfold digF2; rw [norm_e]

lemma locCube_eq (q : ℕ) (A : ℤ → ℂ) (Y J : ℕ) :
    locCube q A Y J = ∑ s ∈ T q J, W J s * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ :=
  rfl

lemma T_abs_le {q J : ℕ} {s : Fin q → ℤ} (hs : s ∈ T q J) (j : Fin q) :
    ((|s j| : ℤ) : ℝ) ≤ J := by
  unfold T at hs
  have hmem := (Fintype.mem_piFinset.1 hs) j
  rw [Finset.mem_Ioo] at hmem
  have : |s j| < (J : ℤ) := abs_lt.2 hmem
  exact_mod_cast this.le

/-! ### The reductions -/

/-- **Single**: the fixed-offset bound gives `PureSingleCube` with `c₁ = min (c/2) (min η 1/2)`. -/
theorem pureSingleCube_of_mc (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u₀ c η : ℝ)
    (_hc : 0 < c) (hη : 0 < η) (h : MCSingle b P γ q u₀ c η) :
    PureSingleCube b P γ q u₀ (min (c / 2) (min η (1 / 2))) := by
  obtain ⟨C, X₁, hC⟩ := h
  set η' := min η (1 / 2) with hη'
  set c₁ := min (c / 2) η' with hc₁
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hc₁η' : c₁ ≤ η' := min_le_right _ _
  have hc₁c : c₁ ≤ c / 2 := min_le_left _ _
  have hη'h : η' ≤ 1 / 2 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  refine ⟨2 * 4 ^ q + |C|, max X₁ 1, ?_⟩
  intro X hX k hk1 hkX a a' haX haa' ha'X hlong
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  obtain ⟨hJ1, hJt, -⟩ := floor_facts X hX1 η' hη'pos.le
  set J := ⌊(X : ℝ) ^ η'⌋₊ with hJ
  have htY : (X : ℝ) ^ η' ≤ (X : ℝ) ^ (1 - c₁) :=
    Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  have hJY : J ≤ a' - a := by
    have : (J : ℝ) < ((a' - a : ℕ) : ℝ) := by linarith
    exact_mod_cast this.le
  refine ⟨J, hJ1, hJY, ?_⟩
  change locCube q (win (digF b P γ k) a (a' - a)) (a' - a) J ≤ _
  rw [locCube_eq, ← Finset.sum_filter_add_sum_filter_not (T q J) (fun s => NonDeg s)]
  set B := ((a' - a : ℕ) : ℝ)⁻¹ * (|C| * (X : ℝ) ^ (1 - c)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hnd : ∀ s ∈ (T q J).filter (fun s => NonDeg s),
      ‖(((a' - a : ℕ) : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) (a' - a : ℕ),
        cubeProdZ (win (digF b P γ k) a (a' - a)) y s‖ ≤ B := by
    intro s hs
    rw [Finset.mem_filter] at hs
    rw [inner_norm_eq]
    have hsj : ∀ j, ((|s j| : ℤ) : ℝ) ≤ (X : ℝ) ^ η := fun j =>
      (T_abs_le hs.1 j).trans (hJt.trans (Real.rpow_le_rpow_of_exponent_le hXr hη'η))
    have hcs := hC X (le_trans (le_max_left _ _) hX) k hk1 hkX a (a' - a) haX (by omega) s hs.2 hsj
    refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hpart1 : ∑ s ∈ (T q J).filter (fun s => NonDeg s), W J s *
      ‖(((a' - a : ℕ) : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) (a' - a : ℕ),
        cubeProdZ (win (digF b P γ k) a (a' - a)) y s‖ ≤ B := by
    calc _ ≤ ∑ s ∈ (T q J).filter (fun s => NonDeg s), W J s * B :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hnd s hs) (W_nonneg J s)
      _ = B * ∑ s ∈ (T q J).filter (fun s => NonDeg s), W J s := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      _ ≤ B * ∑ s ∈ T q J, W J s := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun s _ _ => W_nonneg J s) hB0
      _ = B := by rw [sum_W q J hJ1, mul_one]
  have hpart2 : ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s), W J s *
      ‖(((a' - a : ℕ) : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) (a' - a : ℕ),
        cubeProdZ (win (digF b P γ k) a (a' - a)) y s‖ ≤ 2 * 4 ^ q * (X : ℝ) ^ (-c₁) := by
    calc _ ≤ ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s), W J s * 1 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            (inner_norm_le_one _ (digF_norm b P γ k) a _ s) (W_nonneg J s)
      _ ≤ (4 : ℝ) ^ q / J := by simp only [mul_one]; exact degMass_le q J hJ1
      _ ≤ _ := deg_bound X hX1 q η' c₁ hη'pos.le hc₁η'
  have hBle : B ≤ |C| * (X : ℝ) ^ (-c₁) := by
    have := long_bound X hX1 ((a' - a : ℕ) : ℝ) c c₁ hlong hc₁c
    calc B = |C| * (((a' - a : ℕ) : ℝ)⁻¹ * (X : ℝ) ^ (1 - c)) := by rw [hB]; ring
      _ ≤ |C| * (X : ℝ) ^ (-c₁) := mul_le_mul_of_nonneg_left this (abs_nonneg C)
  calc _ ≤ B + 2 * 4 ^ q * (X : ℝ) ^ (-c₁) := add_le_add hpart1 hpart2
    _ ≤ |C| * (X : ℝ) ^ (-c₁) + 2 * 4 ^ q * (X : ℝ) ^ (-c₁) := by linarith
    _ = (2 * 4 ^ q + |C|) * (X : ℝ) ^ (-c₁) := by ring

lemma inv_bound (X : ℕ) (hX : 1 ≤ X) (c c₁ : ℝ) (hc : c₁ ≤ c / 2) :
    ((X : ℝ) ^ (1 - c₁))⁻¹ * (X : ℝ) ^ (1 - c) ≤ (X : ℝ) ^ (-c₁) := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  calc ((X : ℝ) ^ (1 - c₁))⁻¹ * (X : ℝ) ^ (1 - c) = (X : ℝ) ^ ((1 - c) - (1 - c₁)) := by
        rw [Real.rpow_sub hX0 (1 - c) (1 - c₁), div_eq_mul_inv, mul_comm]
    _ ≤ (X : ℝ) ^ (-c₁) := Real.rpow_le_rpow_of_exponent_le hXr (by linarith)

lemma pair_count (K _k₁ : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ∑ _k₂ ∈ (Ico K (2 * K)).filter p, (1 : ℝ) ≤ K := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Ico K (2 * K)).filter p).card ≤ K := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]; omega
  exact_mod_cast this

/-- **Pairs**: the fixed-offset pair bound gives `NonResPair` with
`c₂ = min (c/2) (min η 1/2)`. -/
theorem nonResPair_of_mc (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u c η : ℝ)
    (hη : 0 < η) (h : MCPair b P γ q u c η) :
    PureDigitCubeWire.NonResPair b P γ q u (min (c / 2) (min η (1 / 2))) := by
  obtain ⟨C, X₂, hC⟩ := h
  set η' := min η (1 / 2) with hη'
  set c₁ := min (c / 2) η' with hc₁
  have hη'pos : 0 < η' := lt_min hη (by norm_num)
  have hc₁η' : c₁ ≤ η' := min_le_right _ _
  have hc₁c : c₁ ≤ c / 2 := min_le_left _ _
  have hη'h : η' ≤ 1 / 2 := min_le_right _ _
  have hη'η : η' ≤ η := min_le_left _ _
  refine ⟨2 * 4 ^ q + |C|, max X₂ 1, ?_⟩
  intro X hX K hK1 hK2 a a' haa'
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0 : ℝ) < X := by linarith
  obtain ⟨hJ1, hJt, -⟩ := floor_facts X hX1 η' hη'pos.le
  set J := ⌊(X : ℝ) ^ η'⌋₊ with hJ
  have htY : (X : ℝ) ^ η' ≤ (X : ℝ) ^ (1 - c₁) :=
    Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  have hp : (0 : ℝ) < (X : ℝ) ^ (1 - c₁) := Real.rpow_pos_of_pos hX0 _
  refine ⟨fun k₁ k₂ => if (X : ℝ) ^ (1 - c₁) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then J else 1, ?_, ?_⟩
  · intro k₁ k₂ hlt
    dsimp only
    split_ifs with hl
    · refine ⟨hJ1, ?_⟩
      have : (J : ℝ) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) := by linarith
      exact_mod_cast this.le
    · exact ⟨le_rfl, by omega⟩
  -- the inner term of each pair, as a Fejér sum
  let G : ℕ → ℕ → ℕ → ℂ := fun k₁ k₂ => digF2 b P γ k₁ k₂
  let L : ℕ → ℕ → (Fin q → ℤ) → ℝ := fun k₁ k₂ s =>
    if (X : ℝ) ^ (1 - c₁) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
      ‖(((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) (a' k₁ k₂ - a k₁ k₂ : ℕ),
        cubeProdZ (win (G k₁ k₂) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) y s‖ else 0
  have hL0 : ∀ k₁ k₂ s, 0 ≤ L k₁ k₂ s := fun k₁ k₂ s => by
    dsimp only [L]; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
  have hL1 : ∀ k₁ k₂ s, L k₁ k₂ s ≤ 1 := fun k₁ k₂ s => by
    dsimp only [L]; split_ifs
    · exact inner_norm_le_one _ (digF2_norm b P γ k₁ k₂) _ _ s
    · exact zero_le_one
  have hterm : ∀ k₁ k₂,
      (if (X : ℝ) ^ (1 - c₁) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
        locCube q (win (G k₁ k₂) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂)
          (if (X : ℝ) ^ (1 - c₁) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then J else 1) else 0)
        ≤ ∑ s ∈ T q J, W J s * L k₁ k₂ s := fun k₁ k₂ => by
    by_cases hl : (X : ℝ) ^ (1 - c₁) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ)
    · simp only [hl, ite_true, L]; rw [locCube_eq]
    · simp only [hl, ite_false, L, mul_zero, Finset.sum_const_zero, le_refl]
  set filt := fun k₁ : ℕ => (Ico K (2 * K)).filter
      (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂) with hfilt
  change ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁,
      (if (X : ℝ) ^ (1 - c₁) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
        locCube q (win (G k₁ k₂) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂)
          (if (X : ℝ) ^ (1 - c₁) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then J else 1) else 0)
      ≤ (2 * 4 ^ q + |C|) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₁)
  -- swap the pair sums and the offset sum
  have hswap : ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, ∑ s ∈ T q J, W J s * L k₁ k₂ s =
      ∑ s ∈ T q J, W J s * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s := by
    rw [Finset.sum_congr rfl fun k₁ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₁ _ => by rw [Finset.mul_sum]
  -- non-degenerate offsets: the fixed-offset bound
  have hnd : ∀ s ∈ (T q J).filter (fun s => NonDeg s),
      ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s ≤ |C| * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₁) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hsj : ∀ j, ((|s j| : ℤ) : ℝ) ≤ (X : ℝ) ^ η := fun j =>
      (T_abs_le hs.1 j).trans (hJt.trans (Real.rpow_le_rpow_of_exponent_le hXr hη'η))
    have hmc := hC X (le_trans (le_max_left _ _) hX) K hK1 hK2 a a' haa' s hs.2 hsj
    have hpt : ∀ k₁ k₂, L k₁ k₂ s ≤ ((X : ℝ) ^ (1 - c₁))⁻¹ *
        ‖cornerSum (digF2 b P γ k₁ k₂) (a k₁ k₂) s (shiftLow s)
          (((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℤ) - shiftHigh s)‖ := fun k₁ k₂ => by
      dsimp only [L]
      split_ifs with hl
      · rw [inner_norm_eq]
        exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (lt_trans hp hl) hp).2 hl.le)
          (norm_nonneg _)
      · positivity
    calc ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s
        ≤ ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, ((X : ℝ) ^ (1 - c₁))⁻¹ *
            ‖cornerSum (digF2 b P γ k₁ k₂) (a k₁ k₂) s (shiftLow s)
              (((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℤ) - shiftHigh s)‖ :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hpt k₁ k₂
      _ = ((X : ℝ) ^ (1 - c₁))⁻¹ * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁,
            ‖cornerSum (digF2 b P γ k₁ k₂) (a k₁ k₂) s (shiftLow s)
              (((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℤ) - shiftHigh s)‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₁ _ => by rw [Finset.mul_sum]
      _ ≤ ((X : ℝ) ^ (1 - c₁))⁻¹ * (|C| * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c)) := by
          refine mul_le_mul_of_nonneg_left (hmc.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
            (by positivity)) (by positivity)
      _ = |C| * (K : ℝ) ^ 2 * (((X : ℝ) ^ (1 - c₁))⁻¹ * (X : ℝ) ^ (1 - c)) := by ring
      _ ≤ |C| * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₁) :=
          mul_le_mul_of_nonneg_left (inv_bound X hX1 c c₁ hc₁c) (by positivity)
  -- degenerate offsets: trivial bound per pair
  have hdg : ∀ s, ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s ≤ (K : ℝ) ^ 2 := fun s => by
    calc ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s
        ≤ ∑ k₁ ∈ Ico K (2 * K), ∑ _k₂ ∈ filt k₁, (1 : ℝ) :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hL1 k₁ k₂ s
      _ ≤ ∑ _k₁ ∈ Ico K (2 * K), (K : ℝ) := Finset.sum_le_sum fun k₁ _ => pair_count K k₁ _
      _ = (K : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * K - K = K by omega]; ring
  have hS0 : ∀ s, 0 ≤ ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s := fun s =>
    Finset.sum_nonneg fun k₁ _ => Finset.sum_nonneg fun k₂ _ => hL0 k₁ k₂ s
  set B' := |C| * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₁) with hB'
  have hB'0 : 0 ≤ B' := by positivity
  calc _ ≤ ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, ∑ s ∈ T q J, W J s * L k₁ k₂ s :=
        Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hterm k₁ k₂
    _ = ∑ s ∈ T q J, W J s * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s := hswap
    _ = (∑ s ∈ (T q J).filter (fun s => NonDeg s),
            W J s * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s) +
          ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s),
            W J s * ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ filt k₁, L k₁ k₂ s :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (∑ s ∈ (T q J).filter (fun s => NonDeg s), W J s * B') +
          ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s), W J s * (K : ℝ) ^ 2 := by
        refine add_le_add (Finset.sum_le_sum fun s hs => ?_) (Finset.sum_le_sum fun s _ => ?_)
        · exact mul_le_mul_of_nonneg_left (hnd s hs) (W_nonneg J s)
        · exact mul_le_mul_of_nonneg_left (hdg s) (W_nonneg J s)
    _ ≤ B' + (K : ℝ) ^ 2 * (2 * 4 ^ q * (X : ℝ) ^ (-c₁)) := by
        refine add_le_add ?_ ?_
        · calc ∑ s ∈ (T q J).filter (fun s => NonDeg s), W J s * B'
              = B' * ∑ s ∈ (T q J).filter (fun s => NonDeg s), W J s := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
            _ ≤ B' * ∑ s ∈ T q J, W J s := mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun s _ _ => W_nonneg J s) hB'0
            _ = B' := by rw [sum_W q J hJ1, mul_one]
        · calc ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s), W J s * (K : ℝ) ^ 2
              = (K : ℝ) ^ 2 * ∑ s ∈ (T q J).filter (fun s => ¬ NonDeg s), W J s := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => mul_comm _ _
            _ ≤ (K : ℝ) ^ 2 * ((4 : ℝ) ^ q / J) :=
                mul_le_mul_of_nonneg_left (degMass_le q J hJ1) (by positivity)
            _ ≤ (K : ℝ) ^ 2 * (2 * 4 ^ q * (X : ℝ) ^ (-c₁)) :=
                mul_le_mul_of_nonneg_left (deg_bound X hX1 q η' c₁ hη'pos.le hc₁η') (by positivity)
    _ = (2 * 4 ^ q + |C|) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₁) := by rw [hB']; ring

/-! ### Assembly -/

/-- **What is left after G1** (savings before `P`): the fixed-offset bounds for `d ≥ 2`, and the
Fejér non-resonant pair bound for `d = 1` (fixed offsets are false for linear `P`). -/
def PureDigitCubeRestMC : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ q : ℕ, 2 ≤ q →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
    ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧ ∃ η₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < η₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        (2 ≤ d → MCSingle b P γ q u₀ c₁ η₁ ∧ ∀ u : ℝ, 0 < u → MCPair b P γ q u (c₂ u) (η₂ u)) ∧
        (d = 1 → ∀ u : ℝ, 0 < u → PureDigitCubeWire.NonResPair b P γ q u (c₂ u))

/-- **G1**: `PureDigitCubeRestMC ⟹ PureDigitCubeRest`. -/
theorem pureDigitCubeRest_of_mc (h : PureDigitCubeRestMC) : PureDigitCubeWire.PureDigitCubeRest := by
  intro b hb d hd γ hγ q hq
  obtain ⟨u₀, hu₀, c₁, hc₁, η₁, hη₁, c₂, hc₂, η₂, hη₂, hP⟩ := h b hb d hd γ hγ q hq
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · have hd1' : d = 1 := by omega
    exact ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, fun P hPd hPl =>
      ⟨fun h2 => absurd h2 (by omega), (hP P hPd hPl).2 hd1'⟩⟩
  · refine ⟨u₀, hu₀, min (c₁ / 2) (min η₁ (1 / 2)),
      lt_min (by linarith) (lt_min hη₁ (by norm_num)),
      fun u => min (c₂ u / 2) (min (η₂ u) (1 / 2)),
      fun u hu => lt_min (by linarith [hc₂ u hu]) (lt_min (hη₂ u hu) (by norm_num)),
      fun P hPd hPl => ⟨fun _ => ?_, fun u hu => ?_⟩⟩
    · exact pureSingleCube_of_mc b P γ q u₀ c₁ η₁ hc₁ hη₁ ((hP P hPd hPl).1 hd2).1
    · exact nonResPair_of_mc b P γ q u (c₂ u) (η₂ u) (hη₂ u hu) (((hP P hPd hPl).1 hd2).2 u hu)

/-- and hence the three open Paper 4 rows, via Q11843 and Q11762. -/
theorem pureDigitCube_of_mc (h : PureDigitCubeRestMC) : CubeBox.PureDigitCubeInput :=
  PureDigitCubeWire.pureDigitCube_of_rest (pureDigitCubeRest_of_mc h)

end H4P.HL.UR.DC.MultiCorner

#print axioms H4P.HL.UR.DC.MultiCorner.degMass_le
#print axioms H4P.HL.UR.DC.MultiCorner.pureSingleCube_of_mc
#print axioms H4P.HL.UR.DC.MultiCorner.nonResPair_of_mc
#print axioms H4P.HL.UR.DC.MultiCorner.pureDigitCubeRest_of_mc
#print axioms H4P.HL.UR.DC.MultiCorner.pureDigitCube_of_mc
