import DigitSums.H4.IntC_claim_block_deletion

/-!
# NR1Glue: generic cube glue for the linear `NonResPair` (Paper 4, open node `d = 1`)

Generic facts about the recursive cube `H4.Int.claim_block_deletion_cube` and the draw expectation
`H4.Int.claim_block_deletion_E` (no digit sums here):

* `dstep_cube`: differencing commutes with the cube; a new direction can be put in front:
  `dstep c (cube K h g) = cube (K+1) (cons c h) g`.
* `cube_perm`: the cube is invariant under any permutation of its directions.
* `E_perm`: the draw expectation is invariant under permuting coordinates together with their laws.
* `mono_one`, `mono_iter` (**monotonicity**): adding `m` coordinates with arbitrary laws on `[-S, S]`:
  `(E_{T'} ‖avg_Y cube_K g‖)^{2^m} ≤ E_T ‖avg_Y cube_{m+K} g‖ + 2^m · 2(6S/Y + 4(S/Y)²)`,
  where the old coordinates sit at the top indices `m, …, m+K-1` of `T`.
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "dstep" => H4.Int.claim_block_deletion_dstep
local notation "EE" => H4.Int.claim_block_deletion_E

/-- two differencing steps commute. -/
lemma dstep_comm (a c : ℤ) (g : ℤ → ℂ) : dstep a (dstep c g) = dstep c (dstep a g) := by
  funext u
  simp only [H4.Int.claim_block_deletion_dstep, map_mul, Complex.conj_conj]
  rw [show u + a + c = u + c + a by ring]
  ring

/-- differencing commutes with the cube. -/
lemma dstep_cube_comm (a : ℤ) : ∀ (K : ℕ) (h : Fin K → ℤ) (g : ℤ → ℂ),
    dstep a (cubeK K h g) = cubeK K h (dstep a g) := by
  intro K
  induction K with
  | zero => intro h g; rfl
  | succ K ih =>
    intro h g
    show dstep a (cubeK K (Fin.tail h) (dstep (h 0) g)) = cubeK K (Fin.tail h) (dstep (h 0) (dstep a g))
    rw [ih, dstep_comm]

/-- a new direction in front. -/
lemma dstep_cube (c : ℤ) (K : ℕ) (h : Fin K → ℤ) (g : ℤ → ℂ) :
    dstep c (cubeK K h g) = cubeK (K + 1) (Fin.cons c h) g := by
  rw [dstep_cube_comm]
  show _ = cubeK K (Fin.tail (Fin.cons c h : Fin (K + 1) → ℤ)) (dstep c g)
  rw [Fin.tail_cons]

/-- the cube is invariant under permutations of the directions. -/
lemma cube_perm (K : ℕ) (σ : Equiv.Perm (Fin K)) (h : Fin K → ℤ) (g : ℤ → ℂ) :
    cubeK K (h ∘ σ) g = cubeK K h g := by
  funext y
  rw [H4.Int.claim_block_deletion_cube_closed, H4.Int.claim_block_deletion_cube_closed]
  refine Fintype.prod_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ (fun S => ?_)
  have hS : ∀ i, (Equiv.arrowCongr σ (Equiv.refl Bool)) S (σ i) = S i := by
    intro i; simp [Equiv.arrowCongr_apply]
  unfold H4.Int.claim_block_deletion_cq
  have hc : (univ.filter (fun i => (Equiv.arrowCongr σ (Equiv.refl Bool)) S i = false)).card
      = (univ.filter (fun i => S i = false)).card := by
    refine Finset.card_nbij' (fun j => σ.symm j) (fun i => σ i) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj ⊢
      simpa [Equiv.arrowCongr_apply] using hj
    · intro i hi
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      rw [hS]; exact hi
    · intro j _; simp
    · intro i _; simp
  have hsum : ∑ i, (if (Equiv.arrowCongr σ (Equiv.refl Bool)) S i then h i else 0)
      = ∑ i, (if S i then (h ∘ σ) i else 0) := by
    rw [← Equiv.sum_comp σ]
    refine sum_congr rfl (fun i _ => ?_)
    rw [hS]; rfl
  rw [hc, hsum]

/-- the draw expectation is invariant under permuting the coordinates and their laws. -/
lemma E_perm {K : ℕ} (σ : Equiv.Perm (Fin K)) (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (Φ : (Fin K → ℤ) → ℝ) :
    EE (T ∘ σ) (π ∘ σ) (fun h => Φ (h ∘ σ.symm)) = EE T π Φ := by
  unfold H4.Int.claim_block_deletion_E
  -- reindex both sums by `t ↦ t ∘ σ`
  have hmem : ∀ t : Fin K → ℤ, t ∈ Fintype.piFinset T ↔ t ∘ σ ∈ Fintype.piFinset (T ∘ σ) := by
    intro t
    simp only [Fintype.mem_piFinset, Function.comp_apply]
    constructor
    · intro ht i; exact ht (σ i)
    · intro ht i; have := ht (σ.symm i); simpa using this
  have hbij : ∀ (F : (Fin K → ℤ) → ℝ), ∑ t ∈ Fintype.piFinset (T ∘ σ), F t
      = ∑ t ∈ Fintype.piFinset T, F (t ∘ σ) := by
    intro F
    refine (Finset.sum_nbij' (fun t => t ∘ σ.symm) (fun t => t ∘ σ) ?_ ?_ ?_ ?_ ?_)
    · intro t ht
      rw [hmem]; simpa [Function.comp_assoc] using ht
    · intro t ht; exact (hmem t).1 ht
    · intro t _; funext i; simp
    · intro t _; funext i; simp
    · intro t _; simp [Function.comp_assoc]
  rw [hbij]
  refine sum_congr rfl (fun t _ => ?_)
  rw [hbij]
  refine sum_congr rfl (fun t' _ => ?_)
  congr 1
  · exact Equiv.prod_comp σ (fun i => π i (t i) * π i (t' i))
  · show Φ ((t ∘ σ - t' ∘ σ) ∘ σ.symm) = Φ (t - t')
    congr 1; funext i; simp

/-- the expectation of a constant. -/
lemma E_one {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) :
    EE T π (fun _ => 1) = 1 := by
  have := H4.Int.claim_block_deletion_E_const T π h1 (fun _ => 0) 1
  simp only [zero_add] at this
  rw [this]
  simp [H4.Int.claim_block_deletion_E]

lemma E_nonneg {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t)
    (Φ : (Fin K → ℤ) → ℝ) (hΦ : ∀ h, 0 ≤ Φ h) : 0 ≤ EE T π Φ := by
  unfold H4.Int.claim_block_deletion_E
  exact sum_nonneg fun t _ => sum_nonneg fun t' _ =>
    mul_nonneg (prod_nonneg fun i _ => mul_nonneg (h0 _ _) (h0 _ _)) (hΦ _)

lemma E_le_one {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t)
    (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) (Φ : (Fin K → ℤ) → ℝ) (hΦ : ∀ h, Φ h ≤ 1) :
    EE T π Φ ≤ 1 := by
  rw [← E_one T π h1]
  exact H4.Int.claim_block_deletion_E_mono T π h0 _ _ (fun t _ t' _ => hΦ _)

/-- Jensen for the draw expectation. -/
lemma E_sq_le {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t)
    (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) (Φ : (Fin K → ℤ) → ℝ) (hΦ : ∀ h, 0 ≤ Φ h) (n : ℕ) :
    (EE T π Φ) ^ n ≤ EE T π (fun h => Φ h ^ n) := by
  unfold H4.Int.claim_block_deletion_E
  have hw := H4.Int.claim_block_deletion_wsum T π h1
  have := Real.pow_arith_mean_le_arith_mean_pow (Fintype.piFinset T ×ˢ Fintype.piFinset T)
    (fun p : (Fin K → ℤ) × (Fin K → ℤ) => ∏ i, (π i (p.1 i) * π i (p.2 i)))
    (fun p : (Fin K → ℤ) × (Fin K → ℤ) => Φ (p.1 - p.2))
    (fun p _ => prod_nonneg fun i _ => mul_nonneg (h0 _ _) (h0 _ _))
    (by rw [Finset.sum_product]; exact hw) (fun p _ => hΦ _) n
  simpa only [Finset.sum_product] using this

lemma E_sum {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) {ι : Type*} (A : Finset ι)
    (F : ι → (Fin K → ℤ) → ℝ) :
    EE T π (fun h => ∑ a ∈ A, F a h) = ∑ a ∈ A, EE T π (F a) := by
  unfold H4.Int.claim_block_deletion_E
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm]

lemma E_smul {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (c : ℝ)
    (F : (Fin K → ℤ) → ℝ) :
    EE T π (fun h => c * F h) = c * EE T π F := by
  unfold H4.Int.claim_block_deletion_E
  simp_rw [Finset.mul_sum]
  refine sum_congr rfl (fun t _ => sum_congr rfl (fun t' _ => by ring))

/-- linearity of the draw expectation in a finite mixture. -/
lemma E_mix {K : ℕ} (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (A : Finset ℤ) (w : ℤ → ℤ → ℝ)
    (F : ℤ → ℤ → (Fin K → ℤ) → ℝ) :
    EE T π (fun h => ∑ a ∈ A, ∑ a' ∈ A, w a a' * F a a' h)
      = ∑ a ∈ A, ∑ a' ∈ A, w a a' * EE T π (F a a') := by
  rw [E_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [E_sum]
  refine sum_congr rfl (fun a' _ => ?_)
  rw [E_smul]

/-- the draw expectation with a new first coordinate. -/
lemma E_cons {K : ℕ} (T0 : Finset ℤ) (π0 : ℤ → ℝ) (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ)
    (Ψ : (Fin (K + 1) → ℤ) → ℝ) :
    EE (Fin.cons T0 T : Fin (K + 1) → Finset ℤ) (Fin.cons π0 π : Fin (K + 1) → ℤ → ℝ) Ψ
      = ∑ a ∈ T0, ∑ a' ∈ T0, π0 a * π0 a' * EE T π (fun h' => Ψ (Fin.cons (a - a') h')) := by
  rw [H4.Int.claim_block_deletion_E_succ]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]

/-- the cube of a bounded function is bounded. -/
lemma cube_norm_le (K : ℕ) (h : Fin K → ℤ) (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) (u : ℤ) :
    ‖cubeK K h g u‖ ≤ 1 :=
  H4.Int.claim_block_deletion_cube_norm K h g hg u

lemma cube_avg_le (Y : ℕ) (hY : 1 ≤ Y) (K : ℕ) (h : Fin K → ℤ) (g : ℤ → ℂ)
    (hg : ∀ u, ‖g u‖ ≤ 1) : ‖avg Y (cubeK K h g)‖ ≤ 1 :=
  norm_avg_le Y hY _ 1 (cube_norm_le K h g hg)

/-- the error of one Cauchy–translate step. -/
noncomputable def errS (S Y : ℕ) : ℝ := 6 * (S : ℝ) / Y + 4 * ((S : ℝ) / Y) ^ 2

lemma errS_nonneg (S Y : ℕ) : 0 ≤ errS S Y := by unfold errS; positivity

/-- **monotonicity, one coordinate** (any law on `[-S, S]`, put in front). -/
theorem mono_one (Y : ℕ) (hY : 1 ≤ Y) (S : ℕ) (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) (K : ℕ)
    (T : Fin K → Finset ℤ) (π : Fin K → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t)
    (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) (T0 : Finset ℤ) (π0 : ℤ → ℝ) (h00 : ∀ t, 0 ≤ π0 t)
    (h01 : ∑ t ∈ T0, π0 t = 1) (hT0 : ∀ t ∈ T0, |t| ≤ S) :
    (EE T π (fun h => ‖avg Y (cubeK K h g)‖)) ^ 2 ≤
      EE (Fin.cons T0 T : Fin (K + 1) → Finset ℤ) (Fin.cons π0 π : Fin (K + 1) → ℤ → ℝ)
        (fun h => ‖avg Y (cubeK (K + 1) h g)‖) + errS S Y := by
  -- pointwise Cauchy–translate
  have hpt : ∀ h : Fin K → ℤ, ‖avg Y (cubeK K h g)‖ ^ 2 ≤
      ∑ a ∈ T0, ∑ a' ∈ T0, π0 a * π0 a' * ‖avg Y (cubeK (K + 1) (Fin.cons (a - a') h) g)‖
        + errS S Y := by
    intro h
    set G := cubeK K h g with hG
    have hGb : ∀ u, ‖G u‖ ≤ 1 := cube_norm_le K h g hg
    have hct := cauchy_translate Y hY T0 π0 h00 h01 S hT0 G hGb
    have hsn : ‖∑ t ∈ T0, ∑ t' ∈ T0, ((π0 t * π0 t' : ℝ) : ℂ) *
        avg Y (fun u => G (u + t - t') * (starRingEnd ℂ) (G u))‖ ≤
        ∑ a ∈ T0, ∑ a' ∈ T0, π0 a * π0 a' * ‖avg Y (cubeK (K + 1) (Fin.cons (a - a') h) g)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun a' _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (h00 a) (h00 a'))]
      refine le_of_eq ?_
      have : (fun u => G (u + a - a') * (starRingEnd ℂ) (G u)) =
          cubeK (K + 1) (Fin.cons (a - a') h) g := by
        rw [← dstep_cube]
        funext u; simp [H4.Int.claim_block_deletion_dstep, add_sub_assoc, hG]
      rw [this]
    unfold errS
    linarith
  have hΦ0 : ∀ h : Fin K → ℤ, 0 ≤ ‖avg Y (cubeK K h g)‖ := fun h => norm_nonneg _
  calc (EE T π (fun h => ‖avg Y (cubeK K h g)‖)) ^ 2
      ≤ EE T π (fun h => ‖avg Y (cubeK K h g)‖ ^ 2) := E_sq_le T π h0 h1 _ hΦ0 2
    _ ≤ EE T π (fun h => ∑ a ∈ T0, ∑ a' ∈ T0, π0 a * π0 a' *
          ‖avg Y (cubeK (K + 1) (Fin.cons (a - a') h) g)‖ + errS S Y) :=
        H4.Int.claim_block_deletion_E_mono T π h0 _ _ (fun t _ t' _ => hpt _)
    _ = _ := by
        rw [H4.Int.claim_block_deletion_E_const T π h1, E_mix, E_cons]

/-- **monotonicity, `m` coordinates**: the old coordinates (laws `T', π'`) sit at the indices
`m, …, m + K - 1` of the new law vector `T, π`; the first `m` coordinates are arbitrary laws on
`[-S, S]`. -/
theorem mono_iter (Y : ℕ) (hY : 1 ≤ Y) (S : ℕ) (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) :
    ∀ (m K N : ℕ) (T' : Fin K → Finset ℤ) (π' : Fin K → ℤ → ℝ)
      (T : Fin N → Finset ℤ) (π : Fin N → ℤ → ℝ), N = m + K →
      (∀ i t, 0 ≤ π i t) → (∀ i, ∑ t ∈ T i, π i t = 1) → (∀ i, ∀ t ∈ T i, |t| ≤ S) →
      (∀ i t, 0 ≤ π' i t) → (∀ i, ∑ t ∈ T' i, π' i t = 1) →
      (∀ (j : Fin N) (i : Fin K), (j : ℕ) = m + i → T j = T' i ∧ π j = π' i) →
      (EE T' π' (fun h => ‖avg Y (cubeK K h g)‖)) ^ (2 ^ m) ≤
        EE T π (fun h => ‖avg Y (cubeK N h g)‖) + 2 ^ m * errS S Y := by
  intro m
  induction m with
  | zero =>
    intro K N T' π' T π hN h0 h1 hT h0' h1' hidx
    simp only [zero_add] at hN
    subst hN
    have hT' : T = T' := funext fun i => (hidx i i (by simp)).1
    have hπ' : π = π' := funext fun i => (hidx i i (by simp)).2
    subst hT' hπ'
    simp only [pow_zero, pow_one, one_mul]
    linarith [errS_nonneg S Y]
  | succ m ih =>
    intro K N T' π' T π hN h0 h1 hT h0' h1' hidx
    have hmN : m < N := by omega
    set jm : Fin N := ⟨m, hmN⟩ with hjm
    set T'' : Fin (K + 1) → Finset ℤ := Fin.cons (T jm) T' with hT''
    set π'' : Fin (K + 1) → ℤ → ℝ := Fin.cons (π jm) π' with hπ''
    have h0'' : ∀ i t, 0 ≤ π'' i t := by
      intro i t; refine Fin.cases ?_ (fun i => ?_) i
      · simp only [hπ'', Fin.cons_zero]; exact h0 _ _
      · simp only [hπ'', Fin.cons_succ]; exact h0' _ _
    have h1'' : ∀ i, ∑ t ∈ T'' i, π'' i t = 1 := by
      intro i; refine Fin.cases ?_ (fun i => ?_) i
      · simp only [hπ'', hT'', Fin.cons_zero]; exact h1 _
      · simp only [hπ'', hT'', Fin.cons_succ]; exact h1' _
    have hidx'' : ∀ (j : Fin N) (i : Fin (K + 1)), (j : ℕ) = m + i → T j = T'' i ∧ π j = π'' i := by
      intro j i hji
      cases i using Fin.cases with
      | zero =>
        have hj : j = jm := Fin.ext (by simpa using hji)
        subst hj
        simp [hT'', hπ'']
      | succ i =>
        have hji' : (j : ℕ) = m + 1 + i := by simp at hji; omega
        obtain ⟨e1, e2⟩ := hidx j i hji'
        simp only [hT'', hπ'', Fin.cons_succ]
        exact ⟨e1, e2⟩
    have hstep := mono_one Y hY S g hg K T' π' h0' h1' (T jm) (π jm) (h0 jm) (h1 jm) (hT jm)
    have hih := ih (K + 1) N T'' π'' T π (by omega) h0 h1 hT h0'' h1'' hidx''
    set X := EE T' π' (fun h => ‖avg Y (cubeK K h g)‖) with hX
    set A := EE T'' π'' (fun h => ‖avg Y (cubeK (K + 1) h g)‖) with hA
    set B := EE T π (fun h => ‖avg Y (cubeK N h g)‖) with hB
    set e := errS S Y with he
    have he0 : 0 ≤ e := errS_nonneg S Y
    have hX0 : 0 ≤ X := E_nonneg T' π' h0' _ (fun h => norm_nonneg _)
    have hX1 : X ≤ 1 := E_le_one T' π' h0' h1' _ (fun h => cube_avg_le Y hY K h g hg)
    have hA0 : 0 ≤ A := E_nonneg T'' π'' h0'' _ (fun h => norm_nonneg _)
    have hA1 : A ≤ 1 := E_le_one T'' π'' h0'' h1'' _ (fun h => cube_avg_le Y hY (K + 1) h g hg)
    have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
    have hstep' : X ^ 2 ≤ A + e := hstep
    have hp := H4.Int.claim_block_deletion_pow_le (X ^ 2) A e (by positivity) hX2 hA0 hA1 he0
      hstep' (2 ^ m)
    have hpe : X ^ (2 ^ (m + 1)) = (X ^ 2) ^ (2 ^ m) := by
      rw [← pow_mul, pow_succ, mul_comm]
    rw [hpe]
    have h2m : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; ring
    rw [h2m] at hp
    calc (X ^ 2) ^ (2 ^ m) ≤ A ^ (2 ^ m) + 2 ^ m * e := hp
      _ ≤ B + 2 ^ m * e + 2 ^ m * e := by linarith
      _ = B + 2 ^ (m + 1) * e := by ring

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.dstep_cube
#print axioms H4P.HL.UR.DC.NR1.cube_perm
#print axioms H4P.HL.UR.DC.NR1.E_perm
#print axioms H4P.HL.UR.DC.NR1.mono_one
#print axioms H4P.HL.UR.DC.NR1.mono_iter
