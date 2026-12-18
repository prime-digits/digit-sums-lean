import Mathlib
import DigitSums.H1.TypeIECCube
import DigitSums.H1.TypeIECComp

/-!
# `lem:EC`: endpoint comparison and the fragmented cyclic-cube estimate

Final text `/tmp/final/P1.tex`, ll. 2596–2627. This file assembles the proof from the pieces in
`TypeIECChain`, `TypeIECCarry`, `TypeIECPhase`, `TypeIECComp`, `TypeIECSites`, `TypeIECLanes`,
`TypeIECVertex`, `TypeIECCond`, `TypeIECCube` and the box-norm files `TypeIBoxCube`,
`TypeIBoxNorm`.

Streamlining relative to the paper (same statement): we take `L = (j+1)B` (the paper's
`10(j+1)B` is not needed), colour *all* sites by (word, position mod `L`), pick the special
residue `r_b` in each word with a cyclic gap of `g` below it, and keep in each fragment the
selected sites from `L + r_b` on; zeroing the first `< 2L` positions of every fragment costs
`≤ 2LF₀ log 2`.

Rigor: everything here is proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

/-! ## Counting -/

/-- `#{T ⊆ α : |T| ≤ j} ≤ (e N / j)^j` for `1 ≤ j ≤ N = |α|`. -/
lemma card_small_subsets_le {α : Type*} [Fintype α] [DecidableEq α] {j : ℕ} (hj : 1 ≤ j)
    (hjN : j ≤ Fintype.card α) :
    (((univ : Finset (Finset α)).filter (fun T => T.card ≤ j)).card : ℝ) ≤
      (Real.exp 1 * Fintype.card α / j) ^ j := by
  set N := Fintype.card α with hN
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have hNj : (1 : ℝ) ≤ (N : ℝ) / j := by
    rw [le_div_iff₀ hjr, one_mul]; exact_mod_cast hjN
  have h1 : (((univ : Finset (Finset α)).filter (fun T => T.card ≤ j)).card : ℝ) =
      ∑ m ∈ range (N + 1), (N.choose m : ℝ) * (if m ≤ j then 1 else 0) := by
    rw [Finset.card_filter]
    push_cast
    rw [← Finset.powerset_univ,
      Finset.sum_powerset_apply_card (fun m => if m ≤ j then (1 : ℝ) else 0)]
    simp [nsmul_eq_mul, Finset.card_univ, N]
  rw [h1]
  have h2 : ∀ m ∈ range (N + 1), (N.choose m : ℝ) * (if m ≤ j then 1 else 0) ≤
      ((N : ℝ) / j) ^ j * ((j : ℝ) ^ m / m.factorial) := by
    intro m _
    split_ifs with hm
    · rw [mul_one]
      refine (Nat.choose_le_pow_div m N).trans ?_
      have : (N : ℝ) ^ m = ((N : ℝ) / j) ^ m * (j : ℝ) ^ m := by
        rw [← mul_pow, div_mul_cancel₀ _ hjr.ne']
      rw [this, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hNj hm) (by positivity)
    · rw [mul_zero]; positivity
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum, mul_div_assoc, mul_pow, Real.exp_one_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (by positivity) _)
    (by positivity)

/-! ## Special residues -/

/-- **Special residue with a cyclic gap** (P1.tex l. 2616, "pick one special residue in `T`
following a cyclic gap"): if `A ⊆ [0, L)` is nonempty and `|A|(g+1) < L`, some `r ∈ A` is not
of the form `t + o mod L` with `t ∈ A`, `1 ≤ o ≤ g`. Rigor: proved in Lean (standard axioms). -/
lemma exists_gap_residue {L g : ℕ} (A : Finset ℕ) (hA : A.Nonempty) (hAL : ∀ t ∈ A, t < L)
    (hcard : A.card * (g + 1) < L) :
    ∃ r ∈ A, ∀ t ∈ A, ∀ o, 1 ≤ o → o ≤ g → (t + o) % L ≠ r := by
  classical
  set U := (A ×ˢ range (g + 1)).image (fun p => (p.1 + p.2) % L) with hUdef
  have hU : U.card < (range L).card := by
    calc U.card ≤ (A ×ˢ range (g + 1)).card := card_image_le
      _ = A.card * (g + 1) := by simp [card_product]
      _ < L := hcard
      _ = _ := (card_range L).symm
  obtain ⟨z, hzL, hzU⟩ : ∃ z ∈ range L, z ∉ U := by
    by_contra h
    push Not at h
    exact absurd (card_le_card (fun z hz => h z hz)) (not_le.2 hU)
  have hzL' := mem_range.1 hzL
  have hex : ∃ m, (z + m) % L ∈ A := by
    obtain ⟨a, ha⟩ := hA
    refine ⟨a + L - z, ?_⟩
    rw [show z + (a + L - z) = a + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (hAL a ha)]
    exact ha
  have hm : (z + Nat.find hex) % L ∈ A := Nat.find_spec hex
  have hmin : ∀ m' < Nat.find hex, (z + m') % L ∉ A := fun m' h => Nat.find_min hex h
  refine ⟨(z + Nat.find hex) % L, hm, fun t ht o ho1 hog he => ?_⟩
  set m := Nat.find hex
  have htL := hAL t ht
  by_cases hom : o ≤ m
  · have h1 : t + o ≡ z + (m - o) + o [MOD L] := by
      rw [show z + (m - o) + o = z + m by omega]; exact he
    have h2 := Nat.ModEq.add_right_cancel' o h1
    have h3 : (z + (m - o)) % L = t := by
      unfold Nat.ModEq at h2; rw [← h2, Nat.mod_eq_of_lt htL]
    exact hmin (m - o) (by omega) (by rw [h3]; exact ht)
  · have h1 : t + (o - m) + m ≡ z + m [MOD L] := by
      rw [show t + (o - m) + m = t + o by omega]; exact he
    have h2 := Nat.ModEq.add_right_cancel' m h1
    apply hzU
    refine mem_image.2 ⟨(t, o - m), mem_product.2 ⟨ht, mem_range.2 (by omega)⟩, ?_⟩
    show (t + (o - m)) % L = z
    rw [h2, Nat.mod_eq_of_lt hzL']

/-! ## Small facts -/

lemma Lj_cjPow {G : Type} [AddCommGroup G] [Fintype G] (j k : ℕ) (p : G → ℂ) :
    Lj j (fun x => cjPow k (p x)) = Lj j p := by
  unfold cjPow
  by_cases he : Even k
  · simp [he]
  · simp only [he, ↓reduceIte]
    exact Lj_conj j p

lemma cjPow_one (k : ℕ) : cjPow k 1 = 1 := by unfold cjPow; split_ifs <;> simp

lemma boxNorm_le_one {X : Type*} [AddCommGroup X] [Fintype X] {u : ℕ} (π : Fin u → X →+ X)
    (s : Fin u → ℕ) {F : X → ℂ} (hF : ∀ x, ‖F x‖ = 1) : boxNorm π s F ≤ 1 := by
  unfold boxNorm
  rw [boxAvg_eq_cubeAvgS]
  exact Real.rpow_le_one (norm_nonneg _) (norm_cubeAvgS_le _ fun x => (hF x).le)
    (by positivity)

namespace ECChoice

variable {u : ℕ} {Λ : Layout u} (c : ECChoice Λ)

/-- **Box norm via the endpoint cube** (P1.tex ll. 2612–2626): for orders `s_b ≤ H`,
`‖e(Q)‖_{□(s)} ≤ 2 exp(-c_* L_j(R) / 2^{uH})`, `c_* = restrConst j B η²`.
Rigor: proved in Lean (standard axioms). -/
theorem boxNorm_le_R (hc : c.Good) (hu : 1 ≤ u) {j : ℕ} (hj : 2 ≤ j)
    {q : (Fin Λ.n → ZMod 2) → ℂ} (hq : DegLT (j + 1) q) (s : Fin u → ℕ) (hs : ∀ b, s b ≤ c.H) :
    boxNorm Λ.wordProj s (fun x => q (Λ.bitsOf x)) ≤
      2 * Real.exp (-(restrConst j c.B (c.eta ^ 2) / 2 ^ (u * c.H)) * Lj j (c.Rfun q)) := by
  set F : Λ.X → ℂ := fun x => q (Λ.bitsOf x)
  have hH : 1 ≤ c.H := Nat.one_le_two_pow
  have h1 := boxNorm_le_boxNorm Λ.wordProj s c.H hs F
  have h2 := boxNorm_le_endpoint hu Λ.wordProj c.H hH c.psi c.psi_mem F
  have d₀ : Σ _b : Fin u, Fin c.H := ⟨⟨0, hu⟩, ⟨0, hH⟩⟩
  have hnot : d₀ ∉ (univ : Finset (Σ _b : Fin u, Fin c.H)).erase d₀ :=
    Finset.notMem_erase d₀ univ
  have hu' : (univ : Finset (Σ _b : Fin u, Fin c.H)) = insert d₀ (univ.erase d₀) :=
    (Finset.insert_erase (mem_univ d₀)).symm
  have hnn : 0 ≤ (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin c.H)) c.psi F).re := by
    have := cubeAvgS_insert_nonneg hnot c.psi F
    rwa [← hu'] at this
  have h3 : (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin c.H)) c.psi F).re ≤
      2 * Real.exp (- restrConst j c.B (c.eta ^ 2) * Lj j (c.Rfun q)) :=
    (Complex.re_le_norm _).trans (c.cube_bound hc hj hq)
  set a := restrConst j c.B (c.eta ^ 2) * Lj j (c.Rfun q)
  set N : ℝ := 2 ^ (u * c.H)
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have he : (0 : ℝ) ≤ 1 / N := by positivity
  have he1 : 1 / N ≤ 1 := by rw [div_le_one (by linarith)]; exact hN
  have h4 : (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin c.H)) c.psi F).re ^ (1 / N) ≤
      2 * Real.exp (-(restrConst j c.B (c.eta ^ 2) / N) * Lj j (c.Rfun q)) := by
    refine (Real.rpow_le_rpow hnn h3 he).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.exp_mul]
    have h5 : (2 : ℝ) ^ (1 / N) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) he1
      simpa using this
    have h6 : -restrConst j c.B (c.eta ^ 2) * Lj j (c.Rfun q) * (1 / N) =
        -(restrConst j c.B (c.eta ^ 2) / N) * Lj j (c.Rfun q) := by ring
    rw [h6]
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  have h2' : boxNorm Λ.wordProj (fun _ => c.H) F ≤
      (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin c.H)) c.psi F).re ^ (1 / N) := by
    simpa [N] using h2
  exact h1.trans (h2'.trans h4)

end ECChoice

/-! ## The choice of `L`, colours, special residues and retained sites -/

/-- `L = (j+1)B`, `B = 2g+4`. -/
def ecL (j g : ℕ) : ℕ := (j + 1) * (2 * g + 4)

lemma ecL_pos (j g : ℕ) : 0 < ecL j g := by unfold ecL; positivity

namespace Layout

variable {u : ℕ} (Λ : Layout u)

/-- The colour of a site: its word and its position modulo `L`. -/
def ecCol (j g : ℕ) (i : Fin Λ.n) : Fin u × Fin (ecL j g) :=
  (Λ.word i, ⟨Λ.pos i % ecL j g, Nat.mod_lt _ (ecL_pos j g)⟩)

/-- The choice made from a colour set `T` and residues `r`: a site is retained iff its colour
lies in `T` and its position is at least `L + r_b`. -/
def ecChoice (j g : ℕ) (T : Finset (Fin u × Fin (ecL j g))) (r : Fin u → ℕ) : ECChoice Λ where
  g := g
  L := ecL j g
  r := r
  ret i := decide (Λ.ecCol j g i ∈ T ∧ ecL j g + r (Λ.word i) ≤ Λ.pos i)

variable {Λ} {j g : ℕ} {T : Finset (Fin u × Fin (ecL j g))} {r : Fin u → ℕ}

@[simp] lemma ecChoice_g : (Λ.ecChoice j g T r).g = g := rfl
@[simp] lemma ecChoice_L : (Λ.ecChoice j g T r).L = ecL j g := rfl
@[simp] lemma ecChoice_r : (Λ.ecChoice j g T r).r = r := rfl
@[simp] lemma ecChoice_ret (i : Fin Λ.n) : (Λ.ecChoice j g T r).ret i =
    decide (Λ.ecCol j g i ∈ T ∧ ecL j g + r (Λ.word i) ≤ Λ.pos i) := rfl

end Layout

/-- The residues of word `b` occurring in `T`. -/
def resSet {u L : ℕ} (T : Finset (Fin u × Fin L)) (b : Fin u) : Finset ℕ :=
  (T.filter (fun c => c.1 = b)).image (fun c => c.2.val)

lemma mem_resSet {u L : ℕ} {T : Finset (Fin u × Fin L)} {b : Fin u} {t : ℕ} :
    t ∈ resSet T b ↔ ∃ z : Fin L, (b, z) ∈ T ∧ z.val = t := by
  unfold resSet
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨⟨b', z⟩, ⟨h1, rfl⟩, rfl⟩; exact ⟨z, h1, rfl⟩
  · rintro ⟨z, h1, rfl⟩; exact ⟨(b, z), ⟨h1, rfl⟩, rfl⟩

/-- **From a component to `R`** (P1.tex ll. 2616–2625): if every word has a colour in `T`
(`|T| ≤ j`), there are special residues such that the choice is good and
`L_j(Q[T]) ≤ 2^j L_j(R) + 2 L F₀ log 2`, where `R` is `Q` restricted to the retained sites and
differenced in the special classes. Rigor: proved in Lean (standard axioms). -/
theorem comp_le_R {u j g : ℕ} {Λ : Layout u} (hj : 2 ≤ j) (hg : 1 ≤ g)
    {q : (Fin Λ.n → ZMod 2) → ℂ} (hq : DegLT (j + 1) q) (T : Finset (Fin u × Fin (ecL j g)))
    (hT : T.card ≤ j) (hall : ∀ b, ∃ z, (b, z) ∈ T) :
    ∃ r : Fin u → ℕ, (Λ.ecChoice j g T r).Good ∧
      Lj j (comp (Λ.ecCol j g) q T) ≤
        2 ^ j * Lj j ((Λ.ecChoice j g T r).Rfun q) + 2 * ecL j g * Λ.F₀ * Real.log 2 := by
  classical
  have hLpos : 0 < (ecL j g) := ecL_pos j g
  have hres : ∀ b, ∃ r ∈ resSet T b, ∀ t ∈ resSet T b, ∀ o, 1 ≤ o → o ≤ g →
      (t + o) % (ecL j g) ≠ r := by
    intro b
    refine exists_gap_residue _ ?_ ?_ ?_
    · obtain ⟨z, hz⟩ := hall b
      exact ⟨z.val, mem_resSet.2 ⟨z, hz, rfl⟩⟩
    · intro t ht
      obtain ⟨z, -, rfl⟩ := mem_resSet.1 ht
      exact z.isLt
    · have h1 : (resSet T b).card ≤ j :=
        (card_image_le.trans (card_filter_le _ _)).trans hT
      have h2 : (resSet T b).card * (g + 1) ≤ j * (g + 1) := Nat.mul_le_mul_right _ h1
      have h3 : j * (g + 1) < (ecL j g) := by
        unfold ecL
        exact Nat.mul_lt_mul'' (by omega) (by omega)
      omega
  choose r hrA hrgap using hres
  have hrL : ∀ b, r b < (ecL j g) := by
    intro b
    obtain ⟨z, -, hz⟩ := mem_resSet.1 (hrA b)
    rw [← hz]; exact z.isLt
  have hrT : ∀ b, (b, (⟨r b, hrL b⟩ : Fin (ecL j g))) ∈ T := by
    intro b
    obtain ⟨z, hz, hzr⟩ := mem_resSet.1 (hrA b)
    have : z = ⟨r b, hrL b⟩ := Fin.ext hzr
    rwa [← this]
  have hcolA : ∀ i, (Λ.ecCol j g) i ∈ T → Λ.pos i % (ecL j g) ∈ resSet T (Λ.word i) := by
    intro i hi
    exact mem_resSet.2 ⟨⟨Λ.pos i % (ecL j g), Nat.mod_lt _ hLpos⟩, hi, rfl⟩
  set c := Λ.ecChoice j g T r with hcdef
  have hgood : c.Good := by
    refine ⟨hg, hLpos, ?_, fun b => hrL b, ?_, ?_, ?_⟩
    · show 2 * g + 4 ∣ ecL j g
      unfold ecL; exact Dvd.intro_left _ rfl
    · intro i hi
      simp only [hcdef, Layout.ecChoice_ret, decide_eq_true_eq, Layout.ecChoice_L,
        Layout.ecChoice_r] at hi ⊢
      exact hi.2
    · intro i hi o ho1 hog
      simp only [hcdef, Layout.ecChoice_ret, decide_eq_true_eq, Layout.ecChoice_L,
        Layout.ecChoice_r] at hi ⊢
      have := hrgap (Λ.word i) _ (hcolA i hi.1) o ho1 hog
      rwa [Nat.mod_add_mod] at this
    · intro i h1 h2
      simp only [hcdef, Layout.ecChoice_ret, decide_eq_true_eq, Layout.ecChoice_L,
        Layout.ecChoice_r] at h1 h2 ⊢
      refine ⟨?_, h2⟩
      have : (Λ.ecCol j g) i = (Λ.word i, ⟨r (Λ.word i), hrL _⟩) := by
        unfold Layout.ecCol
        exact Prod.ext rfl (Fin.ext h1)
      rw [this]; exact hrT _
  refine ⟨r, hgood, ?_⟩
  set D := (univ : Finset (Fin Λ.n)).filter (fun i => Λ.pos i < (ecL j g) + r (Λ.word i)) with hDdef
  have hDcard : D.card ≤ Λ.F₀ * (2 * (ecL j g)) := by
    have h := Finset.card_le_card_of_injOn (fun i => (Λ.frag i, Λ.pos i))
      (s := D) (t := (univ : Finset (Fin Λ.F₀)) ×ˢ range (2 * (ecL j g))) ?_ ?_
    · simpa [card_product] using h
    · intro i hi
      have hi' := (mem_filter.1 hi).2
      simp only [coe_product, coe_univ, coe_range, Set.mem_prod, Set.mem_univ, Set.mem_Iio,
        true_and]
      have := hrL (Λ.word i)
      omega
    · intro i _ i' _ h
      simp only [Prod.mk.injEq] at h
      exact Λ.site_inj h.1 h.2
  -- the identity `R[T] = C^u Q_T`
  have e2 : ∀ (E : Finset (Fin u)) x, comp (Λ.ecCol j g) (fun z => cjPow E.card (q (c.zeta E z))) T x =
      cjPow E.card (comp (Λ.ecCol j g) (fun z => q (c.zeta E z)) T x) :=
    fun E x => congrFun (comp_cjPow (Λ.ecCol j g) E.card (fun z => q (c.zeta E z)) T) x
  have hid : ∀ x, comp (Λ.ecCol j g) (c.Rfun q) T x = cjPow u (comp (Λ.ecCol j g) q T (zeroOut D x)) := by
    intro x
    have e1 : c.Rfun q = fun z => ∏ E ∈ (univ : Finset (Finset (Fin u))),
        (fun E z => cjPow E.card (q (c.zeta E z))) E z := rfl
    rw [e1, comp_prod]
    simp only [e2]
    rw [Finset.prod_eq_single (univ : Finset (Fin u))]
    · rw [Finset.card_univ, Fintype.card_fin]
      congr 1
      unfold comp
      refine Finset.prod_congr rfl fun V hV => ?_
      dsimp only
      congr 2
      funext i
      have hVT := Finset.mem_powerset.1 hV
      simp only [ECChoice.zeta, restrC, zeroOut, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        mem_univ, implies_true, and_true, hcdef, Layout.ecChoice_ret, decide_eq_true_eq, hDdef,
        mem_filter, true_and]
      by_cases h1 : (Λ.ecCol j g) i ∈ V
      · have h1T := hVT h1
        by_cases h2 : Λ.pos i < (ecL j g) + r (Λ.word i)
        · simp [h1, h1T, h2]
        · simp [h1, h1T, h2]
      · simp [h1]
    · intro E _ hE
      obtain ⟨b, hb⟩ : ∃ b, b ∉ E := by
        by_contra h
        push Not at h
        exact hE (eq_univ_of_forall h)
      rw [comp_eq_one_of_blind (Λ.ecCol j g) (p := fun z => q (c.zeta E z)) (fun z => hq.1 _) (hrT b)
        ?_ x, cjPow_one]
      intro V y
      show q (c.zeta E (restrC (Λ.ecCol j g) (insert _ V) y)) = q (c.zeta E (restrC (Λ.ecCol j g) V y))
      congr 1
      funext i
      simp only [ECChoice.zeta, restrC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mem_insert]
      by_cases hi : (Λ.ecCol j g) i = (b, ⟨r b, hrL b⟩)
      · have hw : Λ.word i = b := congrArg Prod.fst hi
        have hp : Λ.pos i % (ecL j g) = r b := congrArg (fun z => z.2.val) hi
        have hn : ¬ (c.ret i = true ∧ (c.special i = true → Λ.word i ∈ E)) := by
          rintro ⟨hr, hs⟩
          apply hb
          rw [← hw]
          apply hs
          simp only [ECChoice.special]
          rw [hr, Bool.true_and, decide_eq_true_eq]
          show Λ.pos i % ecL j g = r (Λ.word i)
          rw [hw]; exact hp
        simp only [hn, ↓reduceIte]
      · simp [hi]
    · intro h; exact absurd (mem_univ _) h
  have hdegc : DegLT (j + 1) (comp (Λ.ecCol j g) q T) := degLT_comp (Λ.ecCol j g) hq T
  have s1 := Lj_le_Lj_zeroOut hj hdegc D
  have s2 : Lj j (fun x => comp (Λ.ecCol j g) q T (zeroOut D x)) = Lj j (comp (Λ.ecCol j g) (c.Rfun q) T) := by
    rw [show comp (Λ.ecCol j g) (c.Rfun q) T = fun x => cjPow u (comp (Λ.ecCol j g) q T (zeroOut D x)) from
      funext hid, Lj_cjPow]
  have s3 := Lj_comp_le (Λ.ecCol j g) hj (c.degLT_Rfun hq) T
  have s4 : (2 : ℝ) ^ T.card * Lj j (c.Rfun q) ≤ 2 ^ j * Lj j (c.Rfun q) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hT)
      (Lj_nonneg hj (c.degLT_Rfun hq).1)
  have s5 : (D.card : ℝ) * Real.log 2 ≤ 2 * (ecL j g) * Λ.F₀ * Real.log 2 := by
    have : (D.card : ℝ) ≤ 2 * (ecL j g) * Λ.F₀ := by
      have : (D.card : ℝ) ≤ (Λ.F₀ * (2 * (ecL j g)) : ℕ) := by exact_mod_cast hDcard
      push_cast at this; linarith
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  linarith

/-! ## Constants -/

/-- Bounds on the constant of `lem:restriction` for `0 < p ≤ 1/2`: `c ≤ 1` and
`log(1/c) ≤ log 2 + log b + j (1 + log(8/p))`. Rigor: proved in Lean (standard axioms). -/
lemma restrConst_bounds {j b : ℕ} (hj : 1 ≤ j) (hb : 1 ≤ b) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp₀' : p₀ ≤ 1 / 2) :
    restrConst j b p₀ ≤ 1 ∧
      - Real.log (restrConst j b p₀) ≤
        Real.log 2 + Real.log b + j * (1 + Real.log (8 / p₀)) := by
  have hP1 : restrP1 p₀ = p₀ := min_eq_left hp₀'
  have hQ : restrQ p₀ = p₀ / 2 := by unfold restrQ; rw [hP1]
  have hK1 := one_le_restrKK j p₀
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set k := restrK j p₀ with hkdef
  have hq0 : 0 < p₀ / 2 := by linarith
  have hq1 : p₀ / 2 ≤ 1 := by linarith
  have hk1 : (j : ℝ) / (p₀ / 2) ≤ k := by rw [hkdef]; unfold restrK; rw [hQ]; exact Nat.le_ceil _
  have hk2 : (k : ℝ) < j / (p₀ / 2) + 1 := by
    rw [hkdef]; unfold restrK; rw [hQ]; exact Nat.ceil_lt_add_one (by positivity)
  have hjj : (j : ℝ) ≤ j / (p₀ / 2) := le_div_self (by positivity) hq0 hq1
  have hjk : j ≤ k := by exact_mod_cast hjj.trans hk1
  -- `(restrKK j p₀) ≤ (8e/p)^j`
  have hKc : restrKK j p₀ ≤ 2 ^ j *
      (((univ : Finset (Finset (Fin k))).filter (fun T => T.card ≤ j)).card : ℝ) := by
    unfold restrKK
    have := Finset.sum_le_card_nsmul
      ((univ : Finset (Finset (Fin k))).filter (fun T => T.card ≤ j))
      (fun T => (2 : ℝ) ^ T.card) (2 ^ j)
      (fun T hT => pow_le_pow_right₀ (by norm_num) (mem_filter.1 hT).2)
    rw [nsmul_eq_mul] at this
    linarith
  have hcnt := card_small_subsets_le (α := Fin k) hj (by simpa using hjk)
  simp only [Fintype.card_fin] at hcnt
  have hek : Real.exp 1 * k / j ≤ Real.exp 1 * (4 / p₀) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
    rw [div_le_iff₀ (by linarith)]
    have h1 : (1 : ℝ) ≤ j / (p₀ / 2) := le_trans hjr hjj
    have h2 : (j : ℝ) / (p₀ / 2) = 4 / p₀ * j / 2 := by field_simp; ring
    linarith
  have hK : restrKK j p₀ ≤ (Real.exp 1 * (8 / p₀)) ^ j := by
    refine hKc.trans ?_
    have : (Real.exp 1 * (8 / p₀)) ^ j = 2 ^ j * (Real.exp 1 * (4 / p₀)) ^ j := by
      rw [← mul_pow]; congr 1; ring
    rw [this]
    refine mul_le_mul_of_nonneg_left (hcnt.trans ?_) (by positivity)
    exact pow_le_pow_left₀ (by positivity) hek _
  -- `log E ≥ log 2`
  have hE : 2 ≤ baseE (restrP1 p₀) (restrQ p₀) := by
    rw [hP1, hQ]; unfold baseE
    rw [le_div_iff₀ (by nlinarith)]
    nlinarith
  have hlogE : Real.log 2 ≤ Real.log (baseE (restrP1 p₀) (restrQ p₀)) :=
    Real.log_le_log (by norm_num) hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcs : 1 / (2 * (restrKK j p₀) * b) ≤ restrConst j b p₀ := by
    unfold restrConst
    refine le_min ?_ ?_
    · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hlogE
        (by positivity : (0 : ℝ) ≤ 2 * restrKK j p₀ * b)
      linarith
  have hcs0 : 0 < restrConst j b p₀ := restrConst_pos hb hp₀
  refine ⟨?_, ?_⟩
  · unfold restrConst
    refine (min_le_left _ _).trans ?_
    rw [div_le_one (by positivity)]; linarith
  · have h1 : Real.log (1 / (2 * (restrKK j p₀) * b)) ≤ Real.log (restrConst j b p₀) :=
      Real.log_le_log (by positivity) hcs
    rw [one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at h1
    have h2 : Real.log (restrKK j p₀) ≤ j * (1 + Real.log (8 / p₀)) := by
      refine (Real.log_le_log (by positivity) hK).trans (le_of_eq ?_)
      rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    linarith

lemma ECChoice.log_eight_div_eta_sq {u : ℕ} {Λ : Layout u} (c : ECChoice Λ) :
    Real.log (8 / c.eta ^ 2) = (5 + 2 * c.B + 4 * c.H) * Real.log 2 := by
  have h : (8 : ℝ) / c.eta ^ 2 = 2 ^ (5 + 2 * c.B + 4 * c.H) := by
    unfold ECChoice.eta
    have h4 : (4 : ℝ) ^ c.H = 2 ^ (2 * c.H) := by rw [pow_mul]; norm_num
    rw [h4, one_div, inv_pow, div_inv_eq_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      pow_add, pow_add]
    ring
  rw [h, Real.log_pow]
  push_cast; ring

lemma ECChoice.eta_sq_le {u : ℕ} {Λ : Layout u} (c : ECChoice Λ) : c.eta ^ 2 ≤ 1 / 2 := by
  have h1 : c.eta ≤ 1 / 2 := by
    unfold ECChoice.eta
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (1 : ℝ) ≤ 2 ^ c.B * 4 ^ c.H := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    linarith
  nlinarith [c.eta_pos]

/-- The arithmetic of `log G`. -/
lemma logG_arith {J U A B H lB l2 : ℝ} (hJ : 2 ≤ J) (hU : 1 ≤ U) (hUJ : U ≤ J) (hA : 0 ≤ A)
    (hH : 2 ≤ H) (hB0 : 0 ≤ B) (hBH : B ≤ 3 * H) (hlB : lB ≤ B) (hl2 : l2 ≤ 1) :
    J * (1 + A + lB) + J * l2 + U * H * l2 + (l2 + lB + J * (1 + (5 + 2 * B + 4 * H) * l2))
      ≤ 50 * J * (H + A) := by
  have hJ0 : 0 ≤ J := by linarith
  have h1 : J * lB ≤ J * B := mul_le_mul_of_nonneg_left hlB hJ0
  have h2 : J * l2 ≤ J := mul_le_of_le_one_right hJ0 hl2
  have hUH : 0 ≤ U * H := by nlinarith
  have h3 : U * H * l2 ≤ J * H :=
    (mul_le_of_le_one_right hUH hl2).trans (mul_le_mul_of_nonneg_right hUJ (by linarith))
  have h4 : J * ((5 + 2 * B + 4 * H) * l2) ≤ J * (5 + 2 * B + 4 * H) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by linarith) hl2) hJ0
  have h5 : J * B ≤ J * (3 * H) := mul_le_mul_of_nonneg_left hBH hJ0
  have h6 : B ≤ J * B := le_mul_of_one_le_left hB0 (by linarith)
  have h7 : J * 2 ≤ J * H := mul_le_mul_of_nonneg_left hH hJ0
  have h8 : 0 ≤ J * A := mul_nonneg hJ0 hA
  have h9 : l2 * 1 ≤ J := by linarith
  linarith

/-! ## The lemma -/

/-- `Q` is anchored on the full word set: `e(Q) = 1` as soon as all bits of some word vanish. -/
def Layout.AnchoredEC {u : ℕ} (Λ : Layout u) (q : (Fin Λ.n → ZMod 2) → ℂ) : Prop :=
  ∀ b : Fin u, ∀ y : Fin Λ.n → ZMod 2, (∀ i, Λ.word i = b → y i = 0) → q y = 1

/-- **Lemma `lem:EC`** (P1.tex ll. 2596–2627, endpoint comparison and fragmented cyclic-cube
estimate). Let `u ≤ j` (`j ≥ 2`) words be products of cyclic binary fragments (`F₀` in total,
layout `Λ`), let `q = e(Q)` have XOR degree `≤ j` and be anchored on the full word set, and let
the orders satisfy `2 ≤ s_b ≤ H = 2^g` (`g ≥ 1`), `B = 2g + 4`. Then there is `G ≥ 1` with
`log G ≤ 50 j (H + log(2u))` and
`‖e(Q)‖_{□(s)} ≤ exp(50(1 + F₀ j B) - L_j(Q)/G)` (the absolute constant is `C = 50`).
Rigor: proved in Lean (standard axioms). -/
theorem lem_EC {u j g : ℕ} (hj : 2 ≤ j) (hu1 : 1 ≤ u) (huj : u ≤ j) (Λ : Layout u)
    {q : (Fin Λ.n → ZMod 2) → ℂ} (hq : DegLT (j + 1) q) (hanch : Λ.AnchoredEC q)
    (s : Fin u → ℕ) (_hs2 : ∀ b, 2 ≤ s b) (hg : 1 ≤ g) (hsH : ∀ b, s b ≤ 2 ^ g) :
    ∃ G : ℝ, 1 ≤ G ∧ Real.log G ≤ 50 * j * (2 ^ g + Real.log (2 * u)) ∧
      boxNorm Λ.wordProj s (fun x => q (Λ.bitsOf x)) ≤
        Real.exp (50 * (1 + Λ.F₀ * j * (2 * g + 4)) - Lj j q / G) := by
  classical
  set 𝒯 := (univ : Finset (Finset (Fin u × Fin (ecL j g)))).filter (fun T => T.card ≤ j)
    with h𝒯
  have hne : 𝒯.Nonempty := ⟨∅, by simp [h𝒯]⟩
  obtain ⟨T, hT𝒯, hTmax⟩ :=
    Finset.exists_max_image 𝒯 (fun T => Lj j (comp (Λ.ecCol j g) q T)) hne
  have hTj : T.card ≤ j := (mem_filter.1 hT𝒯).2
  have hM1 : (1 : ℝ) ≤ 𝒯.card := by exact_mod_cast hne.card_pos
  have hLq : Lj j q ≤ 𝒯.card * Lj j (comp (Λ.ecCol j g) q T) := by
    refine (Lj_le_sum_comp (Λ.ecCol j g) hj hq).trans ?_
    have := Finset.sum_le_card_nsmul 𝒯 _ _ hTmax
    rwa [nsmul_eq_mul] at this
  have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hujr : (u : ℝ) ≤ j := by exact_mod_cast huj
  have hlog2u : 0 ≤ Real.log (2 * u) := Real.log_nonneg (by linarith)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF0 : (0 : ℝ) ≤ Λ.F₀ * j * (2 * g + 4) := by positivity
  by_cases hall : ∀ b, ∃ z, (b, z) ∈ T
  swap
  · -- some word misses `T`: the component is trivial by anchoring, so `L_j(Q) ≤ 0`
    push Not at hall
    obtain ⟨b, hb⟩ := hall
    have h1 : comp (Λ.ecCol j g) q T = fun _ => 1 := by
      funext x
      unfold comp
      refine prod_eq_one fun V hV => ?_
      rw [hanch b _ ?_, cjPow_one]
      intro i hi
      simp only [restrC, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      refine ite_eq_right_iff.2 fun hcol => absurd hcol ?_
      intro hcol
      have := mem_powerset.1 hV hcol
      unfold Layout.ecCol at this
      rw [hi] at this
      exact hb _ this
    have h2 : Lj j q ≤ 0 := hLq.trans (by
      rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Lj_one_le j))
    refine ⟨1, le_rfl, by rw [Real.log_one]; positivity, ?_⟩
    refine (boxNorm_le_one _ _ fun x => hq.1 _).trans ?_
    apply Real.one_le_exp
    rw [div_one]
    linarith
  · obtain ⟨r, hgood, hcomp⟩ := comp_le_R hj hg hq T hTj hall
    set c := Λ.ecChoice j g T r with hcdef
    have hbox := c.boxNorm_le_R hgood hu1 hj hq s hsH
    have hB1 : 1 ≤ c.B := by show 1 ≤ 2 * g + 4; omega
    obtain ⟨hcs1, hcslog⟩ := restrConst_bounds (by omega : 1 ≤ j) hB1
      (pow_pos c.eta_pos 2) c.eta_sq_le
    have hcs0 : 0 < restrConst j c.B (c.eta ^ 2) :=
      restrConst_pos hB1 (pow_pos c.eta_pos 2)
    rw [c.log_eight_div_eta_sq] at hcslog
    set cs := restrConst j c.B (c.eta ^ 2) with hcsdef
    set N : ℝ := 2 ^ (u * c.H) with hNdef
    set M : ℝ := (𝒯.card : ℝ) with hMdef
    set R := Lj j (c.Rfun q) with hRdef
    have hR : 0 ≤ R := Lj_nonneg hj (c.degLT_Rfun hq).1
    have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hBr : (c.B : ℝ) = 2 * g + 4 := by show ((2 * g + 4 : ℕ) : ℝ) = _; push_cast; ring
    have hHr : (c.H : ℝ) = 2 ^ g := by show ((2 ^ g : ℕ) : ℝ) = _; push_cast; ring
    have hLr : (ecL j g : ℝ) = (j + 1) * (2 * g + 4) := by unfold ecL; push_cast; ring
    set G := M * 2 ^ j * N / cs with hGdef
    have hGM : M ≤ G := by
      rw [hGdef, le_div_iff₀ hcs0]
      have : cs ≤ 2 ^ j * N := hcs1.trans (one_le_mul_of_one_le_of_one_le h2j hN1)
      nlinarith
    have hG0 : 0 < G := by linarith
    refine ⟨G, hM1.trans hGM, ?_, ?_⟩
    · -- `log G`
      have hcard : Fintype.card (Fin u × Fin (ecL j g)) = u * ecL j g := by simp
      have hjN : j ≤ Fintype.card (Fin u × Fin (ecL j g)) := by
        rw [hcard]
        have : j ≤ ecL j g := by unfold ecL; nlinarith
        exact this.trans (Nat.le_mul_of_pos_left _ hu1)
      have hM := card_small_subsets_le (α := Fin u × Fin (ecL j g)) (by omega) hjN
      rw [← h𝒯, ← hMdef, hcard] at hM
      have hM' : M ≤ (Real.exp 1 * (2 * u * c.B)) ^ j := by
        refine hM.trans (pow_le_pow_left₀ (by positivity) ?_ _)
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
        rw [div_le_iff₀ (by linarith)]
        push_cast
        rw [hLr, hBr]
        have : (0 : ℝ) ≤ u * (2 * g + 4) := by positivity
        nlinarith
      have hlogM : Real.log M ≤ j * (1 + Real.log (2 * u) + Real.log c.B) := by
        refine (Real.log_le_log (by linarith) hM').trans (le_of_eq ?_)
        rw [Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
          Real.log_mul (by positivity) (by positivity)]
        ring
      have hlogG : Real.log G = Real.log M + j * Real.log 2 + (u * c.H) * Real.log 2 -
          Real.log cs := by
        rw [hGdef, Real.log_div (by positivity) hcs0.ne', Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
          hNdef, Real.log_pow]
        push_cast; ring
      have hBH : (c.B : ℝ) ≤ 3 * c.H := by
        have : c.B ≤ 3 * c.H := by
          show 2 * g + 4 ≤ 3 * 2 ^ g
          have h1 : g < 2 ^ g := Nat.lt_two_pow_self
          have h2 : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
          omega
        exact_mod_cast this
      have hH2 : (2 : ℝ) ≤ c.H := by
        rw [hHr]; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hg)
      have hlB : Real.log c.B ≤ c.B := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < c.B by positivity); linarith
      have key := logG_arith (J := j) (U := u) (A := Real.log (2 * u)) (B := c.B) (H := c.H)
        (lB := Real.log c.B) (l2 := Real.log 2) hjr hur hujr hlog2u hH2 (by positivity) hBH hlB hl2.le
      rw [hlogG, ← hHr]
      have : (j : ℝ) * (1 + Real.log (2 * ↑u) + Real.log ↑c.B) + j * Real.log 2 +
          u * c.H * Real.log 2 - Real.log cs ≤ (j : ℝ) * (1 + Real.log (2 * ↑u) +
          Real.log ↑c.B) + j * Real.log 2 + u * c.H * Real.log 2 + (Real.log 2 +
          Real.log c.B + j * (1 + (5 + 2 * c.B + 4 * c.H) * Real.log 2)) := by
        have := hcslog; push_cast at this ⊢; linarith
      linarith
    · -- the box norm
      have hclaim : Lj j q / G ≤ cs / N * R + 2 * ecL j g * Λ.F₀ := by
        rw [div_le_iff₀ hG0]
        have e : (cs / N * R + 2 * ecL j g * Λ.F₀) * G =
            M * 2 ^ j * R + 2 * ecL j g * Λ.F₀ * G := by
          rw [hGdef]; field_simp
        rw [e]
        have hX : (0 : ℝ) ≤ 2 * ecL j g * Λ.F₀ := by positivity
        have h1 : Lj j q ≤ M * (2 ^ j * R + 2 * ecL j g * Λ.F₀ * Real.log 2) :=
          hLq.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
        have h2 : M * (2 * ecL j g * Λ.F₀ * Real.log 2) ≤ 2 * ecL j g * Λ.F₀ * G := by
          have : M * (2 * ecL j g * Λ.F₀ * Real.log 2) ≤ M * (2 * ecL j g * Λ.F₀) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hX hl2.le) (by positivity)
          refine this.trans (le_of_eq_of_le (mul_comm _ _) ?_)
          exact mul_le_mul_of_nonneg_left hGM hX
        linarith
      refine hbox.trans ?_
      rw [show (2 : ℝ) * Real.exp (-(cs / N) * R) = Real.exp (Real.log 2 + -(cs / N) * R) by
        rw [Real.exp_add, Real.exp_log (by norm_num)]]
      apply Real.exp_le_exp.2
      have hL2 : 2 * (ecL j g : ℝ) * Λ.F₀ ≤ 4 * (Λ.F₀ * j * (2 * g + 4)) := by
        rw [hLr]
        have : (0 : ℝ) ≤ Λ.F₀ * (2 * g + 4) := by positivity
        calc 2 * ((j + 1) * (2 * g + 4)) * (Λ.F₀ : ℝ) = (2 * (j + 1)) * (Λ.F₀ * (2 * g + 4)) := by
              ring
          _ ≤ (4 * j) * (Λ.F₀ * (2 * g + 4)) :=
              mul_le_mul_of_nonneg_right (by linarith) this
          _ = _ := by ring
      have : -(cs / N) * R = -(cs / N * R) := by ring
      rw [this]
      linarith only [hclaim, hL2, hl2, hF0]

end DigitSums.H1.TypeI
