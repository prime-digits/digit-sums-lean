import DigitSums.H4P.HL.E.TZPrintedDefs

/-!
# Linear combinations of products of `U^{D_*}` duals (the class `𝓕_K` of [TZ18, Thm 2.6])

List representation of the functions `x ↦ ∑_i c_i ∏_j 𝒟^{D_*}_{q_{ij}[L]}(g_{ij})(x)` with
`|c_i| ≤ 1`, `1 ≤ q_{ij} ≤ q_max`, `|g_{ij}| ≤ 1`, at most `Kc` terms and at most `Kl` factors
per term; closure under sums, `[-1,1]`-scalars, products, real scalars and polynomials, and the
conversion to the `Fin`-indexed form used in `R9f.TZ18_Thm2_6T`.
-/

open Finset

namespace H4P.HL.E.TZPrinted

open H4P.HL.E.R9f (dual nI)

variable {N : ℕ}

/-- A factor `(q, g) ↦ 𝒟^{D_*}_{q[L]}(g)`. -/
noncomputable def fac (Dstar : ℕ) (L : ℝ) (qg : ℕ × (ZMod N → ℝ)) (x : ZMod N) : ℝ :=
  dual (m := Dstar) (fun _ => (qg.1 : ℤ)) (fun _ => nI L) qg.2 x

/-- A product of factors. -/
noncomputable def prodEv (Dstar : ℕ) (L : ℝ) (fl : List (ℕ × (ZMod N → ℝ))) (x : ZMod N) : ℝ :=
  (fl.map fun qg => fac Dstar L qg x).prod

/-- A linear combination of products. -/
noncomputable def repEv (Dstar : ℕ) (L : ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ))))
    (x : ZMod N) : ℝ :=
  (l.map fun t => t.1 * prodEv Dstar L t.2 x).sum

def FacOK (qmax : ℝ) (qg : ℕ × (ZMod N → ℝ)) : Prop :=
  1 ≤ qg.1 ∧ (qg.1 : ℝ) ≤ qmax ∧ ∀ y, |qg.2 y| ≤ 1

def RepOK (qmax : ℝ) (Kc Kl : ℕ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) : Prop :=
  l.length ≤ Kc ∧ ∀ t ∈ l, |t.1| ≤ 1 ∧ t.2.length ≤ Kl ∧ ∀ qg ∈ t.2, FacOK qmax qg

variable {Dstar : ℕ} {L qmax : ℝ}

theorem abs_fac_le {qg : ℕ × (ZMod N → ℝ)} (h : FacOK qmax qg) (x : ZMod N) :
    |fac Dstar L qg x| ≤ 1 := by
  unfold fac
  rw [← R9f.dualT_const]
  exact R9f.abs_dualT_le_one _ _ _ (fun _ y => h.2.2 y) x

theorem abs_prodEv_le {fl : List (ℕ × (ZMod N → ℝ))} (h : ∀ qg ∈ fl, FacOK qmax qg)
    (x : ZMod N) : |prodEv Dstar L fl x| ≤ 1 := by
  unfold prodEv
  induction fl with
  | nil => simp
  | cons a fl ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    have h1 := abs_fac_le (Dstar := Dstar) (L := L) (h a (by simp)) x
    have h2 := ih fun qg hq => h qg (List.mem_cons_of_mem _ hq)
    calc |fac Dstar L a x| * |(fl.map fun qg => fac Dstar L qg x).prod| ≤ 1 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem abs_repEv_le {Kc Kl : ℕ} {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax Kc Kl l) (x : ZMod N) : |repEv Dstar L l x| ≤ Kc := by
  have hs : ∀ l' : List (ℝ × List (ℕ × (ZMod N → ℝ))), (∀ t ∈ l', |t.1| ≤ 1 ∧
      ∀ qg ∈ t.2, FacOK qmax qg) → |repEv Dstar L l' x| ≤ l'.length := by
    intro l' hl'
    induction l' with
    | nil => simp [repEv]
    | cons t l' ih =>
      unfold repEv at ih ⊢
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have ht := hl' t (by simp)
      have h1 : |t.1 * prodEv Dstar L t.2 x| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul ht.1 (abs_prodEv_le ht.2 x) (abs_nonneg _) zero_le_one).trans
          (by norm_num)
      have h2 := ih fun t' h' => hl' t' (List.mem_cons_of_mem _ h')
      push_cast
      exact (abs_add_le _ _).trans (by linarith)
  exact (hs l fun t ht => ⟨(h.2 t ht).1, (h.2 t ht).2.2⟩).trans (by exact_mod_cast h.1)

theorem RepOK.mono {Kc Kl Kc' Kl' : ℕ} {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax Kc Kl l) (hc : Kc ≤ Kc') (hl : Kl ≤ Kl') : RepOK qmax Kc' Kl' l :=
  ⟨h.1.trans hc, fun t ht => ⟨(h.2 t ht).1, (h.2 t ht).2.1.trans hl, (h.2 t ht).2.2⟩⟩

/-! ### Closure operations -/

theorem repEv_nil (x : ZMod N) : repEv Dstar L ([] : List (ℝ × List (ℕ × (ZMod N → ℝ)))) x = 0 :=
  rfl

theorem repOK_nil (Kc Kl : ℕ) :
    RepOK qmax Kc Kl ([] : List (ℝ × List (ℕ × (ZMod N → ℝ)))) :=
  ⟨by simp, fun t ht => by simp at ht⟩

theorem repEv_append (l₁ l₂ : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (x : ZMod N) :
    repEv Dstar L (l₁ ++ l₂) x = repEv Dstar L l₁ x + repEv Dstar L l₂ x := by
  unfold repEv; rw [List.map_append, List.sum_append]

theorem repOK_append {a b a' b' : ℕ} {l₁ l₂ : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h₁ : RepOK qmax a b l₁) (h₂ : RepOK qmax a' b' l₂) :
    RepOK qmax (a + a') (max b b') (l₁ ++ l₂) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add h₁.1 h₂.1, fun t ht => ?_⟩
  rcases List.mem_append.1 ht with ht | ht
  · exact ⟨(h₁.2 t ht).1, (h₁.2 t ht).2.1.trans (le_max_left _ _), (h₁.2 t ht).2.2⟩
  · exact ⟨(h₂.2 t ht).1, (h₂.2 t ht).2.1.trans (le_max_right _ _), (h₂.2 t ht).2.2⟩

/-- Scaling by `s ∈ [-1, 1]`. -/
def smulL (s : ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) :
    List (ℝ × List (ℕ × (ZMod N → ℝ))) :=
  l.map fun t => (s * t.1, t.2)

theorem repEv_smulL (s : ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (x : ZMod N) :
    repEv Dstar L (smulL s l) x = s * repEv Dstar L l x := by
  unfold repEv smulL
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp]; ring

theorem repOK_smulL {a b : ℕ} {s : ℝ} (hs : |s| ≤ 1) {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax a b l) : RepOK qmax a b (smulL s l) := by
  refine ⟨by unfold smulL; rw [List.length_map]; exact h.1, fun t ht => ?_⟩
  unfold smulL at ht
  obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
  refine ⟨?_, (h.2 t0 ht0).2.1, (h.2 t0 ht0).2.2⟩
  rw [abs_mul]
  exact (mul_le_mul hs (h.2 t0 ht0).1 (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- Products. -/
def mulL (l₁ l₂ : List (ℝ × List (ℕ × (ZMod N → ℝ)))) : List (ℝ × List (ℕ × (ZMod N → ℝ))) :=
  l₁.flatMap fun t₁ => l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)

theorem repEv_mulL (l₁ l₂ : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (x : ZMod N) :
    repEv Dstar L (mulL l₁ l₂) x = repEv Dstar L l₁ x * repEv Dstar L l₂ x := by
  induction l₁ with
  | nil => simp [mulL, repEv]
  | cons t₁ l₁ ih =>
    have e : mulL (t₁ :: l₁) l₂ = (l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)) ++ mulL l₁ l₂ := by
      simp [mulL, List.flatMap_cons]
    rw [e, repEv_append, ih]
    have h1 : repEv Dstar L (l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)) x =
        (t₁.1 * prodEv Dstar L t₁.2 x) * repEv Dstar L l₂ x := by
      unfold repEv
      rw [List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun t₂ _ => ?_
      simp only [Function.comp, prodEv, List.map_append, List.prod_append]
      ring
    rw [h1]
    unfold repEv
    rw [List.map_cons, List.sum_cons]
    ring

theorem repOK_mulL {a b a' b' : ℕ} {l₁ l₂ : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h₁ : RepOK qmax a b l₁) (h₂ : RepOK qmax a' b' l₂) :
    RepOK qmax (a * a') (b + b') (mulL l₁ l₂) := by
  constructor
  · unfold mulL
    rw [List.length_flatMap]
    have : (l₁.map fun t₁ => (l₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ++ t₂.2)).length) =
        l₁.map fun _ => l₂.length := by
      refine List.map_congr_left fun _ _ => ?_; rw [List.length_map]
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul h₁.1 h₂.1
  · intro t ht
    unfold mulL at ht
    obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.1 ht'
    refine ⟨?_, ?_, fun qg hqg => ?_⟩
    · rw [abs_mul]
      exact (mul_le_mul (h₁.2 t₁ ht₁).1 (h₂.2 t₂ ht₂).1 (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    · rw [List.length_append]; exact Nat.add_le_add (h₁.2 t₁ ht₁).2.1 (h₂.2 t₂ ht₂).2.1
    · rcases List.mem_append.1 hqg with h | h
      · exact (h₁.2 t₁ ht₁).2.2 qg h
      · exact (h₂.2 t₂ ht₂).2.2 qg h

/-- The constant `1`. -/
def oneL : List (ℝ × List (ℕ × (ZMod N → ℝ))) := [(1, [])]

theorem repEv_oneL (x : ZMod N) : repEv Dstar L (oneL (N := N)) x = 1 := by
  simp [repEv, oneL, prodEv]

theorem repOK_oneL : RepOK qmax 1 0 (oneL (N := N)) :=
  ⟨by simp [oneL], fun t ht => by simp [oneL] at ht; subst ht; simp⟩

/-- Powers. -/
def powL (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) : ℕ → List (ℝ × List (ℕ × (ZMod N → ℝ)))
  | 0 => oneL
  | m + 1 => mulL (powL l m) l

theorem repEv_powL (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (m : ℕ) (x : ZMod N) :
    repEv Dstar L (powL l m) x = repEv Dstar L l x ^ m := by
  induction m with
  | zero => simp [powL, repEv_oneL]
  | succ m ih => rw [powL, repEv_mulL, ih, pow_succ]

theorem repOK_powL {a b : ℕ} {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))} (h : RepOK qmax a b l)
    (m : ℕ) : RepOK qmax (a ^ m) (m * b) (powL l m) := by
  induction m with
  | zero => simpa [powL] using repOK_oneL
  | succ m ih =>
    rw [powL, pow_succ, Nat.succ_mul]
    exact repOK_mulL ih h

/-- `n` copies of `s • l`. -/
def repL (s : ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) : ℕ → List (ℝ × List (ℕ × (ZMod N → ℝ)))
  | 0 => []
  | n + 1 => smulL s l ++ repL s l n

theorem repEv_repL (s : ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (n : ℕ) (x : ZMod N) :
    repEv Dstar L (repL s l n) x = n * s * repEv Dstar L l x := by
  induction n with
  | zero => simp [repL, repEv_nil]
  | succ n ih => rw [repL, repEv_append, repEv_smulL, ih]; push_cast; ring

theorem repOK_repL {a b : ℕ} {s : ℝ} (hs : |s| ≤ 1) {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax a b l) (n : ℕ) : RepOK qmax (n * a) b (repL s l n) := by
  induction n with
  | zero => simpa [repL] using repOK_nil (qmax := qmax) 0 b
  | succ n ih =>
    rw [repL, Nat.succ_mul, add_comm (n * a) a]
    have := repOK_append (repOK_smulL hs h) ih
    rwa [max_self] at this

/-- Real scalar `c`: `⌈|c|⌉` copies of `(c / ⌈|c|⌉) • l`. -/
noncomputable def scalL (c : ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) :
    List (ℝ × List (ℕ × (ZMod N → ℝ))) :=
  repL (c / ⌈|c|⌉₊) l ⌈|c|⌉₊

theorem repEv_scalL (c : ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (x : ZMod N) :
    repEv Dstar L (scalL c l) x = c * repEv Dstar L l x := by
  unfold scalL
  rw [repEv_repL]
  by_cases hc : ⌈|c|⌉₊ = 0
  · rw [hc]
    have : |c| ≤ 0 := Nat.ceil_eq_zero.1 hc
    have : c = 0 := abs_nonpos_iff.1 this
    simp [this]
  · have : (⌈|c|⌉₊ : ℝ) ≠ 0 := by exact_mod_cast hc
    field_simp

theorem repOK_scalL {a b : ℕ} (c : ℝ) {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax a b l) : RepOK qmax (⌈|c|⌉₊ * a) b (scalL c l) := by
  unfold scalL
  refine repOK_repL ?_ h _
  by_cases hc : ⌈|c|⌉₊ = 0
  · simp [hc]
  · have hpos : (0 : ℝ) < ⌈|c|⌉₊ := by exact_mod_cast Nat.pos_of_ne_zero hc
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact Nat.le_ceil _

/-- Finite sums `∑_{m < n} c_m l^m`. -/
noncomputable def polyL (c : ℕ → ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) :
    ℕ → List (ℝ × List (ℕ × (ZMod N → ℝ)))
  | 0 => []
  | n + 1 => polyL c l n ++ scalL (c n) (powL l n)

theorem repEv_polyL (c : ℕ → ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (n : ℕ) (x : ZMod N) :
    repEv Dstar L (polyL c l n) x = ∑ m ∈ range n, c m * repEv Dstar L l x ^ m := by
  induction n with
  | zero => simp [polyL, repEv_nil]
  | succ n ih => rw [polyL, repEv_append, ih, repEv_scalL, repEv_powL, sum_range_succ]

/-- The size bound for `polyL`. -/
noncomputable def polyC (c : ℕ → ℝ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => polyC c a n + ⌈|c n|⌉₊ * a ^ n

theorem repOK_polyL {a b : ℕ} (c : ℕ → ℝ) {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax a b l) (n : ℕ) : RepOK qmax (polyC c a n) (n * b) (polyL c l n) := by
  induction n with
  | zero => simpa [polyL, polyC] using repOK_nil (qmax := qmax) 0 0
  | succ n ih =>
    rw [polyL, polyC]
    refine (repOK_append ih (repOK_scalL (c n) (repOK_powL h n))).mono le_rfl ?_
    exact max_le (Nat.mul_le_mul_right _ (Nat.le_succ n)) (Nat.mul_le_mul_right _ (Nat.le_succ n))

/-- Polynomial evaluation. -/
noncomputable def evalL (p : Polynomial ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) :
    List (ℝ × List (ℕ × (ZMod N → ℝ))) :=
  polyL (fun m => p.coeff m) l (p.natDegree + 1)

theorem repEv_evalL (p : Polynomial ℝ) (l : List (ℝ × List (ℕ × (ZMod N → ℝ)))) (x : ZMod N) :
    repEv Dstar L (evalL p l) x = p.eval (repEv Dstar L l x) := by
  rw [evalL, repEv_polyL, Polynomial.eval_eq_sum_range]

theorem repOK_evalL {a b : ℕ} (p : Polynomial ℝ) {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax a b l) :
    RepOK qmax (polyC (fun m => p.coeff m) a (p.natDegree + 1)) ((p.natDegree + 1) * b)
      (evalL p l) :=
  repOK_polyL _ h _

theorem polyC_mono (c : ℕ → ℝ) {a a' : ℕ} (h : a ≤ a') (n : ℕ) : polyC c a n ≤ polyC c a' n := by
  induction n with
  | zero => simp [polyC]
  | succ n ih =>
    simp only [polyC]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n))

/-! ### A single product as a representation -/

theorem repEv_single (fl : List (ℕ × (ZMod N → ℝ))) (x : ZMod N) :
    repEv Dstar L [(1, fl)] x = prodEv Dstar L fl x := by
  simp [repEv]

theorem repOK_single {b : ℕ} {fl : List (ℕ × (ZMod N → ℝ))} (hl : fl.length ≤ b)
    (h : ∀ qg ∈ fl, FacOK qmax qg) : RepOK qmax 1 b [(1, fl)] :=
  ⟨by simp, fun t ht => by simp at ht; subst ht; exact ⟨by simp, hl, h⟩⟩

/-! ### Conversion to the `Fin`-indexed form -/

theorem sum_fin_get {α : Type*} (l : List α) (φ : α → ℝ) :
    ∑ i : Fin l.length, φ (l.get i) = (l.map φ).sum := by
  rw [← List.sum_ofFn]
  show (List.ofFn (φ ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem prod_fin_get {α : Type*} (l : List α) (φ : α → ℝ) :
    ∏ i : Fin l.length, φ (l.get i) = (l.map φ).prod := by
  rw [← List.prod_ofFn]
  show (List.ofFn (φ ∘ l.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- A representation in the `Fin`-indexed form of [TZ18, (2.6)]. -/
theorem repOK_fin {Kc Kl : ℕ} {l : List (ℝ × List (ℕ × (ZMod N → ℝ)))}
    (h : RepOK qmax Kc Kl l) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (kk : Fin k → ℕ) (q : (i : Fin k) → Fin (kk i) → ℕ)
      (g : (i : Fin k) → Fin (kk i) → ZMod N → ℝ),
      k ≤ Kc ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i, kk i ≤ Kl) ∧
      (∀ i j, 1 ≤ q i j ∧ (q i j : ℝ) ≤ qmax) ∧ (∀ i j x, |g i j x| ≤ 1) ∧
      ∀ x, repEv Dstar L l x = ∑ i, c i * ∏ j, dual (m := Dstar)
        (fun _ => (q i j : ℤ)) (fun _ => nI L) (g i j) x := by
  refine ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2.length,
    fun i j => ((l.get i).2.get j).1, fun i j => ((l.get i).2.get j).2, h.1,
    fun i => (h.2 _ (List.get_mem _ _)).1, fun i => (h.2 _ (List.get_mem _ _)).2.1,
    fun i j => ⟨((h.2 _ (List.get_mem _ _)).2.2 _ (List.get_mem _ _)).1,
      ((h.2 _ (List.get_mem _ _)).2.2 _ (List.get_mem _ _)).2.1⟩,
    fun i j x => ((h.2 _ (List.get_mem _ _)).2.2 _ (List.get_mem _ _)).2.2 x, fun x => ?_⟩
  unfold repEv
  rw [← sum_fin_get l (fun t => t.1 * prodEv Dstar L t.2 x)]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  unfold prodEv
  rw [← prod_fin_get (l.get i).2 (fun qg => fac Dstar L qg x)]
  rfl

/-- A `Fin`-indexed product as a list. -/
theorem prodEv_ofFn {kk : ℕ} (q : Fin kk → ℕ) (g : Fin kk → ZMod N → ℝ) (x : ZMod N) :
    prodEv Dstar L (List.ofFn fun j => (q j, g j)) x =
      ∏ j, dual (m := Dstar) (fun _ => (q j : ℤ)) (fun _ => nI L) (g j) x := by
  unfold prodEv
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

end H4P.HL.E.TZPrinted
