import Mathlib
import DigitSums.H1.TypeIMass
import DigitSums.H1.TypeIProdMeasure

/-!
# `lem:restriction` (P1.tex l. 322): random restrictions keep a fixed fraction of `L_j`

Statement. Divide the bits into units of size at most `b`, retain the units independently with
probabilities at least `p > 0` (setting the other bits to zero) and call the restriction `P_S`.
Then `𝔼_S e^{-L_j(P_S)} ≤ 2 e^{-c L_j(P)}` with an effective `c = c(j, b, p) > 0`.

Proof, following P1.tex ll. 330–366:
* thinning to a common retention `p₁ = min(p, 1/2)` (`Ep_le_Ep_of_monotone`);
* `q = p₁/2`, `k = ⌈j/q⌉` colours, the alternating restrictions `P[T]` (which vanish modulo `1`
  for `|T| > j`, `altSum_int`), inclusion–exclusion `P = ∑_T P[T]` (`mobius_powerset`), and
  domination of each colour union by a product `q`-mask give `L_j(P) ≤ K 𝔼 L_j(P_X)`,
  `K = ∑_{i ≤ j} C(k,i) 2^i` (`Lj_le_K_Ep`);
* the event `{L_j(P_S) ≤ t}` of probability `a`: `lem:mass` gives
  `L_j(P_X) ≤ t + b log 2 · |X \ S|`; the paper bounds `𝔼|X \ Y| ≤ log(1/a)/D(q‖p)` by a
  sequential coupling; we use instead the exponential-moment bound `Ep_dist_le`
  (`𝔼 d(X, A) ≤ log(1/a)/log E`, `E = (1-q)p₁/(q(1-p₁))`), which plays the same role;
* split the expectation at `t = L_j(P)/(2K)`.
-/

open Finset Complex
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.TypeI

/-! ## Generic facts about `L_j` -/

section Generic

variable {G : Type} [AddCommGroup G] [Fintype G]

lemma corr_le_one {j : ℕ} {p : G → ℂ} (hp : ∀ x, ‖p x‖ = 1) : corr j p ≤ 1 := by
  obtain ⟨a, ha, hca, -⟩ := exists_corr_eq j p
  rw [← hca]; unfold ip
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [norm_mul]
  have h1 : ‖∑ x, p x * conj (a x)‖ ≤ Fintype.card G := by
    refine (norm_sum_le _ _).trans ?_
    simp [hp, ha.1]
  calc ‖(1 / (Fintype.card G : ℂ))‖ * ‖∑ x, p x * conj (a x)‖
      ≤ ‖(1 / (Fintype.card G : ℂ))‖ * Fintype.card G :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = 1 := by
        rw [norm_div, norm_one, Complex.norm_natCast]; field_simp

lemma Lj_nonneg {j : ℕ} (hj : 2 ≤ j) {p : G → ℂ} (hp : ∀ x, ‖p x‖ = 1) : 0 ≤ Lj j p := by
  unfold Lj
  have := Real.log_nonpos (corr_pos_of_unimod hj hp).le (corr_le_one hp)
  linarith

lemma Lj_one_le (j : ℕ) : Lj j (fun _ : G => (1 : ℂ)) ≤ 0 := by
  unfold Lj
  have h1 : (1 : ℝ) ≤ corr j (fun _ : G => (1 : ℂ)) := by
    have := le_corr (fun _ : G => (1 : ℂ)) (degLT_one (G := G) j)
    rwa [ip_self (fun _ => by simp), norm_one] at this
  have := Real.log_nonneg h1
  linarith

omit [Fintype G] in
lemma degLT_prod {k : ℕ} {κ : Type} (t : Finset κ) (f : κ → G → ℂ)
    (hf : ∀ i ∈ t, DegLT k (f i)) : DegLT k (fun x => ∏ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using degLT_one (G := G) k
  | insert a t ha ih =>
    have e : (fun x => ∏ i ∈ insert a t, f i x) = f a * (fun x => ∏ i ∈ t, f i x) := by
      funext x; simp [Finset.prod_insert ha]
    rw [e]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma Lj_prod_le {j : ℕ} (hj : 2 ≤ j) {κ : Type} (t : Finset κ) (f : κ → G → ℂ)
    (hf : ∀ i ∈ t, DegLT (j + 1) (f i)) :
    Lj j (fun x => ∏ i ∈ t, f i x) ≤ ∑ i ∈ t, Lj j (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Lj_one_le (G := G) j
  | insert a t ha ih =>
    have hft : DegLT (j + 1) (fun x => ∏ i ∈ t, f i x) :=
      degLT_prod t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have e : (fun x => ∏ i ∈ insert a t, f i x) = f a * (fun x => ∏ i ∈ t, f i x) := by
      funext x; simp [Finset.prod_insert ha]
    rw [e, Finset.sum_insert ha]
    have h1 := Lj_mul_le hj (hf a (Finset.mem_insert_self a t)) hft
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    linarith

/-! ### Real lifts and the exponential -/

/-- A real lift `P` of a unimodular `p = e(P)`. -/
def lift (p : G → ℂ) : G → ℝ := fun x => Complex.arg (p x) / (2 * Real.pi)

omit [AddCommGroup G] [Fintype G] in
lemma e_lift {p : G → ℂ} (hp : ∀ x, ‖p x‖ = 1) (x : G) : Spec.e (lift p x) = p x := by
  have h := Complex.norm_mul_exp_arg_mul_I (p x)
  rw [hp x] at h
  simp only [Complex.ofReal_one, one_mul] at h
  conv_rhs => rw [← h]
  unfold Spec.e lift
  congr 1
  push_cast
  field_simp

lemma e_add (a b : ℝ) : Spec.e (a + b) = Spec.e a * Spec.e b := by
  unfold Spec.e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero : Spec.e 0 = 1 := by unfold Spec.e; simp

lemma e_finset_sum {κ : Type} (t : Finset κ) (f : κ → ℝ) :
    Spec.e (∑ i ∈ t, f i) = ∏ i ∈ t, Spec.e (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, e_add, ih]

lemma e_neg (a : ℝ) : Spec.e (-a) = conj (Spec.e a) := by
  have := e_sub 0 a
  rw [e_zero, one_mul, zero_sub] at this
  exact this.symm

lemma e_intCast (z : ℤ) : Spec.e z = 1 := (e_eq_one_iff _).2 ⟨z, rfl⟩

lemma e_neg_one_pow (k : ℕ) (a : ℝ) :
    Spec.e ((-1 : ℝ) ^ k * a) = if Even k then Spec.e a else conj (Spec.e a) := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_mul]; simp [h]
  · have h' : ¬ Even k := Nat.not_even_iff_odd.2 h
    rw [h.neg_one_pow, neg_one_mul, e_neg]; simp [h']

/-! ### Alternating sums and inclusion–exclusion -/

/-- `∑_{V ⊆ T} (-1)^{|T|-|V|} P(x + ∑_{c ∈ V} y_c)`: a `|T|`-fold difference of `P` at `x` in
the directions `y_c`, `c ∈ T`. -/
def altSum {κ : Type} (T : Finset κ) (y : κ → G) (P : G → ℝ) (x : G) : ℝ :=
  ∑ V ∈ T.powerset, (-1 : ℝ) ^ (T.card - V.card) * P (x + ∑ c ∈ V, y c)

omit [Fintype G] in
lemma altSum_insert {κ : Type} [DecidableEq κ] {T : Finset κ} {a : κ} (ha : a ∉ T)
    (y : κ → G) (P : G → ℝ) (x : G) :
    altSum (insert a T) y P x = altSum T y (fun z => P (z + y a) - P z) x := by
  unfold altSum
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
  have e1 : ∀ V ∈ T.powerset, (-1 : ℝ) ^ (T.card + 1 - V.card) * P (x + ∑ c ∈ V, y c) =
      -((-1 : ℝ) ^ (T.card - V.card) * P (x + ∑ c ∈ V, y c)) := by
    intro V hV
    have := Finset.card_le_card (Finset.mem_powerset.1 hV)
    rw [show T.card + 1 - V.card = (T.card - V.card) + 1 by omega, pow_succ]; ring
  have e2 : ∀ V ∈ T.powerset,
      (-1 : ℝ) ^ (T.card + 1 - (insert a V).card) * P (x + ∑ c ∈ insert a V, y c) =
      (-1 : ℝ) ^ (T.card - V.card) * P (x + ∑ c ∈ V, y c + y a) := by
    intro V hV
    have haV : a ∉ V := fun h => ha (Finset.mem_powerset.1 hV h)
    rw [Finset.card_insert_of_notMem haV, Finset.sum_insert haV,
      show T.card + 1 - (V.card + 1) = T.card - V.card by omega]
    congr 2; abel
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_neg_distrib]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

omit [Fintype G] in
/-- For a phase of additive degree `< |T|`, the alternating sum over `T` is an integer. -/
lemma altSum_int {κ : Type} (y : κ → G) :
    ∀ (T : Finset κ) (P : G → ℝ), DegLT T.card (fun x => Spec.e (P x)) →
      ∀ x, ∃ z : ℤ, altSum T y P x = z := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro P hP x
    have h := hP.2 (fun i => i.elim0) x
    obtain ⟨z, hz⟩ := (e_eq_one_iff _).1 h
    exact ⟨z, by simp [altSum, ← hz]⟩
  | insert a T ha ih =>
    intro P hP x
    rw [Finset.card_insert_of_notMem ha] at hP
    rw [altSum_insert ha]
    apply ih
    have h1 := hP.mder (y a)
    have e : mder (y a) (fun x => Spec.e (P x)) = fun x => Spec.e (P (x + y a) - P x) := by
      funext z; simp only [mder]; exact e_sub _ _
    rwa [e] at h1

end Generic

/-- Inclusion–exclusion: `∑_{T ⊆ K} ∑_{V ⊆ T} (-1)^{|T|-|V|} f(V) = f(K)`. -/
lemma mobius_powerset {κ : Type} (K : Finset κ) (f : Finset κ → ℝ) :
    ∑ T ∈ K.powerset, ∑ V ∈ T.powerset, (-1 : ℝ) ^ (T.card - V.card) * f V = f K := by
  classical
  induction K using Finset.induction_on generalizing f with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h2 : ∀ T ∈ K.powerset,
        ∑ V ∈ (insert a T).powerset, (-1 : ℝ) ^ ((insert a T).card - V.card) * f V =
          -∑ V ∈ T.powerset, (-1 : ℝ) ^ (T.card - V.card) * f V +
            ∑ V ∈ T.powerset, (-1 : ℝ) ^ (T.card - V.card) * f (insert a V) := by
      intro T hT
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.1 hT h)
      rw [Finset.sum_powerset_insert haT, Finset.card_insert_of_notMem haT,
        ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun V hV => ?_
        have := Finset.card_le_card (Finset.mem_powerset.1 hV)
        rw [show T.card + 1 - V.card = (T.card - V.card) + 1 by omega, pow_succ]; ring
      · refine Finset.sum_congr rfl fun V hV => ?_
        have haV : a ∉ V := fun h => haT (Finset.mem_powerset.1 hV h)
        rw [Finset.card_insert_of_notMem haV,
          show T.card + 1 - (V.card + 1) = T.card - V.card by omega]
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ih (fun V => f (insert a V))]
    ring

/-! ## Units of bits, restrictions and colourings -/

section Units

variable {n m : ℕ} (unitOf : Fin n → Fin m)

/-- Restriction to the bits of the retained units `S` (all other bits set to zero). -/
def restr (S : Finset (Fin m)) : (Fin n → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun x := fun i => if unitOf i ∈ S then x i else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases h : unitOf i ∈ S <;> simp [h]

/-- The restricted phase `P_S`. -/
def restrict (p : (Fin n → ZMod 2) → ℂ) (S : Finset (Fin m)) : (Fin n → ZMod 2) → ℂ :=
  fun x => p (restr unitOf S x)

lemma degLT_restrict {k : ℕ} {p : (Fin n → ZMod 2) → ℂ} (hp : DegLT k p) (S : Finset (Fin m)) :
    DegLT k (restrict unitOf p S) := by
  have := hp.comp_affine (restr unitOf S) 0
  simp only [add_zero] at this
  exact this

/-- Retaining fewer units lowers the cost: `S ⊆ S' ⇒ L_j(P_S) ≤ L_j(P_{S'})`. -/
lemma Lj_restrict_mono {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ} (hp : DegLT (j + 1) p)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    Lj j (restrict unitOf p S) ≤ Lj j (restrict unitOf p S') := by
  have e : restrict unitOf p S = fun x => restrict unitOf p S' (restr unitOf S x + 0) := by
    funext x; simp only [restrict, add_zero]; congr 1; funext i
    simp only [restr, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hi : unitOf i ∈ S
    · simp [hi, h hi]
    · simp [hi]
  rw [e]; exact Lj_comp_affine hj (degLT_restrict unitOf hp S') (restr unitOf S) 0

/-- By `lem:mass`, `L_j(P_X) ≤ L_j(P_{X ∩ S}) + b log 2 · |X \ S|` for units of size `≤ b`. -/
lemma Lj_restrict_le_inter {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ}
    (hp : DegLT (j + 1) p) (b : ℕ) (hb : ∀ u, (univ.filter (fun i => unitOf i = u)).card ≤ b)
    (X S : Finset (Fin m)) :
    Lj j (restrict unitOf p X) ≤
      Lj j (restrict unitOf p (X ∩ S)) + (b * (X \ S).card : ℕ) * Real.log 2 := by
  classical
  set B := univ.filter (fun i => unitOf i ∈ X \ S) with hBdef
  have e : restrict unitOf p (X ∩ S) = fun x => restrict unitOf p X (zeroOut B x) := by
    funext x; simp only [restrict]; congr 1; funext i
    simp only [restr, zeroOut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hBdef, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_inter]
    by_cases h1 : unitOf i ∈ X <;> by_cases h2 : unitOf i ∈ S <;> simp [h1, h2]
  have h := Lj_le_Lj_zeroOut hj (degLT_restrict unitOf hp X) B
  rw [← e] at h
  have hB : B.card ≤ b * (X \ S).card :=
    Finset.card_le_mul_card_image_of_maps_to (f := unitOf)
      (fun i hi => (Finset.mem_filter.1 hi).2) b (fun u _ => by
        refine le_trans (Finset.card_le_card fun i hi => ?_) (hb u)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2)
  have hB' : (B.card : ℝ) ≤ (b * (X \ S).card : ℕ) := by exact_mod_cast hB
  have hlog : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/-- Units whose colour lies in `V`. -/
def colourSet {k : ℕ} (c : Fin m → Fin k) (V : Finset (Fin k)) : Finset (Fin m) :=
  univ.filter (fun u => c u ∈ V)

/-- Inclusion–exclusion over colours: for every colouring `c` of the units by `k` colours,
`L_j(P) ≤ ∑_{|T| ≤ j} ∑_{V ⊆ T} L_j(P_{∪V})` (P1.tex ll. 335–343). -/
theorem Lj_le_sum_colour {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ}
    (hp : DegLT (j + 1) p) {k : ℕ} (c : Fin m → Fin k) :
    Lj j p ≤ ∑ T ∈ (univ : Finset (Finset (Fin k))).filter (fun T => T.card ≤ j),
      ∑ V ∈ T.powerset, Lj j (restrict unitOf p (colourSet c V)) := by
  classical
  set Pr := lift p
  have hePr : ∀ x, Spec.e (Pr x) = p x := e_lift hp.1
  set y : (Fin n → ZMod 2) → Fin k → (Fin n → ZMod 2) :=
    fun x col => restr unitOf (colourSet c {col}) x
  have hr : ∀ x (V : Finset (Fin k)), restr unitOf (colourSet c V) x = 0 + ∑ col ∈ V, y x col := by
    intro x V; funext i
    simp only [zero_add, Finset.sum_apply, y, restr, colourSet, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [Finset.sum_ite_eq]
  set Ψ : Finset (Fin k) → (Fin n → ZMod 2) → ℝ := fun T x => altSum T (y x) Pr 0
  have hΨ : ∀ T x, Ψ T x = ∑ V ∈ T.powerset, (-1 : ℝ) ^ (T.card - V.card) *
      Pr (restr unitOf (colourSet c V) x) := by
    intro T x; simp only [Ψ, altSum, hr]
  have hsum : ∀ x, ∑ T ∈ (univ : Finset (Fin k)).powerset, Ψ T x = Pr x := by
    intro x
    simp_rw [hΨ]
    rw [mobius_powerset univ (fun V => Pr (restr unitOf (colourSet c V) x))]
    congr 1; funext i; simp [restr, colourSet]
  have hbig : ∀ T : Finset (Fin k), ¬ T.card ≤ j → ∀ x, ∃ z : ℤ, Ψ T x = z := by
    intro T hT x
    apply altSum_int
    have : (fun x => Spec.e (Pr x)) = p := funext hePr
    rw [this]; exact hp.mono (by omega)
  -- the product formula
  set h : Finset (Fin k) → Finset (Fin k) → (Fin n → ZMod 2) → ℂ := fun T V x =>
    if Even (T.card - V.card) then restrict unitOf p (colourSet c V) x
    else conj (restrict unitOf p (colourSet c V) x)
  have hprod : p = fun x => ∏ T ∈ (univ : Finset (Finset (Fin k))).filter (fun T => T.card ≤ j),
      ∏ V ∈ T.powerset, h T V x := by
    funext x
    rw [← hePr x, ← hsum x, Finset.powerset_univ, e_finset_sum,
      ← Finset.prod_filter_mul_prod_filter_not univ (fun T : Finset (Fin k) => T.card ≤ j)]
    have h1 : ∏ T ∈ (univ : Finset (Finset (Fin k))).filter (fun T => ¬ T.card ≤ j),
        Spec.e (Ψ T x) = 1 := by
      refine Finset.prod_eq_one fun T hT => ?_
      obtain ⟨z, hz⟩ := hbig T (Finset.mem_filter.1 hT).2 x
      rw [hz, e_intCast]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun T _ => ?_
    rw [hΨ, e_finset_sum]
    refine Finset.prod_congr rfl fun V _ => ?_
    rw [e_neg_one_pow, hePr]; rfl
  have hdeg : ∀ T V, DegLT (j + 1) (h T V) := by
    intro T V
    by_cases he : Even (T.card - V.card)
    · have : h T V = restrict unitOf p (colourSet c V) := by funext x; simp [h, he]
      rw [this]; exact degLT_restrict unitOf hp _
    · have : h T V = fun x => conj (restrict unitOf p (colourSet c V) x) := by
        funext x; simp [h, he]
      rw [this]; exact (degLT_restrict unitOf hp _).conj
  have hL : ∀ T V, Lj j (h T V) = Lj j (restrict unitOf p (colourSet c V)) := by
    intro T V
    by_cases he : Even (T.card - V.card)
    · have : h T V = restrict unitOf p (colourSet c V) := by funext x; simp [h, he]
      rw [this]
    · have : h T V = fun x => conj (restrict unitOf p (colourSet c V) x) := by
        funext x; simp [h, he]
      rw [this, Lj_conj]
  conv_lhs => rw [hprod]
  refine (Lj_prod_le hj _ _ fun T _ => degLT_prod _ _ fun V _ => hdeg T V).trans ?_
  refine Finset.sum_le_sum fun T _ => ?_
  refine (Lj_prod_le hj _ _ fun V _ => hdeg T V).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun V _ => hL T V

/-- Averaging over uniform colourings: the colour union `∪V` is a product mask with retention
`|V|/k`. -/
lemma colour_avg {k : ℕ} (hk : 0 < k) (V : Finset (Fin k)) (F : Finset (Fin m) → ℝ) :
    (1 / (k : ℝ) ^ m) * ∑ c : Fin m → Fin k, F (colourSet c V) =
      Ep (fun _ => (V.card : ℝ) / k) univ F := by
  classical
  have hfib : ∀ S : Finset (Fin m),
      ((univ : Finset (Fin m → Fin k)).filter (fun c => colourSet c V = S)) =
        Fintype.piFinset (fun u => if u ∈ S then V else univ \ V) := by
    intro S; ext c
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro rfl u
      by_cases hu : c u ∈ V
      · simp [colourSet, hu]
      · simp [colourSet, hu]
    · intro h; ext u
      simp only [colourSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have := h u
      by_cases hu : u ∈ S
      · simp only [hu, ite_true] at this; simp [hu, this]
      · simp only [hu, ite_false, Finset.mem_sdiff, Finset.mem_univ, true_and] at this
        simp [hu, this]
  have hcount : ∀ S : Finset (Fin m),
      (((univ : Finset (Fin m → Fin k)).filter (fun c => colourSet c V = S)).card : ℝ) =
        (V.card : ℝ) ^ S.card * ((k : ℝ) - V.card) ^ (univ \ S).card := by
    intro S
    rw [hfib, Fintype.card_piFinset]
    push_cast
    have hsd : ((univ \ V).card : ℝ) = (k : ℝ) - V.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.cast_sub (by
          simpa [Finset.card_univ] using Finset.card_le_univ V)]
    have hi : ∀ i, (((if i ∈ S then V else univ \ V).card : ℕ) : ℝ) =
        if i ∈ S then (V.card : ℝ) else (k : ℝ) - V.card := by
      intro i; split_ifs
      · rfl
      · exact hsd
    rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_ite]
    simp only [Finset.prod_const]
    have e1 : (univ : Finset (Fin m)).filter (fun u => u ∈ S) = S := by ext; simp
    have e2 : (univ : Finset (Fin m)).filter (fun u => u ∉ S) = univ \ S := by ext; simp
    rw [e1, e2]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsplit : ∑ c : Fin m → Fin k, F (colourSet c V) =
      ∑ S : Finset (Fin m), (V.card : ℝ) ^ S.card * ((k : ℝ) - V.card) ^ (univ \ S).card * F S := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
      (g := fun c : Fin m → Fin k => colourSet c V) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_congr rfl (fun c hc => by rw [(Finset.mem_filter.1 hc).2]),
      Finset.sum_const, nsmul_eq_mul, hcount]
  rw [hsplit, Ep, Finset.powerset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.prod_const]
  have hcard : S.card + (univ \ S).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := Finset.card_le_univ S; simp only [Fintype.card_fin] at this; omega
  rw [div_pow, show (1 : ℝ) - V.card / k = (k - V.card) / k by field_simp, div_pow,
    show (k : ℝ) ^ m = (k : ℝ) ^ S.card * (k : ℝ) ^ (univ \ S).card by rw [← pow_add, hcard]]
  field_simp

end Units

/-! ## The constant and the theorem -/

/-- Common retention after thinning, `p₁ = min(p, 1/2)`. -/
def restrP1 (p₀ : ℝ) : ℝ := min p₀ (1 / 2)

/-- `q = p₁ / 2`. -/
def restrQ (p₀ : ℝ) : ℝ := restrP1 p₀ / 2

/-- Number of colours, `k = ⌈j/q⌉` (so `k ≥ j/q`). -/
def restrK (j : ℕ) (p₀ : ℝ) : ℕ := ⌈(j : ℝ) / restrQ p₀⌉₊

/-- `K = ∑_{|T| ≤ j} 2^{|T|} = ∑_{i ≤ j} C(k,i) 2^i` (pairs `V ⊆ T ⊆ [k]` with `|T| ≤ j`). -/
def restrKK (j : ℕ) (p₀ : ℝ) : ℝ :=
  ∑ T ∈ (univ : Finset (Finset (Fin (restrK j p₀)))).filter (fun T => T.card ≤ j),
    (2 : ℝ) ^ T.card

/-- The explicit constant of `lem:restriction`:
`c = min(1/(2K), log E / (2 K b log 2))`, `E = (1-q)p₁/(q(1-p₁))`. It depends only on
`j, b, p`. -/
def restrConst (j b : ℕ) (p₀ : ℝ) : ℝ :=
  min (1 / (2 * restrKK j p₀))
    (Real.log (baseE (restrP1 p₀) (restrQ p₀)) / (2 * restrKK j p₀ * b * Real.log 2))

lemma restrP1_pos {p₀ : ℝ} (h : 0 < p₀) : 0 < restrP1 p₀ := lt_min h (by norm_num)
lemma restrP1_lt_one (p₀ : ℝ) : restrP1 p₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
lemma restrQ_pos {p₀ : ℝ} (h : 0 < p₀) : 0 < restrQ p₀ := by
  unfold restrQ; linarith [restrP1_pos h]
lemma restrQ_lt {p₀ : ℝ} (h : 0 < p₀) : restrQ p₀ < restrP1 p₀ := by
  unfold restrQ; linarith [restrP1_pos h]

lemma one_le_restrKK (j : ℕ) (p₀ : ℝ) : 1 ≤ restrKK j p₀ := by
  unfold restrKK
  have h0 : (∅ : Finset (Fin (restrK j p₀))) ∈
      (univ : Finset (Finset (Fin (restrK j p₀)))).filter (fun T => T.card ≤ j) := by simp
  have := Finset.single_le_sum (f := fun T : Finset (Fin (restrK j p₀)) => (2 : ℝ) ^ T.card)
    (fun T _ => by positivity) h0
  simpa using this

lemma restrConst_pos {j b : ℕ} (hb : 1 ≤ b) {p₀ : ℝ} (hp₀ : 0 < p₀) : 0 < restrConst j b p₀ := by
  have hK := one_le_restrKK j p₀
  have hE := one_lt_baseE (restrQ_pos hp₀) (restrQ_lt hp₀) (restrP1_lt_one p₀)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  unfold restrConst
  refine lt_min (by positivity) (div_pos (Real.log_pos hE) ?_)
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  positivity

section Main

variable {n m : ℕ} (unitOf : Fin n → Fin m)

/-- Step 1 of the proof: `L_j(P) ≤ K 𝔼_X L_j(P_X)` for a product `q`-mask `X`. -/
lemma Lj_le_K_Ep {j : ℕ} (hj : 2 ≤ j) {p₀ : ℝ} (hp₀ : 0 < p₀) {p : (Fin n → ZMod 2) → ℂ}
    (hp : DegLT (j + 1) p) :
    Lj j p ≤ restrKK j p₀ *
      Ep (fun _ => restrQ p₀) univ (fun S => Lj j (restrict unitOf p S)) := by
  classical
  set k := restrK j p₀
  set q := restrQ p₀
  have hq := restrQ_pos hp₀
  have hq1 : q < 1 := (restrQ_lt hp₀).trans (restrP1_lt_one p₀)
  have hkq : (j : ℝ) / q ≤ k := Nat.le_ceil _
  have hjpos : (0 : ℝ) < j / q := div_pos (by exact_mod_cast (by omega : 0 < j)) hq
  have hk : 0 < k := by exact_mod_cast hjpos.trans_le hkq
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set f : Finset (Fin m) → ℝ := fun S => Lj j (restrict unitOf p S)
  have hfm : ∀ S S', S ⊆ S' → f S ≤ f S' := fun S S' h => Lj_restrict_mono unitOf hj hp h
  set small := (univ : Finset (Finset (Fin k))).filter (fun T => T.card ≤ j)
  -- average the colouring bound over uniform colourings
  have hcolour : ∀ c : Fin m → Fin k,
      Lj j p ≤ ∑ T ∈ small, ∑ V ∈ T.powerset, f (colourSet c V) :=
    fun c => Lj_le_sum_colour unitOf hj hp c
  have hcardc : (Fintype.card (Fin m → Fin k) : ℝ) = (k : ℝ) ^ m := by
    simp
  have havg : Lj j p ≤ (1 / (k : ℝ) ^ m) *
      ∑ c : Fin m → Fin k, ∑ T ∈ small, ∑ V ∈ T.powerset, f (colourSet c V) := by
    have := Finset.sum_le_sum (s := (univ : Finset (Fin m → Fin k))) fun c _ => hcolour c
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardc] at this
    have hkm : (0 : ℝ) < (k : ℝ) ^ m := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀' hkm]; exact this
  refine havg.trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold restrKK
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  have hTj : T.card ≤ j := (Finset.mem_filter.1 hT).2
  rw [Finset.sum_comm, Finset.mul_sum]
  have h2 : (2 : ℝ) ^ T.card * Ep (fun _ => q) univ f =
      ∑ V ∈ T.powerset, Ep (fun _ => q) univ f := by
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  rw [h2]
  refine Finset.sum_le_sum fun V hV => ?_
  rw [colour_avg hk V f]
  have hVk : (V.card : ℝ) / k ≤ q := by
    have hV : V.card ≤ j := (Finset.card_le_card (Finset.mem_powerset.1 hV)).trans hTj
    rw [div_le_iff₀ hk']
    have : (j : ℝ) ≤ k * q := by rw [div_le_iff₀ hq] at hkq; linarith
    have hV' : (V.card : ℝ) ≤ j := by exact_mod_cast hV
    linarith
  refine Ep_le_Ep_of_monotone _ _ univ (fun _ _ => ⟨by positivity, ?_⟩)
    (fun _ _ => ⟨hq.le, hq1.le⟩) (fun _ _ => hVk) f hfm
  rw [div_le_one hk']
  exact_mod_cast (Finset.card_le_univ V).trans (by simp)

/-- **`lem:restriction`** (P1.tex l. 322). Let the `n` bits be divided into `m` units of size at
most `b ≥ 1` (`unitOf` assigns a unit to each bit), retain unit `u` independently with
probability `π u ∈ [p, 1]` (`p > 0`), and let `P_S` be the restriction of `P` that sets the bits
of the other units to zero. For a binary phase `e(P)` of additive degree at most `j ≥ 2`,
`𝔼_S e^{-L_j(P_S)} ≤ 2 e^{-c L_j(P)}` with the explicit `c = restrConst j b p > 0`
(`restrConst_pos`), which depends only on `j, b, p`.
Rigor: proved in Lean (standard axioms). -/
theorem lem_restriction {j b : ℕ} (hj : 2 ≤ j) (hb : 1 ≤ b) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hunit : ∀ u, (univ.filter (fun i => unitOf i = u)).card ≤ b)
    (π : Fin m → ℝ) (hπ : ∀ u, p₀ ≤ π u ∧ π u ≤ 1)
    {p : (Fin n → ZMod 2) → ℂ} (hp : DegLT (j + 1) p) :
    Ep π univ (fun S => Real.exp (- Lj j (restrict unitOf p S))) ≤
      2 * Real.exp (- restrConst j b p₀ * Lj j p) := by
  classical
  set p₁ := restrP1 p₀
  set q := restrQ p₀
  set K := restrKK j p₀
  set c := restrConst j b p₀
  set E := baseE p₁ q
  have hp₁ : 0 < p₁ := restrP1_pos hp₀
  have hp₁1 : p₁ < 1 := restrP1_lt_one p₀
  have hq : 0 < q := restrQ_pos hp₀
  have hqp : q < p₁ := restrQ_lt hp₀
  have hK : 1 ≤ K := one_le_restrKK j p₀
  have hE : 1 < E := one_lt_baseE hq hqp hp₁1
  have hlogE : 0 < Real.log E := Real.log_pos hE
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set f : Finset (Fin m) → ℝ := fun S => Lj j (restrict unitOf p S)
  have hfm : ∀ S S', S ⊆ S' → f S ≤ f S' := fun S S' h => Lj_restrict_mono unitOf hj hp h
  have hf0 : ∀ S, 0 ≤ f S := fun S => Lj_nonneg hj (degLT_restrict unitOf hp S).1
  set ℓ := Lj j p
  have hℓ : 0 ≤ ℓ := Lj_nonneg hj hp.1
  -- thinning to the common retention `p₁ ≤ π`
  have hthin : Ep π univ (fun S => Real.exp (-f S)) ≤
      Ep (fun _ => p₁) univ (fun S => Real.exp (-f S)) := by
    have h := Ep_le_Ep_of_monotone (fun _ => p₁) π univ (fun _ _ => ⟨hp₁.le, hp₁1.le⟩)
      (fun u _ => ⟨hp₀.le.trans (hπ u).1, (hπ u).2⟩)
      (fun u _ => (min_le_left _ _).trans (hπ u).1) (fun S => -Real.exp (-f S))
      (fun S S' h => by
        have := hfm S S' h
        simp only [neg_le_neg_iff]
        exact Real.exp_le_exp.2 (by linarith))
    have e1 := Ep_const_mul (fun _ => p₁) univ (-1) (fun S => Real.exp (-f S))
    have e2 := Ep_const_mul π univ (-1) (fun S => Real.exp (-f S))
    simp only [neg_one_mul] at e1 e2
    linarith
  refine hthin.trans ?_
  -- Step 1
  have h1 : ℓ ≤ K * Ep (fun _ => q) univ f := Lj_le_K_Ep unitOf hj hp₀ hp
  -- the event `A = {L_j(P_S) ≤ t}`
  set t := ℓ / (2 * K)
  set A : Finset (Fin m) → Prop := fun S => f S ≤ t
  set a := Ep (fun _ => p₁) univ (fun S => if A S then 1 else 0)
  have hsplit : Ep (fun _ => p₁) univ (fun S => Real.exp (-f S)) ≤ a + Real.exp (-t) := by
    have : Ep (fun _ => p₁) univ (fun S => Real.exp (-f S)) ≤
        Ep (fun _ => p₁) univ (fun S => (if A S then 1 else 0) + Real.exp (-t) * 1) := by
      refine Ep_mono (fun _ _ => ⟨hp₁.le, hp₁1.le⟩) fun S _ => ?_
      by_cases hA : A S
      · simp only [hA, ite_true, mul_one]
        have : Real.exp (-f S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hf0 S])
        linarith [Real.exp_pos (-t)]
      · simp only [hA, ite_false, zero_add, mul_one]
        exact Real.exp_le_exp.2 (by simp only [A, not_le] at hA; linarith)
    rw [Ep_add, Ep_const_mul, Ep_one, mul_one] at this
    exact this
  refine hsplit.trans ?_
  have hc1 : c ≤ 1 / (2 * K) := min_le_left _ _
  have hc2 : c ≤ Real.log E / (2 * K * b * Real.log 2) := min_le_right _ _
  have hc0 : 0 < c := restrConst_pos hb hp₀
  have ht : Real.exp (-t) ≤ Real.exp (-c * ℓ) := by
    apply Real.exp_le_exp.2
    have : c * ℓ ≤ 1 / (2 * K) * ℓ := mul_le_mul_of_nonneg_right hc1 hℓ
    have e : t = 1 / (2 * K) * ℓ := by simp only [t]; field_simp
    linarith
  have ha : a ≤ Real.exp (-c * ℓ) := by
    by_cases hA : ∃ S ⊆ (univ : Finset (Fin m)), A S
    · have hapos : 0 < a := Ep_ind_pos hp₁ hp₁1 hA
      -- pointwise: `L_j(P_X) ≤ t + b log 2 · d(X, A)`
      have hpt : ∀ X, f X ≤ t + b * Real.log 2 * (distTo univ A X : ℝ) := by
        intro X
        obtain ⟨S, -, hAS, hcard⟩ := distTo_spec X hA
        have h2 := Lj_restrict_le_inter unitOf hj hp b hunit X S
        have h3 : f (X ∩ S) ≤ f S := hfm _ _ Finset.inter_subset_right
        have h4 : ((b * (X \ S).card : ℕ) : ℝ) = b * (distTo univ A X : ℝ) := by
          rw [hcard]; push_cast; ring
        rw [h4] at h2
        simp only [A] at hAS
        simp only [f] at h3 hAS ⊢
        nlinarith
      have hmean : Ep (fun _ => q) univ f ≤
          t + b * Real.log 2 * Ep (fun _ => q) univ (fun X => (distTo univ A X : ℝ)) := by
        have := Ep_mono (π := fun _ => q) (s := univ) (fun _ _ => ⟨hq.le, (hqp.trans hp₁1).le⟩)
          (fun X _ => (hpt X).trans (le_of_eq (by ring :
            t + b * Real.log 2 * (distTo univ A X : ℝ) =
              t * 1 + b * Real.log 2 * (distTo univ A X : ℝ))))
        rw [Ep_add, Ep_const_mul, Ep_one, Ep_const_mul, mul_one] at this
        exact this
      have hJ := Ep_dist_le hq hqp hp₁1 univ A hA
      set D := Ep (fun _ => q) univ (fun X => (distTo univ A X : ℝ))
      -- combine: `ℓ / K ≤ t + b log 2 · D` and `D log E ≤ -log a`
      have hD : ℓ / (2 * K) ≤ b * Real.log 2 * D := by
        have : ℓ / K ≤ t + b * Real.log 2 * D := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have e : ℓ / K = 2 * t := by simp only [t]; field_simp
        linarith
      have hla : Real.log a ≤ -(Real.log E / (2 * K * b * Real.log 2)) * ℓ := by
        have hbl : 0 < b * Real.log 2 := by positivity
        have : Real.log E * (ℓ / (2 * K)) ≤ Real.log E * (b * Real.log 2 * D) :=
          mul_le_mul_of_nonneg_left hD hlogE.le
        have e : -(Real.log E / (2 * K * b * Real.log 2)) * ℓ =
            -(Real.log E * (ℓ / (2 * K))) / (b * Real.log 2) := by field_simp
        rw [e, le_div_iff₀ hbl]
        nlinarith
      calc a = Real.exp (Real.log a) := (Real.exp_log hapos).symm
        _ ≤ Real.exp (-(Real.log E / (2 * K * b * Real.log 2)) * ℓ) := Real.exp_le_exp.2 hla
        _ ≤ Real.exp (-c * ℓ) := Real.exp_le_exp.2 (by nlinarith)
    · push Not at hA
      have : a = 0 := by
        have : a = Ep (fun _ => p₁) univ (fun _ => 0) :=
          Ep_congr _ _ fun S hS => by simp [hA S hS]
        rw [this]; simp [Ep]
      rw [this]; exact (Real.exp_pos _).le
  linarith

end Main

end DigitSums.H1.TypeI
