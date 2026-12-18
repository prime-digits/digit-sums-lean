import Mathlib
import DigitSums.H1.Spec

/-!
# `lem:mass` (P1.tex l. 301): the lower-degree expansion cost `L_j`

Final text `/tmp/final/P1.tex`, Section `sec:box` (ll. 289–320).

A phase `P : G → ℝ/ℤ` on a finite abelian group has *additive degree `< k`* when all its
`k`-fold differences `Δ_{h_1} ⋯ Δ_{h_k} P` vanish (P1.tex l. 207). We work with the unimodular
function `g = e(P)`: the difference `Δ_h P` becomes the multiplicative difference
`(∂_h g)(x) = g(x+h) · conj (g x)`, and `Δ_{h_1} ⋯ Δ_{h_k} P ≡ 0` becomes
`∂_{h_1} ⋯ ∂_{h_k} g ≡ 1` (`degLT_e_iff` below records the equivalence for real lifts `P`).

With the normalized inner product `⟪f, g⟫ = 𝔼_x f(x) conj (g x)`,
`L_j(P) = - log max_{deg A < j} |𝔼_x e(P(x) - A(x))| = - log max_{a} ‖⟪e(P), a⟫‖`
(P1.tex l. 291), the maximum over unimodular `a` of additive degree `< j`. The maximum exists:
the paper uses finiteness of the dictionary up to constants; here we use compactness of the
dictionary (a closed bounded subset of the finite-dimensional space `G → ℂ`), which gives the
same maximum.
-/

open Finset Complex
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.TypeI

variable {G : Type} [AddCommGroup G]

/-! ## Multiplicative differences and additive degree -/

/-- Multiplicative difference `(∂_h g)(x) = g(x+h) · conj (g x)`; for `g = e(P)` this is
`e(Δ_h P)`. -/
def mder (h : G) (g : G → ℂ) : G → ℂ := fun x => g (x + h) * conj (g x)

/-- Iterated multiplicative difference `∂_{h_{k-1}} ⋯ ∂_{h_0} g` (the first direction is
applied first). -/
def mderIter : (k : ℕ) → (Fin k → G) → (G → ℂ) → (G → ℂ)
  | 0, _, g => g
  | k + 1, hs, g => mderIter k (Fin.tail hs) (mder (hs 0) g)

/-- `g` is a unimodular phase of additive degree `< k`: `‖g‖ = 1` and every `k`-fold
multiplicative difference is identically `1`. Additive degree `≤ d` is `DegLT (d+1)`. -/
def DegLT (k : ℕ) (g : G → ℂ) : Prop :=
  (∀ x, ‖g x‖ = 1) ∧ ∀ (hs : Fin k → G) (x : G), mderIter k hs g x = 1

/-! ### Algebra of `mder` -/

lemma mder_mul (h : G) (f g : G → ℂ) : mder h (f * g) = mder h f * mder h g := by
  funext x; simp only [mder, Pi.mul_apply, map_mul]; ring

lemma mder_conj (h : G) (g : G → ℂ) :
    mder h (fun x => conj (g x)) = fun x => conj (mder h g x) := by
  funext x; simp [mder, map_mul]

lemma mder_comp_add (h y : G) (g : G → ℂ) :
    mder h (fun x => g (x + y)) = fun x => mder h g (x + y) := by
  funext x; simp only [mder]; rw [show x + h + y = x + y + h by abel]

lemma mder_comp_hom {G' : Type} [AddCommGroup G'] (T : G' →+ G) (h : G') (g : G → ℂ) :
    mder h (fun x => g (T x)) = fun x => mder (T h) g (T x) := by
  funext x; simp [mder, map_add]

lemma mder_const (h : G) (c : ℂ) (hc : ‖c‖ = 1) : mder h (fun _ => c) = fun _ => 1 := by
  funext x
  simp only [mder]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp

lemma mder_comm (h₁ h₂ : G) (g : G → ℂ) : mder h₁ (mder h₂ g) = mder h₂ (mder h₁ g) := by
  funext x
  simp only [mder, map_mul, Complex.conj_conj]
  rw [show x + h₁ + h₂ = x + h₂ + h₁ by abel]; ring

lemma mderIter_mul (k : ℕ) : ∀ (hs : Fin k → G) (f g : G → ℂ),
    mderIter k hs (f * g) = mderIter k hs f * mderIter k hs g := by
  induction k with
  | zero => intro hs f g; rfl
  | succ k ih => intro hs f g; simp only [mderIter]; rw [mder_mul, ih]

lemma mderIter_conj (k : ℕ) : ∀ (hs : Fin k → G) (g : G → ℂ),
    mderIter k hs (fun x => conj (g x)) = fun x => conj (mderIter k hs g x) := by
  induction k with
  | zero => intro hs g; rfl
  | succ k ih => intro hs g; simp only [mderIter]; rw [mder_conj, ih]

lemma mderIter_comp_add (k : ℕ) : ∀ (hs : Fin k → G) (y : G) (g : G → ℂ),
    mderIter k hs (fun x => g (x + y)) = fun x => mderIter k hs g (x + y) := by
  induction k with
  | zero => intro hs y g; rfl
  | succ k ih => intro hs y g; simp only [mderIter]; rw [mder_comp_add, ih]

lemma mderIter_comp_hom {G' : Type} [AddCommGroup G'] (T : G' →+ G) (k : ℕ) :
    ∀ (hs : Fin k → G') (g : G → ℂ),
    mderIter k hs (fun x => g (T x)) = fun x => mderIter k (fun i => T (hs i)) g (T x) := by
  induction k with
  | zero => intro hs g; rfl
  | succ k ih =>
    intro hs g; simp only [mderIter]; rw [mder_comp_hom, ih]; rfl

lemma mderIter_mder (k : ℕ) : ∀ (hs : Fin k → G) (h : G) (g : G → ℂ),
    mderIter k hs (mder h g) = mder h (mderIter k hs g) := by
  induction k with
  | zero => intro hs h g; rfl
  | succ k ih =>
    intro hs h g; simp only [mderIter]; rw [mder_comm, ih]

lemma norm_mder {g : G → ℂ} (hg : ∀ x, ‖g x‖ = 1) (h : G) (x : G) : ‖mder h g x‖ = 1 := by
  simp [mder, hg]

lemma norm_mderIter (k : ℕ) : ∀ (hs : Fin k → G) {g : G → ℂ}, (∀ x, ‖g x‖ = 1) →
    ∀ x, ‖mderIter k hs g x‖ = 1 := by
  induction k with
  | zero => intro hs g hg x; exact hg x
  | succ k ih => intro hs g hg x; exact ih _ (norm_mder hg _) x

/-! ### Closure properties of `DegLT` -/

lemma degLT_one (k : ℕ) : DegLT k (fun _ : G => (1 : ℂ)) := by
  refine ⟨fun _ => by simp, ?_⟩
  induction k with
  | zero => intro hs x; rfl
  | succ k ih =>
    intro hs x; simp only [mderIter]
    rw [mder_const _ _ (by simp)]; exact ih _ x

lemma DegLT.mul {k : ℕ} {f g : G → ℂ} (hf : DegLT k f) (hg : DegLT k g) : DegLT k (f * g) :=
  ⟨fun x => by simp [hf.1 x, hg.1 x], fun hs x => by
    rw [mderIter_mul]; simp [hf.2 hs x, hg.2 hs x]⟩

lemma DegLT.conj {k : ℕ} {g : G → ℂ} (hg : DegLT k g) : DegLT k (fun x => conj (g x)) :=
  ⟨fun x => by simp [hg.1 x], fun hs x => by rw [mderIter_conj]; simp [hg.2 hs x]⟩

lemma DegLT.comp_add {k : ℕ} {g : G → ℂ} (hg : DegLT k g) (y : G) :
    DegLT k (fun x => g (x + y)) :=
  ⟨fun x => hg.1 _, fun hs x => by rw [mderIter_comp_add]; exact hg.2 hs _⟩

/-- Pullback along an affine map `x ↦ T x + y` preserves additive degree. -/
lemma DegLT.comp_affine {G' : Type} [AddCommGroup G'] {k : ℕ} {g : G → ℂ} (hg : DegLT k g)
    (T : G' →+ G) (y : G) : DegLT k (fun x => g (T x + y)) := by
  have h1 := hg.comp_add y
  refine ⟨fun x => hg.1 _, fun hs x => ?_⟩
  have := mderIter_comp_hom T k hs (fun z => g (z + y))
  rw [this]; exact h1.2 _ _

/-- One difference lowers the degree: if `g` has degree `< k+1` then `∂_h g` has degree `< k`. -/
lemma DegLT.mder {k : ℕ} {g : G → ℂ} (hg : DegLT (k + 1) g) (h : G) : DegLT k (mder h g) := by
  refine ⟨norm_mder hg.1 h, fun hs x => ?_⟩
  have := hg.2 (Fin.cons h hs) x
  simp only [mderIter] at this
  simpa [Fin.tail_cons] using this

/-- Degree `< k` implies degree `< k + 1`. -/
lemma DegLT.succ {k : ℕ} {g : G → ℂ} (hg : DegLT k g) : DegLT (k + 1) g := by
  refine ⟨hg.1, fun hs x => ?_⟩
  simp only [mderIter]
  rw [mderIter_mder]
  have h1 : mderIter k (Fin.tail hs) g = fun _ => 1 := funext (hg.2 _)
  rw [h1, mder_const _ _ (by simp)]

lemma DegLT.mono {k l : ℕ} (hkl : k ≤ l) {g : G → ℂ} (hg : DegLT k g) : DegLT l g := by
  induction l, hkl using Nat.le_induction with
  | base => exact hg
  | succ l _ ih => exact ih.succ

/-! ## Bridge with real-valued phases (`DegLT` is the paper's additive degree) -/

section Bridge

/-- Iterated additive difference `Δ_{h_{k-1}} ⋯ Δ_{h_0} P` of a real lift `P : G → ℝ`. -/
def diffIter : (k : ℕ) → (Fin k → G) → (G → ℝ) → (G → ℝ)
  | 0, _, P => P
  | k + 1, hs, P => diffIter k (Fin.tail hs) (fun x => P (x + hs 0) - P x)

lemma e_sub (a b : ℝ) : Spec.e a * conj (Spec.e b) = Spec.e (a - b) := by
  unfold Spec.e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma norm_e (a : ℝ) : ‖Spec.e a‖ = 1 := by
  unfold Spec.e
  rw [Complex.norm_exp]
  simp

lemma e_eq_one_iff (a : ℝ) : Spec.e a = 1 ↔ ∃ m : ℤ, a = m := by
  unfold Spec.e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (a : ℂ) = m := by
      apply mul_left_cancel₀ h2; rw [hm]; ring
    exact_mod_cast this
  · rintro ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩

lemma mderIter_e (k : ℕ) : ∀ (hs : Fin k → G) (P : G → ℝ),
    mderIter k hs (fun x => Spec.e (P x)) = fun x => Spec.e (diffIter k hs P x) := by
  induction k with
  | zero => intro hs P; rfl
  | succ k ih =>
    intro hs P
    simp only [mderIter, diffIter]
    have : mder (hs 0) (fun x => Spec.e (P x)) = fun x => Spec.e (P (x + hs 0) - P x) := by
      funext x; simp only [mder]; exact e_sub _ _
    rw [this, ih]

/-- `DegLT k (e ∘ P)` holds exactly when every `k`-fold difference of `P` is integral, i.e.
`P mod 1` has additive degree `< k` in the sense of P1.tex l. 207. -/
lemma degLT_e_iff (k : ℕ) (P : G → ℝ) :
    DegLT k (fun x => Spec.e (P x)) ↔
      ∀ (hs : Fin k → G) (x : G), ∃ m : ℤ, diffIter k hs P x = m := by
  constructor
  · intro h hs x
    have := h.2 hs x
    rw [mderIter_e] at this
    exact (e_eq_one_iff _).1 this
  · intro h
    refine ⟨fun x => norm_e _, fun hs x => ?_⟩
    rw [mderIter_e]; exact (e_eq_one_iff _).2 (h hs x)

end Bridge

/-! ## The cost `L_j` -/

section Cost

variable [Fintype G]

/-- Normalized inner product `⟪f, g⟫ = 𝔼_x f(x) conj (g x)`. -/
def ip (f g : G → ℂ) : ℂ := (1 / (Fintype.card G : ℂ)) * ∑ x, f x * conj (g x)

/-- `max_{deg A < j} ‖𝔼 e(P - A)‖` for `p = e(P)` (attained, `exists_corr_eq`). -/
def corr (j : ℕ) (p : G → ℂ) : ℝ := sSup ((fun a => ‖ip p a‖) '' {a | DegLT j a})

/-- The lower-degree expansion cost `L_j(P) = - log max_{deg A < j} |𝔼 e(P - A)|`
(P1.tex l. 291), for `p = e(P)`. -/
def Lj (j : ℕ) (p : G → ℂ) : ℝ := - Real.log (corr j p)

/-- The set of `ℓ¹` masses `∑ |c_α|` of exact identities `p = ∑_α c_α a_α` with every `a_α` a
unimodular phase of additive degree `< j` (finite index type). -/
def massSet (j : ℕ) (p : G → ℂ) : Set ℝ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (a : ι → G → ℂ),
    (∀ i, DegLT j (a i)) ∧ (∀ x, p x = ∑ i, c i * a i x) ∧ m = ∑ i, ‖c i‖}

/-! ### The maximum exists (compactness of the dictionary) -/

omit [Fintype G] in
lemma continuous_mder (h : G) : Continuous (fun g : G → ℂ => mder h g) := by
  apply continuous_pi; intro x
  exact (continuous_apply _).mul (Complex.continuous_conj.comp (continuous_apply _))

omit [Fintype G] in
lemma continuous_mderIter (k : ℕ) :
    ∀ hs : Fin k → G, Continuous (fun g : G → ℂ => mderIter k hs g) := by
  induction k with
  | zero => intro hs; exact continuous_id
  | succ k ih => intro hs; exact (ih _).comp (continuous_mder _)

omit [Fintype G] in
lemma isClosed_degLT (k : ℕ) : IsClosed {a : G → ℂ | DegLT k a} := by
  have : {a : G → ℂ | DegLT k a} = (⋂ x, {a : G → ℂ | ‖a x‖ = 1}) ∩
      ⋂ hs : Fin k → G, ⋂ x, {a : G → ℂ | mderIter k hs a x = 1} := by
    ext a; simp [DegLT]
  rw [this]
  exact IsClosed.inter
    (isClosed_iInter fun x => isClosed_eq (continuous_norm.comp (continuous_apply x))
      continuous_const)
    (isClosed_iInter fun hs => isClosed_iInter fun x =>
      isClosed_eq ((continuous_apply x).comp (continuous_mderIter k hs)) continuous_const)

omit [Fintype G] in
lemma isCompact_degLT [Finite G] (k : ℕ) : IsCompact {a : G → ℂ | DegLT k a} := by
  cases nonempty_fintype G
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_degLT k)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun a ha => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => (ha.1 x).le

omit [AddCommGroup G] in
lemma continuous_ip_right (p : G → ℂ) : Continuous (fun a : G → ℂ => ‖ip p a‖) := by
  unfold ip
  exact (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_const.mul (Complex.continuous_conj.comp (continuous_apply x)))).norm

/-- The maximum in the definition of `L_j` is attained. -/
lemma exists_corr_eq (j : ℕ) (p : G → ℂ) :
    ∃ a, DegLT j a ∧ ‖ip p a‖ = corr j p ∧ ∀ b, DegLT j b → ‖ip p b‖ ≤ ‖ip p a‖ := by
  obtain ⟨a, ha, hmax⟩ := (isCompact_degLT j).exists_isMaxOn ⟨_, degLT_one (G := G) j⟩
    (continuous_ip_right p).continuousOn
  have hg : IsGreatest ((fun a => ‖ip p a‖) '' {a | DegLT j a}) ‖ip p a‖ :=
    ⟨Set.mem_image_of_mem _ ha, by rintro _ ⟨b, hb, rfl⟩; exact hmax hb⟩
  exact ⟨a, ha, hg.csSup_eq.symm, fun b hb => hmax hb⟩

lemma le_corr {j : ℕ} (p : G → ℂ) {b : G → ℂ} (hb : DegLT j b) : ‖ip p b‖ ≤ corr j p := by
  obtain ⟨a, _, ha, hmax⟩ := exists_corr_eq j p
  rw [← ha]; exact hmax b hb

/-! ### Characters, and positivity of the maximum -/

omit [Fintype G] in
/-- Additive characters have additive degree `< 2` (so the dictionary contains them). -/
lemma degLT_two_addChar [Finite G] (ψ : AddChar G ℂ) : DegLT 2 (fun x => ψ x) := by
  cases nonempty_fintype G
  have hn : ∀ x, ‖ψ x‖ = 1 := fun x => AddChar.norm_apply ψ x
  have h1 : ∀ h, mder h (fun x => ψ x) = fun _ => ψ h := by
    intro h; funext x
    simp only [mder, AddChar.map_add_eq_mul]
    rw [mul_comm (ψ x), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  refine ⟨hn, fun hs x => ?_⟩
  simp only [mderIter]
  rw [h1, mder_const _ _ (hn _)]

/-- Fourier inversion against characters: a function orthogonal to every character vanishes. -/
lemma eq_zero_of_ip_addChar {p : G → ℂ} (h : ∀ ψ : AddChar G ℂ, ip p (fun x => ψ x) = 0)
    (x : G) : p x = 0 := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∑ ψ : AddChar G ℂ, ψ x * ∑ y, p y * conj (ψ y) = (Fintype.card G : ℂ) * p x := by
    have e1 : ∀ ψ : AddChar G ℂ, ψ x * ∑ y, p y * conj (ψ y) = ∑ y, p y * ψ (x - y) := by
      intro ψ; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]; ring
    simp_rw [e1]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
    simp [Finset.sum_ite_eq]
    ring
  have hz : ∀ ψ : AddChar G ℂ, ∑ y, p y * conj (ψ y) = 0 := by
    intro ψ; have := h ψ; unfold ip at this
    rcases mul_eq_zero.1 this with h0 | h0
    · simp at h0
    · exact h0
  simp only [hz, mul_zero, Finset.sum_const_zero] at key
  exact (mul_eq_zero.1 key.symm).resolve_left hcard

/-- The maximum is positive for `j ≥ 2` and `p ≢ 0` (the dictionary contains the characters). -/
lemma corr_pos {j : ℕ} (hj : 2 ≤ j) {p : G → ℂ} (hp : ∃ x, p x ≠ 0) : 0 < corr j p := by
  by_contra hneg
  push Not at hneg
  obtain ⟨x, hx⟩ := hp
  apply hx
  refine eq_zero_of_ip_addChar (fun ψ => ?_) x
  have h1 := le_corr p ((degLT_two_addChar ψ).mono hj)
  have : ‖ip p (fun x => ψ x)‖ = 0 := le_antisymm (h1.trans hneg) (norm_nonneg _)
  exact norm_eq_zero.1 this

lemma corr_pos_of_unimod {j : ℕ} (hj : 2 ≤ j) {p : G → ℂ} (hp : ∀ x, ‖p x‖ = 1) :
    0 < corr j p :=
  corr_pos hj ⟨0, fun h => by simpa [h] using hp 0⟩

/-! ### The two halves of the duality -/

lemma ip_self {p : G → ℂ} (hp : ∀ x, ‖p x‖ = 1) : ip p p = 1 := by
  unfold ip
  have : ∀ x, p x * conj (p x) = 1 := by
    intro x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]; simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Pairing an identity with `e(P)`: every exact identity has mass `≥ 1 / max`. -/
lemma one_le_corr_mul_mass {j : ℕ} {p : G → ℂ} (hp : ∀ x, ‖p x‖ = 1) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (a : ι → G → ℂ) (ha : ∀ i, DegLT j (a i))
    (hpe : ∀ x, p x = ∑ i, c i * a i x) : 1 ≤ corr j p * ∑ i, ‖c i‖ := by
  have h1 : ip p p = ∑ i, conj (c i) * ip p (a i) := by
    unfold ip
    rw [show ∑ x, p x * conj (p x) = ∑ x, p x * conj (∑ i, c i * a i x) from
      Finset.sum_congr rfl fun x _ => by rw [← hpe x]]
    simp only [map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have h2 : (1 : ℝ) = ‖∑ i, conj (c i) * ip p (a i)‖ := by rw [← h1, ip_self hp]; simp
  rw [h2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_conj, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_corr p (ha i)) (norm_nonneg _)

lemma inv_corr_le_of_mem {j : ℕ} (hj : 2 ≤ j) {p : G → ℂ} (hp : ∀ x, ‖p x‖ = 1) {m : ℝ}
    (hm : m ∈ massSet j p) : (corr j p)⁻¹ ≤ m := by
  obtain ⟨ι, _, c, a, ha, hpe, rfl⟩ := hm
  have h := one_le_corr_mul_mass hp c a ha hpe
  have hc := corr_pos_of_unimod hj hp
  rw [inv_le_iff_one_le_mul₀' hc]; exact h

/-- The averaged-difference identity `conj(c) e(P(x)) = 𝔼_h e(P(x) - P(x+h) + A(x+h))`
gives an identity of mass exactly `1 / max`. -/
lemma inv_corr_mem {j : ℕ} (hj : 2 ≤ j) {p : G → ℂ} (hp : DegLT (j + 1) p) :
    (corr j p)⁻¹ ∈ massSet j p := by
  obtain ⟨a, ha, hca, -⟩ := exists_corr_eq j p
  set c := ip p a with hc_def
  have hpos := corr_pos_of_unimod hj hp.1
  have hc0 : c ≠ 0 := by intro h; rw [← hca, h, norm_zero] at hpos; exact lt_irrefl _ hpos
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨G, inferInstance, fun _ => 1 / ((Fintype.card G : ℂ) * conj c),
    fun h x => conj (mder h p x) * a (x + h), fun h => ?_, fun x => ?_, ?_⟩
  · exact ((hp.mder h).conj).mul (ha.comp_add h)
  · have hsum : ∑ h, conj (mder h p x) * a (x + h) = p x * ((Fintype.card G : ℂ) * conj c) := by
      have e1 : ∀ h, conj (mder h p x) * a (x + h) = p x * (a (x + h) * conj (p (x + h))) := by
        intro h; simp only [mder, map_mul, Complex.conj_conj]; ring
      simp_rw [e1, ← Finset.mul_sum]
      congr 1
      have e2 : ∑ h, a (x + h) * conj (p (x + h)) = ∑ y, a y * conj (p y) :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => rfl)
      rw [e2, hc_def]; unfold ip
      rw [map_mul, map_sum]
      simp only [map_mul, Complex.conj_conj, map_div₀, map_one, map_natCast]
      field_simp
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [← Finset.mul_sum, hsum]
    have hcc : conj c ≠ 0 := by simpa using hc0
    field_simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hca]
    rw [norm_div, norm_one, norm_mul, Complex.norm_conj, Complex.norm_natCast]
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    field_simp

/-- **`lem:mass`, first assertion** (P1.tex l. 301). For a phase `e(P)` of additive degree
at most `j ≥ 2` on a finite abelian group, the minimum of `∑_α |c_α|` over exact identities
`e(P) = ∑_α c_α e(A_α)` with `deg A_α < j` is `exp L_j(P)`.
Rigor: proved in Lean (standard axioms). -/
theorem lem_mass {j : ℕ} (hj : 2 ≤ j) {p : G → ℂ} (hp : DegLT (j + 1) p) :
    IsLeast (massSet j p) (Real.exp (Lj j p)) := by
  have hpos := corr_pos_of_unimod hj hp.1
  have he : Real.exp (Lj j p) = (corr j p)⁻¹ := by
    unfold Lj; rw [Real.exp_neg, Real.exp_log hpos]
  rw [he]
  exact ⟨inv_corr_mem hj hp, fun m hm => inv_corr_le_of_mem hj hp.1 hm⟩



/-! ### Properties of `L_j` (second sentence of `lem:mass`) -/

omit [Fintype G] in
lemma mul_mem_massSet {j : ℕ} {p q : G → ℂ} {m₁ m₂ : ℝ} (h₁ : m₁ ∈ massSet j p)
    (h₂ : m₂ ∈ massSet j q) : m₁ * m₂ ∈ massSet j (p * q) := by
  obtain ⟨ι, _, c, a, ha, hpe, rfl⟩ := h₁
  obtain ⟨κ, _, d, b, hb, hqe, rfl⟩ := h₂
  refine ⟨ι × κ, inferInstance, fun z => c z.1 * d z.2, fun z => a z.1 * b z.2,
    fun z => (ha z.1).mul (hb z.2), fun x => ?_, ?_⟩
  · rw [Pi.mul_apply, hpe x, hqe x, Finset.sum_mul_sum, ← Finset.univ_product_univ,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.mul_apply]; ring
  · rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul]

lemma Lj_le_of_corr_le {j : ℕ} {p q : G → ℂ} (hp : 0 < corr j p) (h : corr j p ≤ corr j q) :
    Lj j q ≤ Lj j p := by
  unfold Lj; exact neg_le_neg (Real.log_le_log hp h)

/-- `lem:mass`: `L_j` is subadditive, `L_j(P + P') ≤ L_j(P) + L_j(P')`.
Rigor: proved in Lean (standard axioms). -/
theorem Lj_mul_le {j : ℕ} (hj : 2 ≤ j) {p q : G → ℂ} (hp : DegLT (j + 1) p)
    (hq : DegLT (j + 1) q) : Lj j (p * q) ≤ Lj j p + Lj j q := by
  have hpq : ∀ x, ‖(p * q) x‖ = 1 := fun x => by simp [hp.1 x, hq.1 x]
  have h := inv_corr_le_of_mem hj hpq (mul_mem_massSet (inv_corr_mem hj hp) (inv_corr_mem hj hq))
  have h1 := corr_pos_of_unimod hj hp.1
  have h2 := corr_pos_of_unimod hj hq.1
  have h3 := corr_pos_of_unimod hj hpq
  have h4 : corr j p * corr j q ≤ corr j (p * q) := by
    rw [← mul_inv] at h
    exact (inv_le_inv₀ h3 (mul_pos h1 h2)).1 h
  unfold Lj
  rw [← neg_add, ← Real.log_mul h1.ne' h2.ne']
  exact neg_le_neg (Real.log_le_log (mul_pos h1 h2) h4)

/-- `lem:mass`: `L_j` is invariant under negation, `L_j(-P) = L_j(P)`.
Rigor: proved in Lean (standard axioms). -/
theorem Lj_conj (j : ℕ) (p : G → ℂ) : Lj j (fun x => conj (p x)) = Lj j p := by
  have key : ∀ f : G → ℂ, corr j f ≤ corr j (fun x => conj (f x)) := by
    intro f
    obtain ⟨a, ha, hca, -⟩ := exists_corr_eq j f
    rw [← hca]
    refine le_trans (le_of_eq ?_) (le_corr _ ha.conj)
    unfold ip
    rw [← Complex.norm_conj]
    simp [map_sum, map_mul]
  have h := key (fun x => conj (p x))
  simp only [Complex.conj_conj] at h
  unfold Lj; rw [le_antisymm h (key p)]

/-- `lem:mass`: `L_j` is invariant under lower-degree edits, `L_j(P + A₀) = L_j(P)` for
`deg A₀ < j`. Rigor: proved in Lean (standard axioms). -/
theorem Lj_mul_lower {j : ℕ} (p : G → ℂ) {a₀ : G → ℂ} (ha₀ : DegLT j a₀) :
    Lj j (p * a₀) = Lj j p := by
  have hu : ∀ x, a₀ x * conj (a₀ x) = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha₀.1]; simp
  have h1 : corr j p ≤ corr j (p * a₀) := by
    obtain ⟨a, ha, hca, -⟩ := exists_corr_eq j p
    rw [← hca]
    refine le_trans (le_of_eq ?_) (le_corr (p * a₀) (ha.mul ha₀))
    unfold ip; congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply, map_mul]
    rw [show p x * a₀ x * (conj (a x) * conj (a₀ x)) = p x * conj (a x) * (a₀ x * conj (a₀ x))
      by ring, hu, mul_one]
  have h2 : corr j (p * a₀) ≤ corr j p := by
    obtain ⟨a, ha, hca, -⟩ := exists_corr_eq j (p * a₀)
    rw [← hca]
    refine le_trans (le_of_eq ?_) (le_corr p (ha.mul ha₀.conj))
    unfold ip; congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.mul_apply, map_mul, Complex.conj_conj]
    ring
  unfold Lj; rw [le_antisymm h2 h1]

/-- `lem:mass`: `L_j` decreases under affine pullback: `L_j(P ∘ φ) ≤ L_j(P)` for an affine
map `φ(x) = T x + y` between finite abelian groups. Rigor: proved in Lean (standard axioms). -/
theorem Lj_comp_affine {G' : Type} [AddCommGroup G'] [Fintype G'] {j : ℕ} (hj : 2 ≤ j)
    {p : G → ℂ} (hp : DegLT (j + 1) p) (T : G' →+ G) (y : G) :
    Lj j (fun x => p (T x + y)) ≤ Lj j p := by
  have hp' : ∀ x, ‖p (T x + y)‖ = 1 := fun x => hp.1 _
  obtain ⟨ι, _, c, a, ha, hpe, hm⟩ := inv_corr_mem hj hp
  have hmem : (corr j p)⁻¹ ∈ massSet j (fun x => p (T x + y)) :=
    ⟨ι, inferInstance, c, fun i x => a i (T x + y), fun i => (ha i).comp_affine T y,
      fun x => hpe _, hm⟩
  have h := inv_corr_le_of_mem hj hp' hmem
  have h1 := corr_pos_of_unimod hj hp.1
  have h2 := corr_pos_of_unimod hj hp'
  unfold Lj; exact neg_le_neg (Real.log_le_log h1 ((inv_le_inv₀ h2 h1).1 h))

end Cost

/-! ### Setting bits to zero (binary cube `V_n = 𝔽₂ⁿ`) -/

section Bits

variable {n : ℕ}

/-- Set the bits in `B` to zero: `x ↦ (x_i if i ∉ B, 0 if i ∈ B)`, a linear map of `𝔽₂ⁿ`. -/
def zeroOut (B : Finset (Fin n)) : (Fin n → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun x := fun i => if i ∈ B then 0 else x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases h : i ∈ B <;> simp [h]

lemma zeroOut_insert (i : Fin n) (B : Finset (Fin n)) (x : Fin n → ZMod 2) :
    zeroOut (insert i B) x = zeroOut B (zeroOut {i} x) := by
  funext k; simp only [zeroOut, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h1 : k = i <;> by_cases h2 : k ∈ B <;> simp [h1, h2]

/-- The Walsh sign `(-1)^{x_i}`. -/
def walshBit (i : Fin n) (x : Fin n → ZMod 2) : ℂ := if x i = 0 then 1 else -1

lemma zmod2_sign (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℂ) else -1) * conj (if a = 0 then (1 : ℂ) else -1) =
      if b = 0 then 1 else -1 := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with rfl | rfl <;>
  rcases (show b = 0 ∨ b = 1 by revert b; decide) with rfl | rfl <;>
  simp [show (1 : ZMod 2) + 1 = 0 from rfl, show (1 : ZMod 2) ≠ 0 by decide]

lemma walshBit_add (i : Fin n) (x h : Fin n → ZMod 2) :
    walshBit i (x + h) * conj (walshBit i x) = walshBit i h := by
  simp only [walshBit, Pi.add_apply]
  exact zmod2_sign _ _

lemma degLT_two_walshBit (i : Fin n) : DegLT 2 (walshBit i) := by
  have hn : ∀ x, ‖walshBit i x‖ = 1 := fun x => by unfold walshBit; split_ifs <;> simp
  refine ⟨hn, fun hs x => ?_⟩
  simp only [mderIter]
  have : mder (hs 0) (walshBit i) = fun _ => walshBit i (hs 0) := by
    funext y; exact walshBit_add i y (hs 0)
  rw [this, mder_const _ _ (hn _)]

/-- One bit: zeroing bit `i` lowers the maximum by at most a factor `2`
(the two fibres differ by a lower-degree phase; the selectors `(1 ± (-1)^{x_i})/2` have
mass one). -/
lemma corr_zeroOut_single_le {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ}
    (hp : DegLT (j + 1) p) (i : Fin n) :
    corr j (fun x => p (zeroOut {i} x)) ≤ 2 * corr j p := by
  set z := zeroOut (n := n) {i}
  set D : (Fin n → ZMod 2) → ℂ := fun x => mder (Pi.single i 1) p (z x)
  have hD : DegLT j D := by
    have := (hp.mder (Pi.single i 1)).comp_affine z 0
    simpa [D] using this
  have hχ : DegLT j (walshBit i) := (degLT_two_walshBit i).mono hj
  -- the selector function `s₀ + s₁ D` has an expansion of mass `2`
  set S : (Fin n → ZMod 2) → ℂ := fun x =>
    (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * walshBit i x + (1 / 2 : ℂ) * D x +
      (-1 / 2 : ℂ) * (walshBit i x * D x)
  have hS : (2 : ℝ) ∈ massSet j S := by
    refine ⟨Fin 4, inferInstance, ![1 / 2, 1 / 2, 1 / 2, -1 / 2],
      ![fun _ => 1, walshBit i, D, walshBit i * D], fun k => ?_, fun x => ?_, ?_⟩
    · fin_cases k
      · exact degLT_one j
      · exact hχ
      · exact hD
      · exact hχ.mul hD
    · simp [S, Fin.sum_univ_four]
    · simp [Fin.sum_univ_four]; norm_num
  have hpz : DegLT (j + 1) (fun x => p (z x)) := by simpa using hp.comp_affine z 0
  have hprod := mul_mem_massSet hS (inv_corr_mem hj hpz)
  have hid : S * (fun x => p (z x)) = p := by
    funext x
    simp only [Pi.mul_apply, S, D, mder]
    by_cases hx : x i = 0
    · have hzx : z x = x := by
        funext k; by_cases hk : k = i
        · subst hk; simp [z, zeroOut, hx]
        · simp [z, zeroOut, hk]
      simp only [walshBit, hx, ite_true, hzx]; ring
    · have hx1 : x i = 1 := by
        have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
        exact h01 _ hx
      have hzx : z x + Pi.single i 1 = x := by
        funext k; by_cases hk : k = i
        · subst hk; simp [z, zeroOut, hx1]
        · simp [z, zeroOut, hk]
      have hu : p (z x) * conj (p (z x)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp.1]; simp
      simp only [walshBit, hx, ite_false, hzx]
      linear_combination (p x) * hu
  rw [hid] at hprod
  have h := inv_corr_le_of_mem hj hp.1 hprod
  have h1 := corr_pos_of_unimod hj hp.1
  have h2 := corr_pos_of_unimod hj hpz.1
  rw [inv_le_iff_one_le_mul₀' h1] at h
  have : corr j (fun x => p (z x)) ≤ corr j p * 2 := by
    have := mul_le_mul_of_nonneg_left h h2.le
    rw [mul_one] at this
    calc corr j (fun x => p (z x))
        ≤ corr j (fun x => p (z x)) * (corr j p * (2 * (corr j (fun x => p (z x)))⁻¹)) := this
      _ = corr j p * 2 := by field_simp
  linarith

lemma corr_zeroOut_le {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ} (hp : DegLT (j + 1) p)
    (B : Finset (Fin n)) : corr j (fun x => p (zeroOut B x)) ≤ 2 ^ B.card * corr j p := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have : (fun x => p (zeroOut (∅ : Finset (Fin n)) x)) = p := by
      funext x; congr 1
    rw [this]; simp
  | insert i B hi ih =>
    have hpB : DegLT (j + 1) (fun x => p (zeroOut B x)) := by
      simpa using hp.comp_affine (zeroOut B) 0
    have h1 := corr_zeroOut_single_le hj hpB i
    have e : (fun x => p (zeroOut (insert i B) x)) = fun x => p (zeroOut B (zeroOut {i} x)) := by
      funext x; rw [zeroOut_insert]
    rw [e, Finset.card_insert_of_notMem hi, pow_succ]
    nlinarith [corr_pos_of_unimod hj hpB.1]

/-- **`lem:mass`, last assertion** (P1.tex l. 306). Setting the bits in `B` to zero reduces
`L_j` by at most `|B| log 2`: `L_j(P) ≤ L_j(P|_{x_B = 0}) + |B| log 2`.
Rigor: proved in Lean (standard axioms). -/
theorem Lj_le_Lj_zeroOut {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ} (hp : DegLT (j + 1) p)
    (B : Finset (Fin n)) :
    Lj j p ≤ Lj j (fun x => p (zeroOut B x)) + B.card * Real.log 2 := by
  have hpB : DegLT (j + 1) (fun x => p (zeroOut B x)) := by
    simpa using hp.comp_affine (zeroOut B) 0
  have h1 := corr_pos_of_unimod hj hp.1
  have h2 := corr_pos_of_unimod hj hpB.1
  have h := corr_zeroOut_le hj hp B
  unfold Lj
  have : Real.log (corr j (fun x => p (zeroOut B x))) ≤
      B.card * Real.log 2 + Real.log (corr j p) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) h1.ne']
    exact Real.log_le_log h2 (by exact_mod_cast h)
  linarith

end Bits

end DigitSums.H1.TypeI
