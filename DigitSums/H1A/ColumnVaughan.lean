import Mathlib
import DigitSums.H1A.ColumnPair

/-!
# Column sums (`ColumnVaughan`, step G7c)

Paper 1 v4.3 `prop:sampler`, proof, l. 413: "Cut at changes of the top `l` bits on either slope
and split by odd `v mod 2^l` (`O(2^{2l})` pieces; pieces shorter than `B 2^{-4wn-8}` occupy a
fraction `O(2^{-2wn})`). On each remaining piece, `v = v₀ + 2^l t'` … has fixed exterior labels."

* `col_classes`: the odd `v` of an interval split into `≤ 2^{3l}` progression pieces of step
  `2^l` on which both exterior labels are constant.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The key of a column `v`: residue mod `2^l` and the two top quotients. -/
def colKey (n l a a' v : ℕ) : ℕ :=
  Nat.pair (v % 2 ^ l) (Nat.pair (a * v / 2 ^ (n - l)) (a' * v / 2 ^ (n - l)))

lemma progPiece_sum {t₀ s L : ℕ} (hs : 0 < s) (f : ℕ → ℂ) :
    ∑ v ∈ progPiece t₀ s L, f v = ∑ t ∈ range L, f (t₀ + s * t) := by
  unfold progPiece
  rw [sum_image]
  intro k _ k' _ h
  have : s * k = s * k' := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hs this

lemma col_classes (n l a a' lo hi : ℕ) (hl : 1 ≤ l) (hln : l ≤ n)
    (hJ : ∀ v ∈ Ico lo hi, a * v < 2 ^ n ∧ a' * v < 2 ^ n) (f : ℕ → ℂ) :
    ∃ K : Finset ℕ, K.card ≤ 2 ^ (3 * l) ∧
      (∀ κ ∈ K, ∃ v₀ Lp, 0 < Lp ∧ v₀ % 2 = 1 ∧
        (∀ t < Lp, v₀ + 2 ^ l * t ∈ Ico lo hi ∧
          label n l (a * (v₀ + 2 ^ l * t)) = label n l (a * v₀) ∧
          label n l (a' * (v₀ + 2 ^ l * t)) = label n l (a' * v₀)) ∧
        (Ico lo hi).filter (fun v => v % 2 = 1 ∧ colKey n l a a' v = κ) = progPiece v₀ (2 ^ l) Lp) ∧
      ∑ κ ∈ K, ((Ico lo hi).filter (fun v => v % 2 = 1 ∧ colKey n l a a' v = κ)).card ≤ hi - lo ∧
      ∑ v ∈ (Ico lo hi).filter (fun v => v % 2 = 1), f v =
        ∑ κ ∈ K, ∑ v ∈ (Ico lo hi).filter (fun v => v % 2 = 1 ∧ colKey n l a a' v = κ), f v := by
  classical
  set O := (Ico lo hi).filter (fun v => v % 2 = 1) with hO
  set K := O.image (colKey n l a a') with hK
  have hpl : 0 < 2 ^ l := by positivity
  have hodd : ∀ v, v % 2 = v % 2 ^ l % 2 := by
    intro v
    rw [Nat.mod_mod_of_dvd v (dvd_pow_self 2 (by omega))]
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · -- number of classes
    have hsub : K ⊆ ((range (2 ^ l) ×ˢ (range (2 ^ l) ×ˢ range (2 ^ l))).image
        (fun x => Nat.pair x.1 (Nat.pair x.2.1 x.2.2))) := by
      intro κ hκ
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hκ
      have hvJ := (mem_filter.1 hv).1
      obtain ⟨h1, h2⟩ := hJ v hvJ
      have hq : ∀ x, x < 2 ^ n → x / 2 ^ (n - l) < 2 ^ l := by
        intro x hx
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        rwa [show l + (n - l) = n by omega]
      refine mem_image.2 ⟨(v % 2 ^ l, a * v / 2 ^ (n - l), a' * v / 2 ^ (n - l)), ?_, rfl⟩
      simp only [mem_product, mem_range]
      exact ⟨Nat.mod_lt _ hpl, hq _ h1, hq _ h2⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp only [card_product, card_range]
    rw [show 3 * l = l + l + l by ring, pow_add, pow_add]; ring_nf; exact le_rfl
  · intro κ hκ
    obtain ⟨v₁, hv₁, rfl⟩ := mem_image.1 hκ
    obtain ⟨hv₁J, hv₁o⟩ := mem_filter.1 hv₁
    obtain ⟨hlo₁, hhi₁⟩ := mem_Ico.1 hv₁J
    -- the class through `v₁`, written as a class of monotone keys in `range hi`
    set g₁ : ℕ → ℕ := fun v => if v < lo then 0 else a * v / 2 ^ (n - l) + 1 with hg₁
    have hg₁m : Monotone g₁ := by
      intro x y hxy
      simp only [hg₁]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact Nat.zero_le _
      · omega
      · exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_left _ hxy))
    have hg₂m : Monotone (fun v => a' * v / 2 ^ (n - l)) :=
      fun x y h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
    have hcls : (Ico lo hi).filter (fun v => v % 2 = 1 ∧ colKey n l a a' v = colKey n l a a' v₁) =
        (range hi).filter (fun v => v % 2 ^ l = v₁ % 2 ^ l ∧ g₁ v = g₁ v₁ ∧
          a' * v / 2 ^ (n - l) = a' * v₁ / 2 ^ (n - l)) := by
      ext v
      simp only [mem_filter, mem_Ico, mem_range, colKey, Nat.pair_eq_pair, hg₁]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, -, h1, h2, h3⟩
        refine ⟨hhi, h1, ?_, h3⟩
        rw [if_neg (by omega), if_neg (by omega), h2]
      · rintro ⟨hhi, h1, h2, h3⟩
        rw [if_neg (show ¬ v₁ < lo by omega)] at h2
        have hvlo : lo ≤ v := by
          by_contra h; push Not at h; rw [if_pos h] at h2; exact Nat.succ_ne_zero _ h2.symm
        rw [if_neg (by omega)] at h2
        refine ⟨⟨hvlo, hhi⟩, ?_, h1, by omega, h3⟩
        rw [hodd v, h1, ← hodd]; exact hv₁o
    have hne : ((range hi).filter (fun v => v % 2 ^ l = v₁ % 2 ^ l ∧ g₁ v = g₁ v₁ ∧
          a' * v / 2 ^ (n - l) = a' * v₁ / 2 ^ (n - l))).Nonempty :=
      ⟨v₁, mem_filter.2 ⟨mem_range.2 hhi₁, rfl, rfl, rfl⟩⟩
    obtain ⟨v₀, Lp, hLp, hprog⟩ := prog_class (Lp := hi) (s := 2 ^ l) hpl hg₁m hg₂m _ _ hne
    rw [← hcls] at hprog
    refine ⟨v₀, Lp, hLp, ?_, ?_, hprog⟩
    · have : v₀ ∈ progPiece v₀ (2 ^ l) Lp := mem_image.2 ⟨0, mem_range.2 hLp, by ring⟩
      rw [← hprog] at this
      exact (mem_filter.1 this).2.1
    · intro t ht
      have hmem : v₀ + 2 ^ l * t ∈ progPiece v₀ (2 ^ l) Lp := mem_image.2 ⟨t, mem_range.2 ht, rfl⟩
      have hmem0 : v₀ ∈ progPiece v₀ (2 ^ l) Lp := mem_image.2 ⟨0, mem_range.2 hLp, by ring⟩
      rw [← hprog] at hmem hmem0
      obtain ⟨hJt, -, hk⟩ := mem_filter.1 hmem
      obtain ⟨-, -, hk0⟩ := mem_filter.1 hmem0
      have hkk := hk.trans hk0.symm
      simp only [colKey, Nat.pair_eq_pair] at hkk
      obtain ⟨-, htop1, htop2⟩ := hkk
      refine ⟨hJt, ?_, ?_⟩
      · unfold label
        refine Prod.ext ?_ htop1
        show a * (v₀ + 2 ^ l * t) % 2 ^ l = a * v₀ % 2 ^ l
        rw [mul_add, ← mul_assoc, mul_comm a (2 ^ l), mul_assoc, Nat.add_mul_mod_self_left]
      · unfold label
        refine Prod.ext ?_ htop2
        show a' * (v₀ + 2 ^ l * t) % 2 ^ l = a' * v₀ % 2 ^ l
        rw [mul_add, ← mul_assoc, mul_comm a' (2 ^ l), mul_assoc, Nat.add_mul_mod_self_left]
  · -- the classes partition the odd columns
    have : ∑ κ ∈ K, ((Ico lo hi).filter (fun v => v % 2 = 1 ∧ colKey n l a a' v = κ)).card =
        O.card := by
      rw [card_eq_sum_card_fiberwise (f := colKey n l a a') (t := K)
        (fun v hv => mem_image_of_mem _ hv)]
      refine sum_congr rfl fun κ _ => ?_
      congr 1; ext v; simp [hO, and_assoc]
    rw [this]
    exact (card_filter_le _ _).trans (by simp)
  · rw [← sum_fiberwise_of_maps_to (g := colKey n l a a') (t := K) (fun v hv => mem_image_of_mem _ hv)]
    refine sum_congr rfl fun κ _ => ?_
    congr 1; ext v; simp [hO, and_assoc]

/-! ## Uniform per-product factors -/

/-- Uniform bound for the wrap/carry mass. -/
def colMass (b n Km : ℕ) : ℝ :=
  ((Km * (Km + 1) ^ (2 * b) : ℕ) : ℝ) *
    ((2 + Real.log ((Km : ℝ) * 2 ^ n)) * (2 + Real.log (((Km : ℝ) + 1) * 2 ^ n)) ^ (2 * b))

lemma progMass_le_colMass {b n Lp K Km : ℕ} (hK : 1 ≤ K) (hKm : K ≤ Km) (hLp : 0 < Lp)
    (hLpn : Lp ≤ 2 ^ n) : progMass b n Lp K ≤ colMass b n Km := by
  unfold progMass colMass
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKmR : (K : ℝ) ≤ Km := by exact_mod_cast hKm
  have hLR : (1 : ℝ) ≤ Lp := by exact_mod_cast hLp
  have hLnR : (Lp : ℝ) ≤ 2 ^ n := by exact_mod_cast hLpn
  have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  apply mul_le_mul
  · exact_mod_cast Nat.mul_le_mul hKm (Nat.pow_le_pow_left (by omega) _)
  · apply mul_le_mul
    · have : (K : ℝ) * Lp ≤ Km * 2 ^ n := mul_le_mul hKmR hLnR (by positivity) (by linarith)
      have := Real.log_le_log (by nlinarith) this
      linarith
    · apply pow_le_pow_left₀ (two_add_log_nonneg (by nlinarith))
      have : ((K : ℝ) + 1) * 2 ^ n ≤ ((Km : ℝ) + 1) * 2 ^ n := by gcongr
      have := Real.log_le_log (by nlinarith) this
      linarith
    · exact pow_nonneg (two_add_log_nonneg (by nlinarith)) _
    · exact two_add_log_nonneg (by nlinarith)
  · exact mul_nonneg (two_add_log_nonneg (by nlinarith))
      (pow_nonneg (two_add_log_nonneg (by nlinarith)) _)
  · positivity

lemma rpow_K_le {K Km : ℕ} {δ : ℝ} (hδ : 0 < δ) (hKm : K ≤ Km) (h1 : 2 * (Km * δ) ≤ 1) :
    (2 * ((K : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ K) ≤
      (2 * ((Km : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ Km) := by
  have hKR : (K : ℝ) ≤ Km := by exact_mod_cast hKm
  have hx : 2 * ((K : ℝ) * δ) ≤ 2 * ((Km : ℝ) * δ) := by nlinarith
  rcases Nat.eq_zero_or_pos Km with h0 | hpos
  · subst h0; have : K = 0 := by omega
    subst this; simp
  have hy : 0 < 2 * ((Km : ℝ) * δ) := by
    have : (0 : ℝ) < Km := by exact_mod_cast hpos
    positivity
  calc (2 * ((K : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ K)
      ≤ (2 * ((Km : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ K) :=
        Real.rpow_le_rpow (by positivity) hx (by positivity)
    _ ≤ (2 * ((Km : ℝ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ Km) := by
        apply Real.rpow_le_rpow_of_exponent_ge hy h1
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hKm

/-! ## Decomposition hypotheses -/

/-- Conjugate table. -/
def conjTab {b : ℕ} {lo hi : Fin b → ℕ} (T : BlockTable lo hi) : BlockTable lo hi :=
  ⟨T.t, T.idx, fun Y => conj (T.val Y)⟩

/-- The decomposition hypothesis of `prop:sampler` on the first word. -/
def DistDecomp (P : ColGeom) (D S : ℕ) (κ u M : ℝ) (E : ℕ → ℂ) : Prop :=
  ∀ z ∈ cells P.n P.l,
    ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ) (distT : ℕ → BlockTable P.lo P.hi) (numOther : ℕ → ℕ)
      (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable P.lo P.hi),
      (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
      (∀ α ∈ ι,
        1 ≤ (distT α).t ∧
        BlockTableValid D (distT α) ∧
        (1 + numOther α ≤ S / 2) ∧
        (∀ r : Fin (distT α).t,
          let j := (distT α).idx r
          P.lo j < P.hi j ∧ κ * (P.n : ℝ) ≤ (P.lo j : ℝ) ∧ (P.hi j : ℝ) ≤ (1 - κ) * (P.n : ℝ)) ∧
        (∀ q : Fin (numOther α),
          BlockTableValid D (otherT α q) ∧
          ∃ r : Fin (distT α).t, ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
        (∀ s : Fin (distT α).t → ℕ, (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
          cartesianBoxNorm (fun r => P.hi ((distT α).idx r) - P.lo ((distT α).idx r))
            s (distT α).val ≤ u)) ∧
      (∀ m ∈ range (2 ^ P.n), m % 2 = 1 → label P.n P.l m = z →
        E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
          ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)

/-- A decomposition of the second word into products of nuisance tables (`one`: no tables). -/
def NuisDecomp (P : ColGeom) (D S : ℕ) (M2 : ℝ) (one : Prop) (E2 : ℕ → ℂ) : Prop :=
  ∀ z ∈ cells P.n P.l,
    ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ) (numT : ℕ → ℕ)
      (T : ∀ β : ℕ, Fin (numT β) → BlockTable P.lo P.hi),
      (∑ β ∈ ι, ‖coeff β‖ ≤ M2) ∧
      (∀ β ∈ ι, numT β ≤ S / 2 ∧ (∀ q, BlockTableValid D (T β q)) ∧ (one → numT β = 0)) ∧
      (∀ m ∈ range (2 ^ P.n), m % 2 = 1 → label P.n P.l m = z →
        E2 m = ∑ β ∈ ι, coeff β * ∏ q : Fin (numT β), evalBlockTable (T β q) m)

/-! ## The column bound -/

lemma colMass_nonneg {b n Km : ℕ} (hKm : 1 ≤ Km) : 0 ≤ colMass b n Km := by
  unfold colMass
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hK : (1 : ℝ) ≤ Km := by exact_mod_cast hKm
  exact mul_nonneg (by positivity) (mul_nonneg (two_add_log_nonneg (by nlinarith))
    (pow_nonneg (two_add_log_nonneg (by nlinarith)) _))

/-- **Column bound (G7c).**  For odd slopes `a, a'` good for all configurations, the column sum of
`E₁(a v) E₂(a' v)` over the odd `v` of an interval is bounded by the per-product bound on long
pieces plus the trivial bound on the `≤ 2^{3l}` short pieces. -/
theorem column_bound (P : ColGeom)
    (hdisj : ∀ j j', j ≠ j' → P.lo j < P.hi j → P.lo j' < P.hi j' →
      P.hi j ≤ P.lo j' ∨ P.hi j' ≤ P.lo j)
    (hΓ6 : 6 ≤ P.Γ) (hW₀4 : 4 ≤ P.W₀) (hl1 : 1 ≤ P.l) (hln : P.l ≤ P.n)
    (D S : ℕ) (hD : 1 ≤ D) (hNo : 2 * D ≤ P.No)
    (κ u M M2 M01 M02 : ℝ) (hM : 0 ≤ M) (hM2 : 0 ≤ M2) (hM01 : 0 ≤ M01) (hM02 : 0 ≤ M02)
    (hu0 : 0 ≤ u) (E1 E2 : ℕ → ℂ) (one : Prop)
    (hdec1 : DistDecomp P D S κ u M E1) (hdec2 : NuisDecomp P D S M2 one E2)
    (hE1 : ∀ m ∈ range (2 ^ P.n), m % 2 = 1 → ‖E1 m‖ ≤ M01)
    (hE2 : ∀ m ∈ range (2 ^ P.n), m % 2 = 1 → ‖E2 m‖ ≤ M02)
    (hpos : ∀ j, P.lo j < P.hi j → κ * (P.n : ℝ) ≤ P.lo j → (P.hi j : ℝ) ≤ (1 - κ) * P.n →
      P.l + P.Wmax < P.lo j ∧ P.hi j + P.Wmax < P.n)
    (a a' : ℕ) (ha : a % 2 = 1) (ha' : a' % 2 = 1)
    (hal : a * 2 ^ P.l ≤ 2 ^ P.n) (ha'l : a' * 2 ^ P.l ≤ 2 ^ P.n)
    (lo hi : ℕ) (hJ : ∀ v ∈ Ico lo hi, a * v < 2 ^ P.n ∧ a' * v < 2 ^ P.n)
    (Lpmin : ℕ) (hLpmin : 2 ^ (4 * P.Wmax + 1) ≤ Lpmin)
    (hgood : ∀ Obs : Bool → Finset (Fin P.b), (Obs true).card + (Obs false).card ≤ P.No →
      (one → Obs false = ∅) → (chosenSys P Obs).good (pairSlope a a') (goodLevel P Obs Lpmin))
    (hδ : 2 * (((S + 2 * D : ℕ) : ℝ) * opDelta P) ≤ 1) :
    ‖∑ v ∈ (Ico lo hi).filter (fun v => v % 2 = 1), E1 (a * v) * E2 (a' * v)‖ ≤
      (hi - lo : ℕ) * (M * M2 * (colMass P.b P.n (S + 2 * D) *
        (u + (2 * (((S + 2 * D : ℕ) : ℝ) * opDelta P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (S + 2 * D))))) +
      2 ^ (3 * P.l) * Lpmin * (M01 * M02) := by
  classical
  set Bp : ℝ := colMass P.b P.n (S + 2 * D) *
    (u + (2 * (((S + 2 * D : ℕ) : ℝ) * opDelta P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (S + 2 * D))) with hBp
  have hδpos : 0 < opDelta P := by unfold opDelta; positivity
  have hBp0 : 0 ≤ Bp :=
    mul_nonneg (colMass_nonneg (by omega)) (add_nonneg hu0 (by positivity))
  set f : ℕ → ℂ := fun v => E1 (a * v) * E2 (a' * v) with hf
  obtain ⟨K, hKc, hcls, hcard, hsum⟩ := col_classes P.n P.l a a' lo hi hl1 hln hJ f
  set Cl : ℕ → Finset ℕ := fun κ =>
    (Ico lo hi).filter (fun v => v % 2 = 1 ∧ colKey P.n P.l a a' v = κ) with hCl
  have hper : ∀ κ ∈ K, ‖∑ v ∈ Cl κ, f v‖ ≤ (Cl κ).card * (M * M2 * Bp) + Lpmin * (M01 * M02) := by
    intro κ hκ
    obtain ⟨v₀, Lp, hLp, hv₀odd, hrun, hC⟩ := hcls κ hκ
    simp only [hCl]
    rw [hC, progPiece_sum (by positivity), progPiece_card (by positivity)]
    have hrun' : ∀ t < Lp, a * (v₀ + 2 ^ P.l * t) < 2 ^ P.n ∧ a' * (v₀ + 2 ^ P.l * t) < 2 ^ P.n ∧
        (a * (v₀ + 2 ^ P.l * t)) % 2 = 1 ∧ (a' * (v₀ + 2 ^ P.l * t)) % 2 = 1 := by
      intro t ht
      obtain ⟨hJt, -, -⟩ := hrun t ht
      obtain ⟨h1, h2⟩ := hJ _ hJt
      have hodd : (v₀ + 2 ^ P.l * t) % 2 = 1 := by
        rw [Nat.add_mod, show 2 ^ P.l * t % 2 = 0 by
          rw [Nat.mul_mod, Nat.pow_mod]; simp [Nat.zero_pow (by omega : 0 < P.l)], add_zero,
          hv₀odd]
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [Nat.mul_mod, ha, hodd]
      · rw [Nat.mul_mod, ha', hodd]
    have hX0 : (0 : ℝ) ≤ Lpmin * (M01 * M02) := by positivity
    by_cases hshort : Lp < Lpmin
    · -- short piece: trivial bound
      have : ‖∑ t ∈ range Lp, f (v₀ + 2 ^ P.l * t)‖ ≤ Lp * (M01 * M02) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ t ∈ range Lp, ‖f (v₀ + 2 ^ P.l * t)‖ ≤ ∑ _t ∈ range Lp, M01 * M02 := by
              refine sum_le_sum fun t ht => ?_
              obtain ⟨h1, h2, h3, h4⟩ := hrun' t (mem_range.1 ht)
              simp only [hf, norm_mul]
              exact mul_le_mul (hE1 _ (mem_range.2 h1) h3) (hE2 _ (mem_range.2 h2) h4)
                (norm_nonneg _) hM01
          _ = Lp * (M01 * M02) := by rw [sum_const, card_range, nsmul_eq_mul]
      have hLR : (Lp : ℝ) ≤ Lpmin := by exact_mod_cast hshort.le
      have : (Lp : ℝ) * (M01 * M02) ≤ Lpmin * (M01 * M02) :=
        mul_le_mul_of_nonneg_right hLR (by positivity)
      have : (0 : ℝ) ≤ Lp * (M * M2 * Bp) := by positivity
      linarith
    · -- long piece
      push Not at hshort
      have h0 := hrun' 0 hLp
      simp only [mul_zero, add_zero] at h0
      have hz1 : label P.n P.l (a * v₀) ∈ cells P.n P.l :=
        mem_image.2 ⟨a * v₀, mem_range.2 h0.1, rfl⟩
      have hz2 : label P.n P.l (a' * v₀) ∈ cells P.n P.l :=
        mem_image.2 ⟨a' * v₀, mem_range.2 h0.2.1, rfl⟩
      obtain ⟨ι, coeff, distT, numOther, otherT, hsumc, hprops, hEq⟩ := hdec1 _ hz1
      obtain ⟨ι2, coeff2, numT, T2, hsumc2, hprops2, hEq2⟩ := hdec2 _ hz2
      set prod : ℕ → ℕ → ℕ → ℂ := fun α β t =>
        evalBlockTable (distT α) (a * (v₀ + 2 ^ P.l * t)) *
          (∏ q, evalBlockTable (otherT α q) (a * (v₀ + 2 ^ P.l * t))) *
          ∏ q, evalBlockTable (T2 β q) (a' * (v₀ + 2 ^ P.l * t)) with hprod
      have hexp : ∑ t ∈ range Lp, f (v₀ + 2 ^ P.l * t) =
          ∑ α ∈ ι, ∑ β ∈ ι2, coeff α * coeff2 β * ∑ t ∈ range Lp, prod α β t := by
        rw [sum_congr rfl fun t ht => (show f (v₀ + 2 ^ P.l * t) =
            ∑ α ∈ ι, ∑ β ∈ ι2, coeff α * coeff2 β * prod α β t by
          obtain ⟨h1, h2, h3, h4⟩ := hrun' t (mem_range.1 ht)
          obtain ⟨-, hl1', hl2'⟩ := hrun t (mem_range.1 ht)
          simp only [hf]
          rw [hEq _ (mem_range.2 h1) h3 hl1', hEq2 _ (mem_range.2 h2) h4 hl2', sum_mul_sum]
          refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
          simp only [hprod]; ring)]
        rw [sum_comm]
        refine sum_congr rfl fun α _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun β _ => ?_
        rw [mul_sum]
      -- per product
      have hpp : ∀ α ∈ ι, ∀ β ∈ ι2, ‖∑ t ∈ range Lp, prod α β t‖ ≤ Lp * Bp := by
        intro α hα β hβ
        obtain ⟨h1t, hvalid, hnum, hposα, hother, hbox⟩ := hprops α hα
        obtain ⟨hnumT, hvalT, hone⟩ := hprops2 β hβ
        set G := distT α
        set k := numOther α + numT β
        set T : Fin k → BlockTable P.lo P.hi := Fin.append (otherT α) (T2 β) with hT
        set σ : Fin k → Bool := Fin.append (fun _ : Fin (numOther α) => true)
          (fun _ : Fin (numT β) => false) with hσ
        choose rr hrr using fun q => (hother q).2
        set asgN : Fin k → Fin G.t := Fin.append rr (fun _ : Fin (numT β) => ⟨0, h1t⟩) with hasg
        have hTv : ∀ q, BlockTableValid D (T q) := by
          intro q
          refine Fin.addCases (fun q1 => ?_) (fun q2 => ?_) q
          · rw [hT, Fin.append_left]; exact (hother q1).1
          · rw [hT, Fin.append_right]; exact hvalT q2
        have homit : ∀ q, σ q = true → ∀ r, (T q).idx r ≠ G.idx (asgN q) := by
          intro q
          refine Fin.addCases (fun q1 => ?_) (fun q2 => ?_) q
          · intro _
            have key : ∀ U : BlockTable P.lo P.hi, U = otherT α q1 →
                ∀ r : Fin U.t, U.idx r ≠ G.idx (rr q1) := by
              rintro U rfl r; exact hrr q1 r
            have hTq : T (Fin.castAdd (numT β) q1) = otherT α q1 := by rw [hT, Fin.append_left]
            have hasq : asgN (Fin.castAdd (numT β) q1) = rr q1 := by rw [hasg, Fin.append_left]
            rw [hasq]
            exact key _ hTq
          · intro h; rw [hσ, Fin.append_right] at h; exact absurd h (by simp)
        set x : Bool → ℕ := fun σ' => if σ' then a * v₀ else a' * v₀ with hx
        have hLpn : Lp ≤ 2 ^ P.n := by
          have := (hrun' (Lp - 1) (by omega)).1
          have ha1 : 1 ≤ a := by omega
          have : 2 ^ P.l * (Lp - 1) < 2 ^ P.n := by
            have : 2 ^ P.l * (Lp - 1) ≤ a * (v₀ + 2 ^ P.l * (Lp - 1)) :=
              le_trans (Nat.le_add_left _ v₀) (Nat.le_mul_of_pos_left _ (by omega))
            omega
          have : Lp - 1 < 2 ^ P.n := by
            have : Lp - 1 ≤ 2 ^ P.l * (Lp - 1) := Nat.le_mul_of_pos_left _ (by positivity)
            omega
          omega
        have hrange : ∀ σ', pairSlope a a' σ' * 2 ^ P.l * Lp ≤ 4 * 2 ^ P.n := by
          have hlast := hrun' (Lp - 1) (by omega)
          intro σ'
          cases σ'
          · simp only [pairSlope, Bool.false_eq_true, ite_false]
            have : a' * 2 ^ P.l * (Lp - 1) < 2 ^ P.n := by nlinarith [hlast.2.1]
            have e : a' * 2 ^ P.l * Lp = a' * 2 ^ P.l * (Lp - 1) + a' * 2 ^ P.l := by
              rw [← mul_add_one]; congr 1; omega
            omega
          · simp only [pairSlope, ite_true]
            have : a * 2 ^ P.l * (Lp - 1) < 2 ^ P.n := by nlinarith [hlast.1]
            have e : a * 2 ^ P.l * Lp = a * 2 ^ P.l * (Lp - 1) + a * 2 ^ P.l := by
              rw [← mul_add_one]; congr 1; omega
            omega
        have hgood' : ∀ Obs : Bool → Finset (Fin P.b),
            (Obs true).card + (Obs false).card ≤ P.No →
            ((∀ q, σ q = true) → Obs false = ∅) →
            (chosenSys P Obs).good (pairSlope a a') (goodLevel P Obs Lpmin) := by
          intro Obs hcard hcond
          refine hgood Obs hcard fun hone' => hcond fun q => ?_
          have h0 := hone hone'
          refine Fin.addCases (fun q1 => ?_) (fun q2 => ?_) q
          · rw [hσ, Fin.append_left]
          · exact absurd q2.2 (by omega)
        have hpb := product_piece_bound P hdisj hΓ6 hW₀4 G h1t hvalid.2.2 hvalid.2.1
          (fun r => ⟨(hpos _ (hposα r).1 (hposα r).2.1 (hposα r).2.2).1, (hposα r).1,
            (hpos _ (hposα r).1 (hposα r).2.1 (hposα r).2.2).2⟩) k T
          (fun q => (hTv q).2.2) (by have := hvalid.1; omega)
          (fun q => by have := hvalid.1; have := (hTv q).1; omega) σ asgN homit (S + 2 * D)
          (by have := hvalid.1; omega) u hbox (pairSlope a a') x Lpmin Lp hLpmin hshort hrange hgood'
        have hsum_eq : ∑ t ∈ range Lp, evalBlockTable G (x true + pairSlope a a' true * 2 ^ P.l * t) *
            ∏ q, evalBlockTable (T q) (x (σ q) + pairSlope a a' (σ q) * 2 ^ P.l * t) =
            ∑ t ∈ range Lp, prod α β t := by
          refine sum_congr rfl fun t _ => ?_
          simp only [hprod, hx, pairSlope, ite_true]
          rw [Fin.prod_univ_add]
          simp only [hT, hσ, Fin.append_left, Fin.append_right, ite_true, Bool.false_eq_true,
            ite_false]
          rw [show a * v₀ + a * 2 ^ P.l * t = a * (v₀ + 2 ^ P.l * t) by ring,
            show a' * v₀ + a' * 2 ^ P.l * t = a' * (v₀ + 2 ^ P.l * t) by ring, mul_assoc]
        rw [hsum_eq] at hpb
        refine hpb.trans ?_
        have hK1 : 1 ≤ k + G.t * 2 := by omega
        have hKm : k + G.t * 2 ≤ S + 2 * D := by have := hvalid.1; omega
        have hm1 := progMass_le_colMass (b := P.b) (n := P.n) hK1 hKm (by omega) hLpn
        have hm2 := rpow_K_le hδpos hKm hδ
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [hBp]
        apply mul_le_mul hm1 (by linarith) (add_nonneg hu0 (by positivity))
          (colMass_nonneg (by omega))
      rw [hexp]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ α ∈ ι, ‖∑ β ∈ ι2, coeff α * coeff2 β * ∑ t ∈ range Lp, prod α β t‖
          ≤ ∑ α ∈ ι, ∑ β ∈ ι2, ‖coeff α‖ * ‖coeff2 β‖ * (Lp * Bp) := by
            refine sum_le_sum fun α hα => (norm_sum_le _ _).trans (sum_le_sum fun β hβ => ?_)
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_left (hpp α hα β hβ) (by positivity)
        _ = (∑ α ∈ ι, ‖coeff α‖) * (∑ β ∈ ι2, ‖coeff2 β‖) * (Lp * Bp) := by
            rw [sum_mul_sum, sum_mul]
            refine sum_congr rfl fun α _ => ?_
            rw [sum_mul]
        _ ≤ M * M2 * (Lp * Bp) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hsumc hsumc2 (sum_nonneg fun _ _ => norm_nonneg _) hM
        _ ≤ Lp * (M * M2 * Bp) + Lpmin * (M01 * M02) := by nlinarith
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ κ ∈ K, ‖∑ v ∈ Cl κ, f v‖ ≤ ∑ κ ∈ K, ((Cl κ).card * (M * M2 * Bp) + Lpmin * (M01 * M02)) :=
        sum_le_sum hper
    _ = (∑ κ ∈ K, ((Cl κ).card : ℝ)) * (M * M2 * Bp) + K.card * (Lpmin * (M01 * M02)) := by
        rw [sum_add_distrib, sum_mul, sum_const, nsmul_eq_mul]
    _ ≤ (hi - lo : ℕ) * (M * M2 * Bp) + 2 ^ (3 * P.l) * (Lpmin * (M01 * M02)) := by
        gcongr
        · exact_mod_cast hcard
        · exact_mod_cast hKc
    _ = _ := by ring

end

end ColumnCS
