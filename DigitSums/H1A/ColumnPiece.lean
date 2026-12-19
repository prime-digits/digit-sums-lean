import Mathlib
import DigitSums.H1A.ColumnGlue

/-!
# One operand on one progression piece (`ColumnPiece`, step G5)

Paper 1 v4.3 `prop:sampler`, proof, ll. 419–423: "Condition `t_i mod 2^W` and cut at changes of
the top `W` bits … Each interior component `[p,q)` … binned at width `2^{p-q}` … mean conditional
variation `O_D(2^{-cW})` for each assigned coordinate given the others."

* `condTV_le_two`, `condTV_pair_decomp`: conditioning on a finer label splits the mean
  conditional variation into an average over the classes of the coarse key.
* `prog_class`: a class of `(t mod s, f₁ t, f₂ t)` for monotone `f₁, f₂` is a progression piece.
* `operand_label`: for one operand with a component system for its observed blocks, an explicit
  label `Z` determines every observed block word other than the assigned one, and the mean
  conditional variation of the assigned word is `≤ 2·tvBound + 2·25·2^{3W}·Lmin/Lp`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Mean conditional variation: trivial bound and decomposition -/

lemma condTV_le_two {q : ℕ} [NeZero q] (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q) :
    condTV T Z X ≤ 2 := by
  unfold condTV
  rcases T.eq_empty_or_nonempty with h | h
  · simp [h]
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast h.card_pos
  rw [div_le_iff₀ hTc]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  calc ∑ ω ∈ T, ∑ x : ZMod q, |condDist T Z X ω x - 1 / (q : ℝ)| ≤ ∑ _ω ∈ T, (2 : ℝ) := by
        refine sum_le_sum fun ω hω => ?_
        calc ∑ x : ZMod q, |condDist T Z X ω x - 1 / (q : ℝ)|
            ≤ ∑ x : ZMod q, (condDist T Z X ω x + 1 / (q : ℝ)) := by
              refine sum_le_sum fun x _ => ?_
              have h0 := condDist_nonneg T Z X ω x
              rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ 1 / q by positivity]
          _ = 2 := by
              rw [sum_add_distrib, sum_condDist T Z X hω, sum_const, card_univ, ZMod.card,
                nsmul_eq_mul]
              field_simp; ring
    _ = 2 * T.card := by rw [sum_const, nsmul_eq_mul]; ring

lemma condTV_pair_decomp {q : ℕ} [NeZero q] (T : Finset ℕ) (key Z' : ℕ → ℕ) (X : ℕ → ZMod q) :
    condTV T (fun t => Nat.pair (key t) (Z' t)) X =
      ∑ κ ∈ T.image key, ((T.filter (fun t => key t = κ)).card : ℝ) / T.card *
        condTV (T.filter (fun t => key t = κ)) Z' X := by
  classical
  have hfib : ∀ ω ∈ T, fib T (fun t => Nat.pair (key t) (Z' t)) ω =
      fib (T.filter (fun t => key t = key ω)) Z' ω := by
    intro ω _
    ext ω'
    simp only [mem_fib, mem_filter, Nat.pair_eq_pair]
    tauto
  have hcd : ∀ ω ∈ T, condDist T (fun t => Nat.pair (key t) (Z' t)) X ω =
      condDist (T.filter (fun t => key t = key ω)) Z' X ω := by
    intro ω hω; funext x; unfold condDist; rw [hfib ω hω]
  unfold condTV
  rw [div_eq_mul_inv, sum_mul]
  rw [← sum_fiberwise_of_maps_to (g := key) (t := T.image key) (fun x hx => mem_image_of_mem _ hx)]
  refine sum_congr rfl fun κ _ => ?_
  rcases (T.filter (fun t => key t = κ)).eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  have hc : ((T.filter (fun t => key t = κ)).card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  rw [sum_congr rfl fun ω hω => by
    rw [hcd ω (mem_filter.1 hω).1, (mem_filter.1 hω).2]]
  rw [← sum_mul]
  field_simp

/-! ## Classes of monotone keys are progression pieces -/

lemma prog_class {Lp s r : ℕ} (hs : 0 < s) {f₁ f₂ : ℕ → ℕ} (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (τ₁ τ₂ : ℕ)
    (hne : ((range Lp).filter (fun t => t % s = r ∧ f₁ t = τ₁ ∧ f₂ t = τ₂)).Nonempty) :
    ∃ t₀ L, 0 < L ∧
      (range Lp).filter (fun t => t % s = r ∧ f₁ t = τ₁ ∧ f₂ t = τ₂) = progPiece t₀ s L := by
  set S := (range Lp).filter (fun t => t % s = r ∧ f₁ t = τ₁ ∧ f₂ t = τ₂) with hS
  set t₀ := S.min' hne
  set t₁ := S.max' hne
  have h₀ : t₀ ∈ S := min'_mem S hne
  have h₁ : t₁ ∈ S := max'_mem S hne
  have h01 : t₀ ≤ t₁ := min'_le S _ h₁
  obtain ⟨h₀r, h₀m, h₀1, h₀2⟩ : t₀ < Lp ∧ t₀ % s = r ∧ f₁ t₀ = τ₁ ∧ f₂ t₀ = τ₂ := by
    have := mem_filter.1 h₀; exact ⟨mem_range.1 this.1, this.2⟩
  obtain ⟨h₁r, h₁m, h₁1, h₁2⟩ : t₁ < Lp ∧ t₁ % s = r ∧ f₁ t₁ = τ₁ ∧ f₂ t₁ = τ₂ := by
    have := mem_filter.1 h₁; exact ⟨mem_range.1 this.1, this.2⟩
  refine ⟨t₀, (t₁ - t₀) / s + 1, Nat.succ_pos _, ?_⟩
  ext t
  simp only [hS, mem_filter, mem_range, progPiece, mem_image]
  constructor
  · rintro ⟨htL, htm, ht1, ht2⟩
    have hmem : t ∈ S := mem_filter.2 ⟨mem_range.2 htL, htm, ht1, ht2⟩
    have hle0 : t₀ ≤ t := min'_le S t hmem
    have hle1 : t ≤ t₁ := le_max' S t hmem
    have hdvd : s ∣ t - t₀ := by
      apply (Nat.modEq_iff_dvd' hle0).1
      exact htm.trans h₀m.symm |>.symm
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_, ?_⟩
    · have : s * k ≤ t₁ - t₀ := by omega
      have : k ≤ (t₁ - t₀) / s := (Nat.le_div_iff_mul_le hs).2 (by linarith [mul_comm s k])
      omega
    · omega
  · rintro ⟨k, hk, rfl⟩
    have hk' : k ≤ (t₁ - t₀) / s := by omega
    have hsk : s * k ≤ t₁ - t₀ := by
      have := (Nat.le_div_iff_mul_le hs).1 hk'; linarith [mul_comm s k]
    have hle : t₀ + s * k ≤ t₁ := by omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left]; exact h₀m
    · exact le_antisymm (h₁1 ▸ hf₁ hle) (h₀1 ▸ hf₁ (Nat.le_add_right _ _))
    · exact le_antisymm (h₁2 ▸ hf₂ hle) (h₀2 ▸ hf₂ (Nat.le_add_right _ _))

/-! ## Bits recorded by the conditioning label -/

lemma bclr_div_pow (lo b n : ℕ) : bclr lo b n / 2 ^ (lo + b) = n / 2 ^ (lo + b) := by
  rw [bclr_eq, pow_add]
  have hr : n % 2 ^ lo < 2 ^ lo := Nat.mod_lt _ (by positivity)
  have hr' : n % 2 ^ lo < 2 ^ lo * 2 ^ b :=
    lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ (by positivity))
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr', add_zero, Nat.div_div_eq_div_mul]

lemma bclr_mod_pow (lo b n : ℕ) : bclr lo b n % 2 ^ lo = n % 2 ^ lo := by
  rw [bclr_eq, mul_assoc, Nat.mul_add_mod, Nat.mod_mod]

lemma bget_determined {lo b x x' α w : ℕ} (hclr : bclr lo b x = bclr lo b x')
    (h : α + w ≤ lo ∨ lo + b ≤ α) : bget α w x = bget α w x' := by
  unfold bget
  rcases h with h | h
  · have e : ∀ y, y / 2 ^ α % 2 ^ w = y % 2 ^ lo % 2 ^ (α + w) / 2 ^ α := by
      intro y
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h), pow_add, Nat.mod_mul_right_div_self]
    rw [e, e, ← bclr_mod_pow lo b x, hclr, bclr_mod_pow]
  · have e : ∀ y, y / 2 ^ α = y / 2 ^ (lo + b) / 2 ^ (α - (lo + b)) := by
      intro y; rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    rw [e x, e x', ← bclr_div_pow lo b x, hclr, bclr_div_pow]

lemma encZ_eq {m : ℕ} {j₀ : Fin m} {lo b : ℕ} {v v' : Fin m → ℕ}
    (h : encZ j₀ lo b v = encZ j₀ lo b v') :
    (∀ i, i ≠ j₀ → v i = v' i) ∧ bclr lo b (v j₀) = bclr lo b (v' j₀) := by
  have h' := Encodable.encode_injective h
  refine ⟨fun i hi => ?_, ?_⟩
  · have := congrFun h' i
    rwa [Function.update_of_ne hi, Function.update_of_ne hi] at this
  · have := congrFun h' j₀
    rwa [Function.update_self, Function.update_self] at this

lemma blockWord_eq_bget {b : ℕ} (lo hi : Fin b → ℕ) (j : Fin b) {p q M : ℕ}
    (hp : p ≤ lo j) (hlh : lo j ≤ hi j) (hq : hi j ≤ q) :
    blockWord lo hi j M =
      ((bget (lo j - p) (hi j - lo j) (binOf (2 ^ q) (2 ^ p) M) : ℕ) : ZMod (2 ^ (hi j - lo j))) := by
  unfold blockWord bget binOf
  congr 1
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hp]
  have e : 2 ^ q = 2 ^ lo j * 2 ^ (q - lo j) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))).symm

/-- The coarse key of one operand: `t mod 2^W` and the top quotients on both slopes. -/
def opKey (n W : ℕ) (c : Bool → ℕ) (t : ℕ) : ℕ :=
  Nat.pair (t % 2 ^ W) (Nat.pair (c true * t / 2 ^ (n - W)) (c false * t / 2 ^ (n - W)))

lemma card_image_opKey (n W Lp : ℕ) (hWn : W ≤ n) (c : Bool → ℕ)
    (hc : ∀ σ, c σ * Lp ≤ 4 * 2 ^ n) :
    (((range Lp).image (opKey n W c)).card : ℝ) ≤ 25 * 2 ^ (3 * W) := by
  classical
  have hval : ∀ σ, ∀ t ∈ range Lp, c σ * t / 2 ^ (n - W) < 4 * 2 ^ W + 1 := by
    intro σ t ht
    have htL := mem_range.1 ht
    have h1 : c σ * t ≤ 4 * 2 ^ n := le_trans (Nat.mul_le_mul_left _ htL.le) (hc σ)
    have h2 : 4 * 2 ^ n = 4 * 2 ^ W * 2 ^ (n - W) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    have : c σ * t / 2 ^ (n - W) ≤ 4 * 2 ^ W := by
      rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
      rw [h2] at h1; nlinarith
    omega
  have hsub : (range Lp).image (opKey n W c) ⊆
      ((range (2 ^ W) ×ˢ (range (4 * 2 ^ W + 1) ×ˢ range (4 * 2 ^ W + 1))).image
        (fun x => Nat.pair x.1 (Nat.pair x.2.1 x.2.2))) := by
    intro k hk
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hk
    refine mem_image.2 ⟨(t % 2 ^ W, c true * t / 2 ^ (n - W), c false * t / 2 ^ (n - W)), ?_, rfl⟩
    simp only [mem_product, mem_range]
    exact ⟨Nat.mod_lt _ (by positivity), hval true t ht, hval false t ht⟩
  have := (card_le_card hsub).trans card_image_le
  rw [card_product, card_product, card_range, card_range] at this
  have h5 : (4 * 2 ^ W + 1 : ℝ) ≤ 5 * 2 ^ W := by
    have : (1 : ℝ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
    linarith
  calc (((range Lp).image (opKey n W c)).card : ℝ)
      ≤ ((2 ^ W * ((4 * 2 ^ W + 1) * (4 * 2 ^ W + 1)) : ℕ) : ℝ) := by exact_mod_cast this
    _ = 2 ^ W * ((4 * 2 ^ W + 1) * (4 * 2 ^ W + 1)) := by push_cast; ring
    _ ≤ 2 ^ W * ((5 * 2 ^ W) * (5 * 2 ^ W)) := by gcongr
    _ = 25 * 2 ^ (3 * W) := by ring

/-- **One operand (G5).**  The observed blocks of the operand on slope `σ` are `Obs σ`; each is
inside a component `[p i, q i)` of slope `σc i`, or inside the bottom `l + W` bits, or inside
the top `W` bits.  The assigned block `j₀` lies in component `i₀`.  For slopes good for the
frequency box at level `ε₀`, the explicit label `Z` determines all other observed block words,
and the mean conditional variation of the assigned word is bounded. -/
theorem operand_label {b : ℕ} (lo hi : Fin b → ℕ) (n : ℕ) (hhi : ∀ j, hi j ≤ n)
    (hlohi : ∀ j, lo j ≤ hi j)
    (hdisj : ∀ j j', j ≠ j' → lo j < hi j → lo j' < hi j' → hi j ≤ lo j' ∨ hi j' ≤ lo j)
    (a : Bool → ℕ) (l W : ℕ) (hWn : W ≤ n)
    (Obs : Bool → Finset (Fin b)) (j₀ : Fin b) (hj₀ne : lo j₀ < hi j₀)
    {m : ℕ} (p q : Fin m → ℕ) (σc : Fin m → Bool) (i₀ : Fin m)
    (hcov : ∀ σ, ∀ j ∈ Obs σ,
      (∃ i, σc i = σ ∧ p i ≤ lo j ∧ hi j ≤ q i) ∨ hi j ≤ l + W ∨ n - W ≤ lo j)
    (hi₀ : σc i₀ = true ∧ p i₀ ≤ lo j₀ ∧ hi j₀ ≤ q i₀)
    (hpq : ∀ i, p i ≤ q i) (g : ℕ) (hpg : ∀ i, 2 * (q i - p i) + 3 * g + 3 < p i)
    (Lp : ℕ) (hLp : 0 < Lp) (Lmin : ℕ) (hLmin : 0 < Lmin) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hgood : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ i, |d i| < 2 ^ (2 * (q i - p i) + 3 * g + 3)) →
      ε₀ ≤ distInt (((2 ^ W : ℕ) : ℝ) * ∑ i, (d i : ℝ) * ((a (σc i) * 2 ^ l : ℕ) : ℝ) / 2 ^ q i))
    (hrange : ∀ σ, a σ * 2 ^ l * Lp ≤ 4 * 2 ^ n) :
    ∃ Z : ℕ → ℕ,
      (∀ σ, ∀ j ∈ Obs σ, (σ = true → j ≠ j₀) → ∀ t t', Z t = Z t' →
        blockWord lo hi j (a σ * 2 ^ l * t) = blockWord lo hi j (a σ * 2 ^ l * t')) ∧
      condTV (range Lp) Z (fun t => blockWord lo hi j₀ (a true * 2 ^ l * t)) ≤
        2 * (m * (10 / 2 ^ g + 8 * (1 / (2 * Lmin * ε₀))) +
          2 ^ (∑ i, (2 * (q i - p i) + 3 * g + 3)) * (1 / (2 * Lmin * ε₀))) +
        2 * (25 * 2 ^ (3 * W) * Lmin / Lp) := by
  classical
  set c : Bool → ℕ := fun σ => a σ * 2 ^ l with hc
  set V : ℕ → Fin m → ℕ := fun t =>
    binVec (fun i => 2 ^ q i) (fun i => 2 ^ p i) (fun i => a (σc i) * 2 ^ l * t) with hV
  set lo' := lo j₀ - p i₀
  set b' := hi j₀ - lo j₀
  set Z' : ℕ → ℕ := fun t => encZ i₀ lo' b' (V t) with hZ'
  refine ⟨fun t => Nat.pair (opKey n W c t) (Z' t), ?_, ?_⟩
  · -- the label determines the other observed words
    intro σ j hj hjne t t' hZ
    obtain ⟨hk, hz⟩ := Nat.pair_eq_pair.1 hZ
    unfold opKey at hk
    obtain ⟨hmod, hk2⟩ := Nat.pair_eq_pair.1 hk
    obtain ⟨htop1, htop2⟩ := Nat.pair_eq_pair.1 hk2
    have htop : a σ * 2 ^ l * t / 2 ^ (n - W) = a σ * 2 ^ l * t' / 2 ^ (n - W) := by
      cases σ
      · exact htop2
      · exact htop1
    rcases hcov σ j hj with ⟨i, hσi, hpi, hqi⟩ | hbot | htopj
    · have hw : ∀ t, blockWord lo hi j (a σ * 2 ^ l * t) =
          ((bget (lo j - p i) (hi j - lo j) (V t i) : ℕ) : ZMod (2 ^ (hi j - lo j))) := by
        intro t
        rw [blockWord_eq_bget lo hi j hpi (hlohi j) hqi]
        simp only [hV, binVec, hσi]
      rw [hw, hw]
      obtain ⟨hother, hclr⟩ := encZ_eq hz
      by_cases hii : i = i₀
      · subst hii
        have hσ : σ = true := hσi ▸ hi₀.1
        have hjj : j ≠ j₀ := hjne hσ
        congr 1
        by_cases hje : lo j < hi j
        swap
        · have : hi j - lo j = 0 := by omega
          simp [bget, this, Nat.mod_one]
        refine bget_determined hclr ?_
        rcases hdisj j j₀ hjj hje hj₀ne with h | h
        · left; simp only [lo']; have := hlohi j; omega
        · right; simp only [lo', b']; have := hlohi j₀; have := hi₀.2.1; omega
      · rw [hother i hii]
    · apply blockWord_eq_of_mod lo hi j hbot
      rw [pow_add, mul_comm (a σ) (2 ^ l), mul_assoc, mul_assoc, Nat.mul_mod_mul_left,
        Nat.mul_mod_mul_left, Nat.mul_mod, hmod, ← Nat.mul_mod]
    · unfold blockWord
      have e : ∀ x, x / 2 ^ lo j = x / 2 ^ (n - W) / 2 ^ (lo j - (n - W)) := by
        intro x; rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      rw [e, e, htop]
  · -- the mean conditional variation
    have hNZ : NeZero (2 ^ (hi j₀ - lo j₀)) := ⟨by positivity⟩
    rw [condTV_pair_decomp]
    set Bl : ℝ := 2 * (m * (10 / 2 ^ g + 8 * (1 / (2 * Lmin * ε₀))) +
          2 ^ (∑ i, (2 * (q i - p i) + 3 * g + 3)) * (1 / (2 * Lmin * ε₀))) with hBl
    have hBl0 : 0 ≤ Bl := by positivity
    have hLpR : (0 : ℝ) < Lp := by exact_mod_cast hLp
    have hcls : ∀ κ ∈ (range Lp).image (opKey n W c),
        ((((range Lp).filter (fun t => opKey n W c t = κ)).card : ℝ) / Lp) *
          condTV ((range Lp).filter (fun t => opKey n W c t = κ)) Z'
            (fun t => blockWord lo hi j₀ (a true * 2 ^ l * t)) ≤
        (((range Lp).filter (fun t => opKey n W c t = κ)).card : ℝ) / Lp * Bl +
          2 * (Lmin / Lp) := by
      intro κ hκ
      obtain ⟨t₁, ht₁, rfl⟩ := mem_image.1 hκ
      set C := (range Lp).filter (fun t => opKey n W c t = opKey n W c t₁) with hC
      have hCeq : C = (range Lp).filter (fun t => t % 2 ^ W = t₁ % 2 ^ W ∧
          c true * t / 2 ^ (n - W) = c true * t₁ / 2 ^ (n - W) ∧
          c false * t / 2 ^ (n - W) = c false * t₁ / 2 ^ (n - W)) := by
        rw [hC]; congr 1; funext t; unfold opKey
        simp only [Nat.pair_eq_pair]
      have hmono : ∀ σ, Monotone (fun t => c σ * t / 2 ^ (n - W)) :=
        fun σ x y h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
      have hCne : C.Nonempty := ⟨t₁, mem_filter.2 ⟨ht₁, rfl⟩⟩
      obtain ⟨t₀, L, hL, hprog⟩ := prog_class (Lp := Lp) (s := 2 ^ W) (by positivity) (hmono true)
        (hmono false) _ _ (hCeq ▸ hCne)
      rw [← hCeq] at hprog
      have hCc : (C.card : ℝ) = L := by rw [hprog, progPiece_card (by positivity)]
      rw [hprog]
      by_cases hLL : Lmin ≤ L
      · -- long class
        have hop := operand_condTV_gen p q (fun i => 2 ^ (2 * (q i - p i) + 3 * g + 3))
          (fun _ => 2 ^ g) (fun i => 2 ^ (q i - (q i - p i) - g - 3)) hpq (fun _ => by positivity)
          (fun i => by
            apply Nat.pow_lt_pow_right (by norm_num); have := hpg i; have := hpq i; omega)
          (fun _ => by positivity)
          (fun i => by rw [← pow_add]; apply Nat.pow_le_pow_right (by norm_num); omega)
          (fun _ => by positivity)
          (fun i => by
            have e : q i - (q i - p i) - g - 3 = p i - g - 3 := by have := hpq i; omega
            rw [e]
            have e2 : 2 ^ p i = 2 ^ g * 2 ^ (p i - g - 3) * 8 := by
              rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
              congr 1; have := hpg i; omega
            rw [e2]; nlinarith [show 0 < 2 ^ g * 2 ^ (p i - g - 3) by positivity])
          (t₀ := t₀) (s := 2 ^ W) (L := L) (by positivity) hL (fun i => a (σc i) * 2 ^ l) ε₀ hε₀
          (fun d hd hdH => by
            have := hgood d hd hdH
            push_cast at this ⊢; exact this)
          i₀ (lo' := lo j₀) (hi' := hi j₀) hi₀.2.1 (hlohi j₀) hi₀.2.2
        have hX : (fun t => (((a (σc i₀) * 2 ^ l * t) / 2 ^ lo j₀ % 2 ^ (hi j₀ - lo j₀) : ℕ) :
            ZMod (2 ^ (hi j₀ - lo j₀)))) = (fun t => blockWord lo hi j₀ (a true * 2 ^ l * t)) := by
          funext t; rw [hi₀.1]; rfl
        rw [hX] at hop
        rw [tvBound_pow2 q (fun i => q i - p i) g (fun i => by have := hpg i; have := hpq i; omega)] at hop
        have hε : 1 / (2 * (L : ℝ) * ε₀) ≤ 1 / (2 * Lmin * ε₀) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (Lmin : ℝ) ≤ L := by exact_mod_cast hLL
          nlinarith
        have hop' : condTV (progPiece t₀ (2 ^ W) L) Z'
            (fun t => blockWord lo hi j₀ (a true * 2 ^ l * t)) ≤ Bl := by
          refine hop.trans ?_
          rw [hBl]
          gcongr
        have hfrac : (0 : ℝ) ≤ ((progPiece t₀ (2 ^ W) L).card : ℝ) / Lp := by positivity
        have := mul_le_mul_of_nonneg_left hop' hfrac
        have h2 : (0 : ℝ) ≤ 2 * (Lmin / Lp) := by positivity
        linarith
      · -- short class
        push Not at hLL
        have h2 := condTV_le_two (progPiece t₀ (2 ^ W) L) Z'
          (fun t => blockWord lo hi j₀ (a true * 2 ^ l * t))
        rw [progPiece_card (by positivity)]
        have hLr : (L : ℝ) ≤ Lmin := by exact_mod_cast hLL.le
        have h0 : (0 : ℝ) ≤ condTV (progPiece t₀ (2 ^ W) L) Z'
            (fun t => blockWord lo hi j₀ (a true * 2 ^ l * t)) := condTV_nonneg _ _ _
        have hfr : (L : ℝ) / Lp ≤ Lmin / Lp := div_le_div_of_nonneg_right hLr hLpR.le
        have : (L : ℝ) / Lp * condTV (progPiece t₀ (2 ^ W) L) Z'
            (fun t => blockWord lo hi j₀ (a true * 2 ^ l * t)) ≤ Lmin / Lp * 2 :=
          mul_le_mul hfr h2 h0 (by positivity)
        have : (0 : ℝ) ≤ (L : ℝ) / Lp * Bl := by positivity
        linarith
    rw [card_range]
    refine (sum_le_sum hcls).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_div]
    have hsum : ∑ κ ∈ (range Lp).image (opKey n W c),
        (((range Lp).filter (fun t => opKey n W c t = κ)).card : ℝ) = Lp := by
      have := card_eq_sum_card_image (opKey n W c) (range Lp)
      rw [card_range] at this
      exact_mod_cast this.symm
    rw [hsum, div_self hLpR.ne', one_mul, sum_const, nsmul_eq_mul]
    have hcard := card_image_opKey n W Lp hWn c (fun σ => hrange σ)
    have : (((range Lp).image (opKey n W c)).card : ℝ) * (2 * (Lmin / Lp)) ≤
        25 * 2 ^ (3 * W) * (2 * (Lmin / Lp)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have e : 25 * 2 ^ (3 * W) * (2 * ((Lmin : ℝ) / Lp)) = 2 * (25 * 2 ^ (3 * W) * Lmin / Lp) := by
      ring
    linarith

end

end ColumnCS
