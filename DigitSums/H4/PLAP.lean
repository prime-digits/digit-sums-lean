import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.CauchyTranslate
import DigitSums.H4.IntC_claim_block_deletion
import DigitSums.ErdosTuran

/-!
# PLAP (Q8010b): averages of step functions along an arithmetic progression

PLAN (for `PL.ap_uniform`, INT §8 ¶3 "replace the scaled base modulo one by uniform at cost
`O(2^{K'} L L^{-12})` by discrepancy and the number of jumps"):
1. `step_compare` (abstract Koksma for step functions): if `F` (bounded by `1`) is constant between
   consecutive points of a finite set `B ⊆ [0,1)`, then its averages over two finite point families in
   `[0,1)` with half-arc discrepancies `Dx, Dy` differ by at most `2 |B| (Dx + Dy)`. Induction on the
   largest breakpoint.
2. the cube of `gU` is constant between the `2^K L` points `fract(j/L - c_S)`, and is `1`-periodic;
3. the progression `θ₀ + u ξ` has half-arc discrepancy `≤ 8/(N+1) + N/(δY)` (Erdős–Turán), the grid
   `k/L²` has discrepancy `≤ 1/L²`.
-/

open Finset

namespace H4

namespace PL

/-- uniform average of a function over a finite type. -/
noncomputable def favg {ι : Type*} [Fintype ι] (F : ℝ → ℂ) (x : ι → ℝ) : ℂ :=
  ((Fintype.card ι : ℂ))⁻¹ * ∑ i, F (x i)

/-- the half-arc counting function. -/
noncomputable def hcount {ι : Type*} [Fintype ι] (x : ι → ℝ) (p : ℝ) : ℝ :=
  ((univ.filter (fun i => x i < p)).card : ℝ)

/-- `F` is constant between consecutive points of `B` (on `[0,1)`). -/
def StepOn (B : Finset ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ θ θ', 0 ≤ θ → θ ≤ θ' → θ' < 1 → (∀ p ∈ B, ¬ (θ < p ∧ p ≤ θ')) → F θ = F θ'

lemma favg_sub {ι : Type*} [Fintype ι] (F G : ℝ → ℂ) (x : ι → ℝ) :
    favg F x - favg G x = favg (fun θ => F θ - G θ) x := by
  unfold favg; rw [← mul_sub, ← Finset.sum_sub_distrib]

/-- the average of a step `c · 1[θ ≥ a]` is `c` times the upper-arc proportion. -/
lemma favg_step {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ℝ) (c : ℂ) :
    favg (fun θ => if a ≤ θ then c else 0) x
      = c * (((Fintype.card ι : ℂ))⁻¹ * ((univ.filter (fun i => a ≤ x i)).card : ℂ)) := by
  unfold favg
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

lemma card_upper {ι : Type*} [Fintype ι] (x : ι → ℝ) (a : ℝ) :
    ((univ.filter (fun i => a ≤ x i)).card : ℝ) = Fintype.card ι - hcount x a := by
  unfold hcount
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => x i < a)
  have e : (univ.filter (fun i => ¬ x i < a)) = univ.filter (fun i => a ≤ x i) := by
    ext i; simp [not_lt]
  rw [e, card_univ] at h
  have : (((univ.filter (fun i => x i < a)).card : ℕ) : ℝ)
      + (((univ.filter (fun i => a ≤ x i)).card : ℕ) : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast h
  linarith

/-- ABSTRACT KOKSMA FOR STEP FUNCTIONS (PROVED). -/
theorem step_compare {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (hy : ∀ k, 0 ≤ y k ∧ y k < 1)
    (hι : 0 < Fintype.card ι) (hκ : 0 < Fintype.card κ) (Dx Dy : ℝ)
    (hDx : ∀ p, 0 ≤ p → p < 1 → |hcount x p / Fintype.card ι - p| ≤ Dx)
    (hDy : ∀ p, 0 ≤ p → p < 1 → |hcount y p / Fintype.card κ - p| ≤ Dy) :
    ∀ B : Finset ℝ, (∀ p ∈ B, 0 ≤ p ∧ p < 1) → ∀ F : ℝ → ℂ, (∀ θ, ‖F θ‖ ≤ 1) → StepOn B F →
      ‖favg F x - favg F y‖ ≤ 2 * B.card * (Dx + Dy) := by
  have hιr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have hκr : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hκ
  intro B
  induction B using Finset.induction_on_max with
  | empty =>
    intro _ F _ hF
    -- constant on `[0,1)`
    have hc : ∀ θ, 0 ≤ θ → θ < 1 → F θ = F 0 := by
      intro θ h0 h1
      exact (hF 0 θ le_rfl h0 h1 (by simp)).symm
    have h1 : favg F x = F 0 := by
      unfold favg
      rw [Finset.sum_congr rfl (fun i _ => hc (x i) (hx i).1 (hx i).2), Finset.sum_const,
        card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hι.ne'), one_mul]
    have h2 : favg F y = F 0 := by
      unfold favg
      rw [Finset.sum_congr rfl (fun i _ => hc (y i) (hy i).1 (hy i).2), Finset.sum_const,
        card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hκ.ne'), one_mul]
    rw [h1, h2, sub_self, norm_zero]
    simp
  | insert a s hlt ih =>
    intro hB F hFn hF
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha := hB a (mem_insert_self a s)
    have hs : ∀ p ∈ s, 0 ≤ p ∧ p < 1 := fun p hp => hB p (mem_insert_of_mem hp)
    -- the point just before `a`
    set q : ℝ := if h : s.Nonempty then s.max' h else 0 with hq
    have hq0 : 0 ≤ q := by
      rw [hq]; split_ifs with h
      · exact (hs _ (s.max'_mem h)).1
      · exact le_rfl
    have hqa : q ≤ a := by
      rw [hq]; split_ifs with h
      · exact (hlt _ (s.max'_mem h)).le
      · exact ha.1
    have hqmax : ∀ p ∈ s, p ≤ q := by
      intro p hp
      rw [hq, dif_pos ⟨p, hp⟩]; exact s.le_max' p hp
    set G : ℝ → ℂ := fun θ => if θ < a then F θ else F q with hG
    have hGn : ∀ θ, ‖G θ‖ ≤ 1 := by intro θ; simp only [hG]; split_ifs <;> exact hFn _
    have hGs : StepOn s G := by
      intro θ θ' h0 hle h1 hno
      simp only [hG]
      by_cases h' : θ' < a
      · rw [if_pos (lt_of_le_of_lt hle h'), if_pos h']
        refine hF θ θ' h0 hle h1 (fun p hp => ?_)
        rw [mem_insert] at hp
        rcases hp with rfl | hp
        · intro hc; linarith [hc.2]
        · exact hno p hp
      · by_cases hθ : θ < a
        · rw [if_pos hθ, if_neg h']
          by_cases hθq : q ≤ θ
          · refine (hF q θ hq0 hθq (by linarith [ha.2]) (fun p hp => ?_)).symm
            rw [mem_insert] at hp
            rcases hp with rfl | hp
            · intro hc; linarith [hc.2]
            · intro hc; linarith [hqmax p hp, hc.1]
          · exfalso
            push_neg at hθq
            have hsne : s.Nonempty := by
              by_contra hne
              rw [hq, dif_neg hne] at hθq; linarith
            have hqs : q ∈ s := by rw [hq, dif_pos hsne]; exact s.max'_mem hsne
            exact hno q hqs ⟨hθq, by linarith⟩
        · rw [if_neg hθ, if_neg h']
    have hih := ih hs G hGn hGs
    -- the difference is a single step at `a`
    have hFG : ∀ θ, 0 ≤ θ → θ < 1 → F θ - G θ = if a ≤ θ then F a - F q else 0 := by
      intro θ h0 h1
      simp only [hG]
      by_cases h' : θ < a
      · rw [if_pos h', if_neg (not_le.mpr h'), sub_self]
      · push_neg at h'
        rw [if_neg (not_lt.mpr h'), if_pos h']
        congr 1
        refine (hF a θ ha.1 h' h1 (fun p hp => ?_)).symm
        rw [mem_insert] at hp
        rcases hp with rfl | hp
        · intro hc; linarith [hc.1]
        · intro hc; linarith [hlt p hp, hc.1]
    have hstepx : favg (fun θ => F θ - G θ) x
        = favg (fun θ => if a ≤ θ then F a - F q else 0) x := by
      unfold favg
      congr 1
      exact Finset.sum_congr rfl (fun k _ => hFG (x k) (hx k).1 (hx k).2)
    have hstepy : favg (fun θ => F θ - G θ) y
        = favg (fun θ => if a ≤ θ then F a - F q else 0) y := by
      unfold favg
      congr 1
      exact Finset.sum_congr rfl (fun k _ => hFG (y k) (hy k).1 (hy k).2)
    have hdiff : favg F x - favg F y = (favg G x - favg G y)
        + ((F a - F q) * (((Fintype.card ι : ℂ))⁻¹ * ((univ.filter (fun i => a ≤ x i)).card : ℂ)
          - ((Fintype.card κ : ℂ))⁻¹ * ((univ.filter (fun k => a ≤ y k)).card : ℂ))) := by
      have e1 := favg_sub F G x
      have e2 := favg_sub F G y
      rw [hstepx, favg_step] at e1
      rw [hstepy, favg_step] at e2
      linear_combination e1 - e2
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have hc : ‖F a - F q‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hFn a, hFn q])
    have hp1 : ‖((Fintype.card ι : ℂ))⁻¹ * ((univ.filter (fun i => a ≤ x i)).card : ℂ)
          - ((Fintype.card κ : ℂ))⁻¹ * ((univ.filter (fun k => a ≤ y k)).card : ℂ)‖ ≤ Dx + Dy := by
      have ex : ((Fintype.card ι : ℂ))⁻¹ * ((univ.filter (fun i => a ≤ x i)).card : ℂ)
          = (((1 - hcount x a / Fintype.card ι : ℝ)) : ℂ) := by
        rw [show ((univ.filter (fun i => a ≤ x i)).card : ℂ)
            = (((univ.filter (fun i => a ≤ x i)).card : ℝ) : ℂ) by push_cast; rfl, card_upper]
        push_cast
        rw [inv_mul_eq_div, sub_div, div_self (by exact_mod_cast hι.ne')]
      have ey : ((Fintype.card κ : ℂ))⁻¹ * ((univ.filter (fun k => a ≤ y k)).card : ℂ)
          = (((1 - hcount y a / Fintype.card κ : ℝ)) : ℂ) := by
        rw [show ((univ.filter (fun k => a ≤ y k)).card : ℂ)
            = (((univ.filter (fun k => a ≤ y k)).card : ℝ) : ℂ) by push_cast; rfl, card_upper]
        push_cast
        rw [inv_mul_eq_div, sub_div, div_self (by exact_mod_cast hκ.ne')]
      rw [ex, ey, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hDx a ha.1 ha.2
      have h2 := hDy a ha.1 ha.2
      have : (1 - hcount x a / Fintype.card ι) - (1 - hcount y a / Fintype.card κ)
          = -((hcount x a / Fintype.card ι - a) - (hcount y a / Fintype.card κ - a)) := by ring
      rw [this, abs_neg]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hD0 : 0 ≤ Dx + Dy := by
      have h1 := hDx a ha.1 ha.2
      have h2 := hDy a ha.1 ha.2
      linarith [abs_nonneg (hcount x a / Fintype.card ι - a), abs_nonneg (hcount y a / Fintype.card κ - a)]
    rw [norm_mul]
    have hcard : (insert a s).card = s.card + 1 := card_insert_of_notMem has
    rw [hcard]
    push_cast
    nlinarith [norm_nonneg (F a - F q)]

/-- the floor of `L · fract` is unchanged between consecutive points `k/L`. -/
lemma floor_fract_eq (L : ℕ) (hL : 0 < L) (y y' : ℝ) (hyy : y ≤ y')
    (hno : ∀ k : ℤ, ¬ (y < (k : ℝ) / L ∧ (k : ℝ) / L ≤ y')) :
    ⌊(L : ℝ) * Int.fract y⌋ = ⌊(L : ℝ) * Int.fract y'⌋ := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hmono : ⌊(L : ℝ) * y⌋ ≤ ⌊(L : ℝ) * y'⌋ := Int.floor_mono (by nlinarith)
  have heq : ⌊(L : ℝ) * y⌋ = ⌊(L : ℝ) * y'⌋ := by
    by_contra hne
    have hlt : ⌊(L : ℝ) * y⌋ + 1 ≤ ⌊(L : ℝ) * y'⌋ := by omega
    apply hno (⌊(L : ℝ) * y⌋ + 1)
    constructor
    · rw [lt_div_iff₀ hLr]
      have := Int.lt_floor_add_one ((L : ℝ) * y)
      push_cast; linarith
    · rw [div_le_iff₀ hLr]
      have h1 : ((⌊(L : ℝ) * y⌋ + 1 : ℤ) : ℝ) ≤ ((⌊(L : ℝ) * y'⌋ : ℤ) : ℝ) := by exact_mod_cast hlt
      have h2 := Int.floor_le ((L : ℝ) * y')
      linarith
  have hfl : ∀ z : ℝ, ⌊z⌋ = ⌊(L : ℝ) * z⌋ / (L : ℤ) := by
    intro z
    have := Int.floor_div_natCast ((L : ℝ) * z) L
    rw [mul_div_cancel_left₀ _ hLr.ne'] at this
    exact this
  have hyfl : ⌊y⌋ = ⌊y'⌋ := by rw [hfl y, hfl y', heq]
  have hfr : ∀ z : ℝ, ⌊(L : ℝ) * Int.fract z⌋ = ⌊(L : ℝ) * z⌋ - (L : ℤ) * ⌊z⌋ := by
    intro z
    rw [Int.fract, mul_sub, show (L : ℝ) * (⌊z⌋ : ℝ) = (((L : ℤ) * ⌊z⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
  rw [hfr y, hfr y', heq, hyfl]

/-- `gU` is `1`-periodic. -/
lemma gU_add_int (b : ℕ) (γ : ℝ) (Lx : ℕ) (θ : ℝ) (n : ℤ) :
    Int.claim_block_deletion_gU b γ Lx (θ + n) = Int.claim_block_deletion_gU b γ Lx θ := by
  unfold Int.claim_block_deletion_gU
  rw [Int.fract_add_intCast]

/-- the vertex offsets of the cube. -/
noncomputable def cOff {K : ℕ} (α : Fin K → ℝ) (S : Fin K → Bool) : ℝ :=
  ∑ i, if S i then α i else 0

lemma cube_gU_closed (b : ℕ) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) (θ : ℝ) :
    Int.claim_block_deletion_cube K α (Int.claim_block_deletion_gU b γ Lx) θ =
      ∏ S : Fin K → Bool, Int.claim_block_deletion_cq S
        (Int.claim_block_deletion_gU b γ Lx (θ + cOff α S)) := by
  rw [Int.claim_block_deletion_cube_closed]; rfl

lemma cube_gU_periodic (b : ℕ) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) (θ : ℝ) :
    Int.claim_block_deletion_cube K α (Int.claim_block_deletion_gU b γ Lx) θ =
      Int.claim_block_deletion_cube K α (Int.claim_block_deletion_gU b γ Lx) (Int.fract θ) := by
  rw [cube_gU_closed, cube_gU_closed]
  refine Finset.prod_congr rfl (fun S _ => ?_)
  congr 1
  have : θ + cOff α S = (Int.fract θ + cOff α S) + (⌊θ⌋ : ℤ) := by
    rw [Int.fract]; ring
  rw [this, gU_add_int]

/-- the breakpoints of the cube of `gU`. -/
noncomputable def bpts (b Lx K : ℕ) (α : Fin K → ℝ) : Finset ℝ :=
  ((univ : Finset (Fin K → Bool)) ×ˢ range (b ^ Lx)).image
    (fun q => Int.fract ((q.2 : ℝ) / (b ^ Lx : ℕ) - cOff α q.1))

lemma bpts_card (b Lx K : ℕ) (α : Fin K → ℝ) : (bpts b Lx K α).card ≤ 2 ^ K * b ^ Lx := by
  unfold bpts
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, card_univ, card_range, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma bpts_mem (b Lx K : ℕ) (α : Fin K → ℝ) : ∀ p ∈ bpts b Lx K α, 0 ≤ p ∧ p < 1 := by
  intro p hp
  unfold bpts at hp
  rw [mem_image] at hp
  obtain ⟨q, _, rfl⟩ := hp
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- the cube of `gU` is a step function with breakpoints `bpts`. -/
lemma cube_gU_step (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) (α : Fin K → ℝ) :
    StepOn (bpts b Lx K α) (Int.claim_block_deletion_cube K α (Int.claim_block_deletion_gU b γ Lx)) := by
  intro θ θ' h0 hle h1 hno
  rw [cube_gU_closed, cube_gU_closed]
  refine Finset.prod_congr rfl (fun S _ => ?_)
  congr 1
  unfold Int.claim_block_deletion_gU
  set L : ℕ := b ^ Lx with hLdef
  have hL : 0 < L := by rw [hLdef]; positivity
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have e : (b : ℝ) ^ Lx = (L : ℝ) := by rw [hLdef]; push_cast; ring
  rw [e, floor_fract_eq L hL (θ + cOff α S) (θ' + cOff α S) (by linarith) ?_]
  intro k hk
  -- the point `k/L - c_S` lies in `(θ, θ']`, hence is a breakpoint there
  set j : ℕ := (k % (L : ℤ)).toNat with hj
  have hkmod : 0 ≤ k % (L : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hL.ne')
  have hjL : j < L := by
    have := Int.emod_lt_of_pos k (by exact_mod_cast hL : (0 : ℤ) < L)
    omega
  have hp : (k : ℝ) / L - cOff α S ∈ bpts b Lx K α := by
    unfold bpts
    rw [mem_image]
    refine ⟨(S, j), by simp only [mem_product, mem_univ, mem_range, true_and]; exact hjL, ?_⟩
    have hkeq : (k : ℝ) / L - cOff α S = ((j : ℝ) / (L : ℕ) - cOff α S) + ((k / (L : ℤ) : ℤ) : ℝ) := by
      have hdm := Int.emod_add_ediv_mul k (L : ℤ)
      have hjz : ((j : ℕ) : ℤ) = k % (L : ℤ) := by rw [hj]; exact Int.toNat_of_nonneg hkmod
      have : (k : ℝ) = (j : ℝ) + (L : ℝ) * ((k / (L : ℤ) : ℤ) : ℝ) := by
        have : (k : ℤ) = (j : ℤ) + (L : ℤ) * (k / (L : ℤ)) := by rw [hjz]; linarith
        exact_mod_cast this
      rw [this]; field_simp; ring
    show Int.fract ((j : ℝ) / (L : ℕ) - cOff α S) = (k : ℝ) / L - cOff α S
    have hrange : 0 ≤ (k : ℝ) / L - cOff α S ∧ (k : ℝ) / L - cOff α S < 1 := by
      constructor <;> linarith [hk.1, hk.2]
    rw [← Int.fract_add_intCast ((j : ℝ) / (L : ℕ) - cOff α S) (k / (L : ℤ)), ← hkeq,
      Int.fract_eq_self.mpr hrange]
  exact hno _ hp ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- half-arc discrepancy of an arithmetic progression (Erdős–Turán). -/
lemma ap_disc (θ₀ ξ δ : ℝ) (N Y : ℕ) (hY : 1 ≤ Y) (hδ : 0 < δ)
    (htest : ∀ m : ℕ, 1 ≤ m → m ≤ N → δ ≤ dist1 ((m : ℝ) * ξ)) :
    ∀ p, 0 ≤ p → p < 1 →
      |hcount (fun u : Fin Y => Int.fract (θ₀ + u * ξ)) p / Fintype.card (Fin Y) - p|
        ≤ 8 / ((N : ℝ) + 1) + N / (δ * Y) := by
  intro p hp0 hp1
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  have hcnt : hcount (fun u : Fin Y => Int.fract (θ₀ + u * ξ)) p
      = (DigitSums.ErdosTuran.rcount (fun t : Fin Y => (t : ℝ) * ξ + θ₀) 0 p : ℝ) := by
    unfold hcount DigitSums.ErdosTuran.rcount
    congr 2
    ext t
    simp only [mem_filter, mem_univ, true_and, sub_zero]
    rw [add_comm]
  have hξt : ∀ h ∈ Icc 1 N, (h : ℝ) * ξ - round ((h : ℝ) * ξ) ≠ 0 := by
    intro h hh
    rw [mem_Icc] at hh
    have := htest h hh.1 hh.2
    intro h0; unfold dist1 at this; rw [h0, abs_zero] at this; linarith
  have hET := DigitSums.ErdosTuran.erdos_turan_AP Y ξ θ₀ 0 p hp0 hp1.le N hξt
  have hsum : ∑ h ∈ Icc 1 N, 1 / ((h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) ≤ N / δ := by
    calc _ ≤ ∑ _h ∈ Icc 1 N, 1 / δ := by
          refine sum_le_sum (fun h hh => ?_)
          rw [mem_Icc] at hh
          have hd := htest h hh.1 hh.2
          unfold dist1 at hd
          have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
          have hpos : 0 < (h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by
            have : 0 < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by linarith
            positivity
          rw [div_le_div_iff₀ hpos hδ, one_mul, one_mul]
          nlinarith
      _ = N / δ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv]
  rw [hcnt, Fintype.card_fin]
  have h1 : |(DigitSums.ErdosTuran.rcount (fun t : Fin Y => (t : ℝ) * ξ + θ₀) 0 p : ℝ) - Y * p|
      ≤ 8 * Y / ((N : ℝ) + 1) + N / δ := hET.trans (add_le_add le_rfl hsum)
  have e : (DigitSums.ErdosTuran.rcount (fun t : Fin Y => (t : ℝ) * ξ + θ₀) 0 p : ℝ) / Y - p
      = ((DigitSums.ErdosTuran.rcount (fun t : Fin Y => (t : ℝ) * ξ + θ₀) 0 p : ℝ) - Y * p) / Y := by
    rw [sub_div, mul_div_cancel_left₀ _ hYr.ne']
  rw [e, abs_div, abs_of_pos hYr, div_le_iff₀ hYr]
  have e2 : (8 / ((N : ℝ) + 1) + N / (δ * Y)) * Y = 8 * Y / ((N : ℝ) + 1) + N / δ := by
    field_simp
  rw [e2]; exact h1

/-- half-arc discrepancy of the grid `(x + r/L)/L`. -/
lemma grid_disc (L : ℕ) (hL : 0 < L) :
    ∀ p, 0 ≤ p → p < 1 →
      |hcount (fun q : Fin L × Fin L => ((q.1 : ℝ) + (q.2 : ℝ) / L) / L) p
          / Fintype.card (Fin L × Fin L) - p| ≤ 1 / (L : ℝ) ^ 2 := by
  intro p hp0 hp1
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set M := L * L with hM
  have hMr : (M : ℝ) = (L : ℝ) ^ 2 := by rw [hM]; push_cast; ring
  have hM0 : (0 : ℝ) < M := by rw [hMr]; positivity
  have hval : ∀ q : Fin L × Fin L, ((q.1 : ℝ) + (q.2 : ℝ) / L) / L
      = ((finProdFinEquiv q : ℕ) : ℝ) / M := by
    intro q
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    rw [hMr]; push_cast; field_simp; ring
  have hcnt : hcount (fun q : Fin L × Fin L => ((q.1 : ℝ) + (q.2 : ℝ) / L) / L) p
      = (⌈p * M⌉₊ : ℝ) := by
    unfold hcount
    have h1 : (univ.filter (fun q : Fin L × Fin L => ((q.1 : ℝ) + (q.2 : ℝ) / L) / L < p)).card
        = (univ.filter (fun k : Fin M => ((k : ℕ) : ℝ) / M < p)).card := by
      rw [Finset.card_filter, Finset.card_filter]
      simp_rw [hval]
      exact Equiv.sum_comp finProdFinEquiv (fun k : Fin (L * L) => if ((k : ℕ) : ℝ) / M < p then 1 else 0)
    have h2 : (univ.filter (fun k : Fin M => ((k : ℕ) : ℝ) / M < p)).card = ⌈p * M⌉₊ := by
      rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun k : ℕ => if (k : ℝ) / M < p then 1 else 0)]
      rw [← Finset.card_filter]
      have hceil : ⌈p * M⌉₊ ≤ M := by
        rw [Nat.ceil_le]; nlinarith
      have : (range M).filter (fun k : ℕ => (k : ℝ) / M < p) = range ⌈p * M⌉₊ := by
        ext k
        simp only [mem_filter, mem_range]
        rw [div_lt_iff₀ hM0]
        constructor
        · intro h; exact Nat.lt_ceil.mpr h.2
        · intro h; exact ⟨lt_of_lt_of_le h hceil, Nat.lt_ceil.mp h⟩
      rw [this, card_range]
    rw [h1, h2]
  rw [hcnt, Fintype.card_prod, Fintype.card_fin, ← hM]
  have hc1 := Nat.le_ceil (p * M)
  have hc2 := Nat.ceil_lt_add_one (show 0 ≤ p * M by positivity)
  have e : (⌈p * M⌉₊ : ℝ) / (M : ℕ) - p = ((⌈p * M⌉₊ : ℝ) - p * M) / M := by field_simp
  have habs : |(⌈p * M⌉₊ : ℝ) - p * M| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [e, abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
  have : 1 / (L : ℝ) ^ 2 * (M : ℝ) = 1 := by rw [hMr]; field_simp
  rw [this]; exact habs

/-- `ap_uniform`, PROVED. -/
theorem ap_uniform_proof (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Lx : ℕ) (α : Fin K → ℝ) (θ₀ ξ δ : ℝ) (N Y : ℕ), 1 ≤ Y → 0 < δ →
      (∀ m : ℕ, 1 ≤ m → m ≤ N → δ ≤ dist1 ((m : ℝ) * ξ)) →
      ‖((Y : ℂ))⁻¹ * ∑ u ∈ range Y, Int.claim_block_deletion_cube K α
          (Int.claim_block_deletion_gU b γ Lx) (θ₀ + u * ξ)
        - Int.claim_block_deletion_Phi b γ Lx K α‖
        ≤ C * (b : ℝ) ^ Lx * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / ((b : ℝ) ^ Lx) ^ 2) := by
  refine ⟨16 * 2 ^ K, by positivity, ?_⟩
  intro Lx α θ₀ ξ δ N Y hY hδ htest
  set L : ℕ := b ^ Lx with hLdef
  have hL : 0 < L := by rw [hLdef]; positivity
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hLe : (b : ℝ) ^ Lx = (L : ℝ) := by rw [hLdef]; push_cast; ring
  set F := Int.claim_block_deletion_cube K α (Int.claim_block_deletion_gU b γ Lx) with hF
  set x : Fin Y → ℝ := fun u => Int.fract (θ₀ + u * ξ) with hx
  set y : Fin L × Fin L → ℝ := fun q => ((q.1 : ℝ) + (q.2 : ℝ) / L) / L with hy
  have hFn : ∀ θ, ‖F θ‖ ≤ 1 := fun θ =>
    Int.claim_block_deletion_cube_norm' K α _ (fun z => by
      unfold Int.claim_block_deletion_gU; exact (H4.norm_e _).le) θ
  have hxm : ∀ u, 0 ≤ x u ∧ x u < 1 := fun u => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hym : ∀ q, 0 ≤ y q ∧ y q < 1 := by
    intro q
    simp only [hy]
    constructor
    · positivity
    · rw [div_lt_one hLr]
      have h1 : (q.2 : ℝ) / L < 1 := by
        rw [div_lt_one hLr]; exact_mod_cast q.2.isLt
      have h2 : (q.1 : ℝ) + 1 ≤ L := by exact_mod_cast q.1.isLt
      linarith
  have hYc : 0 < Fintype.card (Fin Y) := by rw [Fintype.card_fin]; omega
  have hLc : 0 < Fintype.card (Fin L × Fin L) := by
    rw [Fintype.card_prod, Fintype.card_fin]; positivity
  have hsc := step_compare x y hxm hym hYc hLc (8 / ((N : ℝ) + 1) + N / (δ * Y)) (1 / (L : ℝ) ^ 2)
    (ap_disc θ₀ ξ δ N Y hY hδ htest) (grid_disc L hL) (bpts b Lx K α) (bpts_mem b Lx K α) F hFn
    (cube_gU_step b hb γ Lx K α)
  have hlhs : ((Y : ℂ))⁻¹ * ∑ u ∈ range Y, F (θ₀ + u * ξ) = favg F x := by
    unfold favg
    rw [Fintype.card_fin]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun u => F (θ₀ + u * ξ))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    simp only [hx, hF]
    exact cube_gU_periodic b γ Lx K α _
  have hs : ∑ q : Fin L × Fin L, F (y q)
      = ∑ a ∈ range L, ∑ c ∈ range L, F (((a : ℝ) + (c : ℝ) / L) / L) := by
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => ∑ c : Fin L, F (((a : ℝ) + (c : ℝ) / L) / L)) L]
    refine sum_congr rfl (fun a _ => ?_)
    exact Fin.sum_univ_eq_sum_range (fun c : ℕ => F (((a : ℝ) + (c : ℝ) / L) / L)) L
  have hrhs : Int.claim_block_deletion_Phi b γ Lx K α = favg F y := by
    unfold Int.claim_block_deletion_Phi favg
    rw [← hLdef, Fintype.card_prod, Fintype.card_fin, hs]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_comm]
    push_cast
    ring
  rw [hlhs, hrhs]
  refine hsc.trans ?_
  have hB := bpts_card b Lx K α
  have hBr : ((bpts b Lx K α).card : ℝ) ≤ 2 ^ K * L := by
    rw [hLdef]; exact_mod_cast hB
  rw [hLe]
  have hD0 : 0 ≤ 8 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / (L : ℝ) ^ 2 := by positivity
  have hD1 : 8 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / (L : ℝ) ^ 2
      ≤ 8 * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / (L : ℝ) ^ 2) := by
    have a1 : 0 ≤ (N : ℝ) / (δ * Y) := by positivity
    have a2 : 0 ≤ 1 / (L : ℝ) ^ 2 := by positivity
    have : 8 / ((N : ℝ) + 1) = 8 * (1 / ((N : ℝ) + 1)) := by ring
    linarith
  calc 2 * ((bpts b Lx K α).card : ℝ) * (8 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / (L : ℝ) ^ 2)
      ≤ 2 * (2 ^ K * L) * (8 * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / (L : ℝ) ^ 2)) := by
        gcongr
    _ = 16 * 2 ^ K * (L : ℝ) * (1 / ((N : ℝ) + 1) + N / (δ * Y) + 1 / (L : ℝ) ^ 2) := by ring

/-- the shift coordinate: `⌊L' x⌋ ≡ m (mod L')` puts `fract x` in the arc `[m/L', (m+1)/L')`. -/
lemma cell_of_cast (L' : ℕ) (hL : 0 < L') (x : ℝ) (m : ZMod L')
    (h : ((⌊(L' : ℝ) * x⌋ : ℤ) : ZMod L') = m) :
    Int.fract (x - ((m.val : ℕ) : ℝ) / L') < 1 / L' := by
  have hLr : (0 : ℝ) < L' := by exact_mod_cast hL
  have hfr : ⌊(L' : ℝ) * Int.fract x⌋ = ⌊(L' : ℝ) * x⌋ - (L' : ℤ) * ⌊x⌋ := by
    rw [Int.fract, mul_sub, show (L' : ℝ) * (⌊x⌋ : ℝ) = (((L' : ℤ) * ⌊x⌋ : ℤ) : ℝ) by push_cast; ring,
      Int.floor_sub_intCast]
  have hk0 : 0 ≤ ⌊(L' : ℝ) * Int.fract x⌋ := Int.floor_nonneg.mpr (by positivity)
  have hk1 : ⌊(L' : ℝ) * Int.fract x⌋ < L' := by
    rw [Int.floor_lt]; push_cast
    have := Int.fract_lt_one x
    nlinarith
  set k := ⌊(L' : ℝ) * Int.fract x⌋ with hk
  have hcast : ((k : ℤ) : ZMod L') = m := by
    rw [hfr]; push_cast
    rw [ZMod.natCast_self, zero_mul, sub_zero]; exact h
  have hkm : k.toNat = m.val := by
    have : ((k.toNat : ℕ) : ZMod L') = m := by
      rw [← hcast, ← Int.cast_natCast, Int.toNat_of_nonneg hk0]
    rw [← this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hkr : ((m.val : ℕ) : ℝ) = (k : ℝ) := by
    rw [← hkm, ← Int.cast_natCast, Int.toNat_of_nonneg hk0]
  have hlo : ((m.val : ℕ) : ℝ) / L' ≤ Int.fract x := by
    rw [hkr, div_le_iff₀ hLr]
    have := Int.floor_le ((L' : ℝ) * Int.fract x)
    rw [← hk] at this; linarith
  have hhi : Int.fract x < ((m.val : ℕ) : ℝ) / L' + 1 / L' := by
    rw [hkr, ← add_div, lt_div_iff₀ hLr]
    have := Int.lt_floor_add_one ((L' : ℝ) * Int.fract x)
    rw [← hk] at this; linarith
  have e : Int.fract (x - ((m.val : ℕ) : ℝ) / L') = Int.fract x - ((m.val : ℕ) : ℝ) / L' := by
    rw [Int.fract_eq_iff]
    have hL1 : 1 / (L' : ℝ) ≤ 1 := by rw [div_le_one hLr]; exact_mod_cast hL
    refine ⟨by linarith, by linarith [Int.fract_lt_one x], ⌊x⌋, ?_⟩
    rw [Int.fract]; ring
  rw [e]; linarith

/-- (Dt), PROVED: the shift coordinate is equidistributed at resolution `1/L'` (Erdős–Turán with
the test `‖m a k₁ / U‖ ≥ δ`). -/
lemma shift_density (L' J N : ℕ) (hL : 0 < L') (ξ δ : ℝ) (hδ : 0 < δ)
    (htest : ∀ m : ℕ, 1 ≤ m → m ≤ N → δ ≤ dist1 ((m : ℝ) * ξ)) (m : ZMod L') :
    ∑ t ∈ range J, (if ((⌊(L' : ℝ) * (t * ξ)⌋ : ℤ) : ZMod L') = m then (1 : ℝ) else 0)
      ≤ J / L' + 8 * J / ((N : ℝ) + 1) + N / δ := by
  have hLr : (0 : ℝ) < L' := by exact_mod_cast hL
  have h1 : ∑ t ∈ range J, (if ((⌊(L' : ℝ) * (t * ξ)⌋ : ℤ) : ZMod L') = m then (1 : ℝ) else 0)
      ≤ (DigitSums.ErdosTuran.rcount (fun t : Fin J => (t : ℝ) * ξ + 0) (((m.val : ℕ) : ℝ) / L')
          (1 / L') : ℝ) := by
    unfold DigitSums.ErdosTuran.rcount
    rw [← Fin.sum_univ_eq_sum_range (fun t => if ((⌊(L' : ℝ) * (t * ξ)⌋ : ℤ) : ZMod L') = m
      then (1 : ℝ) else 0) J]
    rw [Finset.card_filter]
    push_cast
    refine sum_le_sum (fun t _ => ?_)
    split_ifs with hA hB hB
    · exact le_rfl
    · exact absurd (by rw [add_zero]; exact cell_of_cast L' hL _ m hA) hB
    · norm_num
    · exact le_rfl
  have hξt : ∀ h ∈ Icc 1 N, (h : ℝ) * ξ - round ((h : ℝ) * ξ) ≠ 0 := by
    intro h hh
    rw [mem_Icc] at hh
    have := htest h hh.1 hh.2
    intro h0; unfold dist1 at this; rw [h0, abs_zero] at this; linarith
  have hℓ0 : (0 : ℝ) ≤ 1 / L' := by positivity
  have hℓ1 : (1 : ℝ) / L' ≤ 1 := by
    rw [div_le_one hLr]; exact_mod_cast hL
  have hET := DigitSums.ErdosTuran.erdos_turan_AP J ξ 0 (((m.val : ℕ) : ℝ) / L') (1 / L') hℓ0 hℓ1 N hξt
  have hsum : ∑ h ∈ Icc 1 N, 1 / ((h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) ≤ N / δ := by
    calc _ ≤ ∑ _h ∈ Icc 1 N, 1 / δ := by
          refine sum_le_sum (fun h hh => ?_)
          rw [mem_Icc] at hh
          have hd := htest h hh.1 hh.2
          unfold dist1 at hd
          have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
          have hpos : 0 < (h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by
            have : 0 < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by linarith
            positivity
          rw [div_le_div_iff₀ hpos hδ, one_mul, one_mul]
          nlinarith
      _ = N / δ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv]
  have h2 := (abs_le.mp hET).2
  have e : (J : ℝ) * (1 / L') = J / L' := by ring
  linarith


/-- one-draw arc counts give the density of the difference of two independent uniform draws. -/
lemma pair_density (L' : ℕ) (hL : 0 < L') (T : Finset ℤ) (hT : T.Nonempty) (π : ℤ → ℝ)
    (hπ : ∀ τ ∈ T, π τ = (T.card : ℝ)⁻¹) (ξ B : ℝ)
    (hB : ∀ c : ℝ, ((T.filter (fun τ : ℤ => Int.fract ((τ : ℝ) * ξ - c) < 1 / L')).card : ℝ) ≤ B)
    (m : ZMod L') :
    ∑ τ ∈ T, ∑ τ' ∈ T, π τ * π τ' *
        (if ((⌊(L' : ℝ) * ((((τ - τ' : ℤ)) : ℝ) * ξ)⌋ : ℤ) : ZMod L') = m then (1 : ℝ) else 0)
      ≤ B / T.card := by
  have hn : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hin : ∀ τ' ∈ T, ∑ τ ∈ T,
      (if ((⌊(L' : ℝ) * ((((τ - τ' : ℤ)) : ℝ) * ξ)⌋ : ℤ) : ZMod L') = m then (1 : ℝ) else 0) ≤ B := by
    intro τ' _
    refine le_trans ?_ (hB ((τ' : ℝ) * ξ + ((m.val : ℕ) : ℝ) / L'))
    rw [Finset.card_filter]; push_cast
    refine sum_le_sum (fun τ _ => ?_)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      have := cell_of_cast L' hL _ m h1
      have e : (τ : ℝ) * ξ - ((τ' : ℝ) * ξ + ((m.val : ℕ) : ℝ) / L')
          = ((τ : ℝ) - τ') * ξ - ((m.val : ℕ) : ℝ) / L' := by ring
      rw [e]; exact this
    · norm_num
    · exact le_rfl
  calc ∑ τ ∈ T, ∑ τ' ∈ T, π τ * π τ' *
        (if ((⌊(L' : ℝ) * ((((τ - τ' : ℤ)) : ℝ) * ξ)⌋ : ℤ) : ZMod L') = m then (1 : ℝ) else 0)
      = ∑ τ' ∈ T, (T.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹ * ∑ τ ∈ T,
        (if ((⌊(L' : ℝ) * ((((τ - τ' : ℤ)) : ℝ) * ξ)⌋ : ℤ) : ZMod L') = m then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl (fun τ' hτ' => ?_)
        rw [Finset.mul_sum]
        refine sum_congr rfl (fun τ hτ => ?_)
        rw [hπ τ hτ, hπ τ' hτ']
    _ ≤ ∑ _τ' ∈ T, (T.card : ℝ)⁻¹ * (T.card : ℝ)⁻¹ * B :=
        sum_le_sum (fun τ' hτ' => mul_le_mul_of_nonneg_left (hin τ' hτ') (by positivity))
    _ = B / T.card := by rw [sum_const, nsmul_eq_mul]; field_simp

/-- (tool for `schedule_counts`, free / interval / bottom coordinates, PROVED) one-draw arc count
for a progression `τ ξ`, `τ < n`, by Erdős–Turán. -/
lemma free_arc_count (n N L' : ℕ) (hL : 0 < L') (ξ δ c : ℝ) (hδ : 0 < δ)
    (htest : ∀ m : ℕ, 1 ≤ m → m ≤ N → δ ≤ dist1 ((m : ℝ) * ξ)) :
    (((range n).filter (fun τ : ℕ => Int.fract ((τ : ℝ) * ξ - c) < 1 / L')).card : ℝ)
      ≤ n / L' + 8 * n / ((N : ℝ) + 1) + N / δ := by
  have hLr : (0 : ℝ) < L' := by exact_mod_cast hL
  have hcnt : (((range n).filter (fun τ : ℕ => Int.fract ((τ : ℝ) * ξ - c) < 1 / L')).card : ℝ)
      = (DigitSums.ErdosTuran.rcount (fun t : Fin n => (t : ℝ) * ξ + 0) c (1 / L') : ℝ) := by
    unfold DigitSums.ErdosTuran.rcount
    rw [Finset.card_filter, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun τ => if Int.fract ((τ : ℝ) * ξ - c) < 1 / L' then 1 else 0) n]
    simp only [add_zero]
  have hξt : ∀ h ∈ Icc 1 N, (h : ℝ) * ξ - round ((h : ℝ) * ξ) ≠ 0 := by
    intro h hh
    rw [mem_Icc] at hh
    have := htest h hh.1 hh.2
    intro h0; unfold dist1 at this; rw [h0, abs_zero] at this; linarith
  have hℓ0 : (0 : ℝ) ≤ 1 / L' := by positivity
  have hℓ1 : (1 : ℝ) / L' ≤ 1 := by rw [div_le_one hLr]; exact_mod_cast hL
  have hET := DigitSums.ErdosTuran.erdos_turan_AP n ξ 0 c (1 / L') hℓ0 hℓ1 N hξt
  have hsum : ∑ h ∈ Icc 1 N, 1 / ((h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)|) ≤ N / δ := by
    calc _ ≤ ∑ _h ∈ Icc 1 N, 1 / δ := by
          refine sum_le_sum (fun h hh => ?_)
          rw [mem_Icc] at hh
          have hd := htest h hh.1 hh.2
          unfold dist1 at hd
          have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
          have hpos : 0 < (h : ℝ) * |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by
            have : 0 < |(h : ℝ) * ξ - round ((h : ℝ) * ξ)| := by linarith
            positivity
          rw [div_le_div_iff₀ hpos hδ, one_mul, one_mul]
          nlinarith
      _ = N / δ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv]
  rw [hcnt]
  have h2 := (abs_le.mp hET).2
  have e : (n : ℝ) * (1 / L') = n / L' := by ring
  linarith

/-- (tool for `schedule_counts`, restricted coordinates, PROVED) the one-draw arc count for a
restricted set `S = {τ < J : ‖τ ξ₁‖ ≤ ε}` from the 2D Fejér bound
`Int.claim_block_deletion_fejer2`, a lower bound `ε J ≤ |S|` and a small error `8/δ`. -/
lemma restricted_arc_count (J L' : ℕ) (ξ₁ ξ₂ c ε δ X : ℝ) (hε : 0 < ε) (hε6 : ε ≤ 1 / 6)
    (hL3 : 3 ≤ L') (hδ : 0 < δ) (Ex : Finset (ℤ × ℤ))
    (htest : ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ε)⌋₊ : ℤ) → |h₂| ≤ (⌊1 / (3 * (1 / (L' : ℝ)))⌋₊ : ℤ) →
      (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex → δ ≤ dist1 (h₁ * ξ₁ + h₂ * ξ₂))
    (hlow : ε * J ≤ (((range J).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ₁) ≤ ε)).card : ℝ))
    (hasy : 8 / δ ≤ X * (ε * J) / L') (hX : 0 ≤ X) :
    (((range J).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ₁) ≤ ε ∧
        Int.fract ((τ : ℝ) * ξ₂ - c) < 1 / L')).card : ℝ)
      ≤ (288 * (1 + Ex.card) + X) / L' *
          (((range J).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ₁) ≤ ε)).card : ℝ) := by
  have hLr : (3 : ℝ) ≤ L' := by exact_mod_cast hL3
  have hL0 : (0 : ℝ) < L' := by linarith
  have hw0 : 0 < 1 / (L' : ℝ) := by positivity
  have hw3 : 1 / (L' : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hLr
  have hf := Int.claim_block_deletion_fejer2 J ξ₁ ξ₂ c ε (1 / L') δ hε hε6 hw0 hw3 hδ Ex htest
  have hH1 : 1 / (6 * ε) ≤ (⌊1 / (6 * ε)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hH2 : (L' : ℝ) / 3 ≤ (⌊1 / (3 * (1 / (L' : ℝ)))⌋₊ : ℝ) + 1 := by
    have h1 := (Nat.lt_floor_add_one (1 / (3 * (1 / (L' : ℝ))))).le
    have e : 1 / (3 * (1 / (L' : ℝ))) = (L' : ℝ) / 3 := by field_simp
    calc (L' : ℝ) / 3 = 1 / (3 * (1 / (L' : ℝ))) := e.symm
      _ ≤ _ := h1
  have hprod : 1 / (6 * ε) * ((L' : ℝ) / 3)
      ≤ ((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / (L' : ℝ)))⌋₊ : ℝ) + 1) :=
    mul_le_mul hH1 hH2 (by positivity) (by positivity)
  have hJ0 : (0 : ℝ) ≤ J := by positivity
  have hmain : 16 * (J : ℝ) * (1 + Ex.card) /
      (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / (L' : ℝ)))⌋₊ : ℝ) + 1))
      ≤ 288 * (1 + Ex.card) * (ε * J) / L' := by
    calc _ ≤ 16 * (J : ℝ) * (1 + Ex.card) / (1 / (6 * ε) * ((L' : ℝ) / 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = 288 * (1 + Ex.card) * (ε * J) / L' := by field_simp; ring
  refine hf.trans ?_
  calc 16 * (J : ℝ) * (1 + Ex.card) /
        (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / (L' : ℝ)))⌋₊ : ℝ) + 1)) + 8 / δ
      ≤ 288 * (1 + Ex.card) * (ε * J) / L' + X * (ε * J) / L' := add_le_add hmain hasy
    _ = (288 * (1 + Ex.card) + X) / L' * (ε * J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- (tool for `schedule_counts`, PROVED) a draw with `‖A τ / V‖ ≤ ε` and `ε V < R` satisfies the
deletion restriction `A τ ≡ D (mod V)`, `|D| < R`. -/
lemma dist1_restr (A V : ℕ) (hV : 0 < V) (τ : ℤ) (ε : ℝ) (R : ℕ)
    (hd : dist1 ((τ : ℝ) * A / V) ≤ ε) (hR : ε * V < R) :
    ∃ D : ℤ, |D| < (R : ℤ) ∧ (V : ℤ) ∣ (A : ℤ) * τ - D := by
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  set r := round ((τ : ℝ) * A / V) with hr
  refine ⟨(A : ℤ) * τ - V * r, ?_, ⟨r, by ring⟩⟩
  have e : (((A : ℤ) * τ - V * r : ℤ) : ℝ) = V * ((τ : ℝ) * A / V - r) := by
    push_cast; field_simp
  have h1 : |(((A : ℤ) * τ - V * r : ℤ) : ℝ)| < (R : ℝ) := by
    rw [e, abs_mul, abs_of_pos hVr]
    unfold dist1 at hd
    calc (V : ℝ) * |(τ : ℝ) * A / V - r| ≤ V * ε := mul_le_mul_of_nonneg_left hd hVr.le
      _ < R := by linarith
  have : ((|(A : ℤ) * τ - V * r| : ℤ) : ℝ) < ((R : ℤ) : ℝ) := by
    rw [Int.cast_abs]; exact_mod_cast h1
  exact_mod_cast this

/-- SUB-LEMMA `restricted_lower` (PROVED): the restricted set `{τ < J : ‖τ ξ‖ ≤ ε}` has at least
`ε J` elements, by Erdős–Turán (`Int.claim_block_deletion_ET_lower`) from the test
`‖h ξ‖ ≥ δ`, `1 ≤ h ≤ H₀`. -/
lemma restricted_lower (J H₀ : ℕ) (ξ ε δ : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ : 0 < δ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ H₀ → δ ≤ dist1 ((h : ℝ) * ξ))
    (hnum : 8 * J / ((H₀ : ℝ) + 1) + (1 + Real.log H₀) / δ ≤ ε * J) :
    ε * J ≤ (((range J).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ) ≤ ε)).card : ℝ) := by
  have hET := Int.claim_block_deletion_ET_lower J ξ 0 (-ε) (2 * ε) (by linarith) (by linarith)
    H₀ δ hδ htest
  have hsub : (DigitSums.ErdosTuran.rcount (fun t : Fin J => (t : ℝ) * ξ + 0) (-ε) (2 * ε) : ℝ)
      ≤ (((range J).filter (fun τ : ℕ => dist1 ((τ : ℝ) * ξ) ≤ ε)).card : ℝ) := by
    unfold DigitSums.ErdosTuran.rcount
    rw [Finset.card_filter, Finset.card_filter,
      ← Fin.sum_univ_eq_sum_range (fun τ => if dist1 ((τ : ℝ) * ξ) ≤ ε then 1 else 0) J]
    push_cast
    refine sum_le_sum (fun t _ => ?_)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      set x := (t : ℝ) * ξ
      have hf := Int.fract_nonneg (x + 0 - -ε)
      have e : x + 0 - -ε = x + ε := by ring
      rw [e] at h1 hf
      have hfl := Int.floor_add_fract (x + ε)
      unfold dist1
      have := round_le x (⌊x + ε⌋)
      refine this.trans ?_
      rw [abs_le]; constructor <;> linarith
    · norm_num
    · exact le_rfl
  linarith

end PL

end H4
