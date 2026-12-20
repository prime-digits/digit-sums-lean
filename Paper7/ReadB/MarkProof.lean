/-
  ReadB/MarkProof.lean — proof of lem:mark (`MarkStatement`).
  Route (a first-moment variant of the paper's proof, which uses Chebyshev): average over the
  coefficient vectors A ∈ K^{D²}, K = 𝔽₂[y]/(g):
  * E|Mark_A| = 2^{n-β}, and |Mark_A| ≤ 2^n, so at least a 2^{-β-1} fraction of the A have
    |Mark_A| ≥ 2^{n-β-1} (reverse Markov);
  * every rectangle of leg size ≥ D contains a D²-element sub-rectangle coded by
    (roles ∈ 4^n, two lists of D words), and each such set lies in Mark_A for a 2^{-βD²}
    fraction of the A (D²-wise independence);
  * 2·2^n·4^n·2^{2nD}·2^{-βD²} < 2^{-β} once βD² > 1 + 2n + 2nD + β, true for n ≥ D² + 1.
-/
import ReadB.MarkField

open Polynomial Finset

namespace ReadB

/-! ### First moment -/

theorem sum_card_mark {F : Type*} [Field F] [Fintype F] [DecidableEq F] {T : ℕ} (hT1 : 1 ≤ T)
    (hTF : T ≤ Fintype.card F) {W : Type*} [Fintype W] (φ : W → F) (G : Finset F) :
    ∑ A : Fin T → F, ((univ : Finset W).filter fun w => ev A (φ w) ∈ G).card
      = Fintype.card W * (G.card * Fintype.card F ^ (T - 1)) := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  rw [← card_univ (α := W), ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro w _
  obtain ⟨Q, hPQ, -, hQ⟩ := exists_subsuperset_card_eq (s := {φ w}) (t := univ) (n := T)
    (subset_univ _) (by simp; omega) (by simp [hTF])
  have := card_ev_mem Q {φ w} hQ hPQ G
  simp only [mem_singleton, forall_eq, card_singleton, pow_one] at this
  rw [← this, card_filter]

/-! ### Rectangles of leg size exactly `D`, coded by roles and two lists -/

/-- Role `0`: in `A`; `1`: in `B`; `2`: fixed to `0`; `3`: fixed to `1`. -/
def decodeBit (c : Fin 4) (y z : Bool) : Bool :=
  if c = 0 then y else if c = 1 then z else if c = 2 then false else true

/-- The `D²` words coded by `(roles, Y-list, Z-list)`. -/
def encR {n D : ℕ} (x : (Fin n → Fin 4) × (Fin D → Word n) × (Fin D → Word n)) :
    Finset (Word n) :=
  (univ : Finset (Fin D × Fin D)).image fun ab i => decodeBit (x.1 i) (x.2.1 ab.1 i) (x.2.2 ab.2 i)

theorem hasRect_encR {n D : ℕ} {S : Set (Word n)} (h : HasRect S D) :
    ∃ x : (Fin n → Fin 4) × (Fin D → Word n) × (Fin D → Word n),
      (encR x).card = D ^ 2 ∧ ∀ ξ ∈ encR x, ξ ∈ S := by
  classical
  obtain ⟨A, B, ξ, Y, Z, hAB, -, -, hY, hZ, hS⟩ := h
  have hY' : D ≤ Y.card := by exact_mod_cast hY
  have hZ' : D ≤ Z.card := by exact_mod_cast hZ
  obtain ⟨Y', hY's, hY'c⟩ := exists_subset_card_eq hY'
  obtain ⟨Z', hZ's, hZ'c⟩ := exists_subset_card_eq hZ'
  let ey : Fin D ≃ Y' := (Y'.equivFin.trans (finCongr hY'c)).symm
  let ez : Fin D ≃ Z' := (Z'.equivFin.trans (finCongr hZ'c)).symm
  let ys : Fin D → Word n := fun a i => if h : i ∈ A then (ey a : A → Bool) ⟨i, h⟩ else false
  let zs : Fin D → Word n := fun b i => if h : i ∈ B then (ez b : B → Bool) ⟨i, h⟩ else false
  let ρ : Fin n → Fin 4 := fun i => if i ∈ A then 0 else if i ∈ B then 1 else if ξ i then 3 else 2
  have hword : ∀ a b, (fun i => decodeBit (ρ i) (ys a i) (zs b i))
      = rectWord A B ξ (ey a) (ez b) := by
    intro a b
    funext i
    simp only [rectWord, decodeBit, ρ, ys, zs]
    by_cases hA : i ∈ A
    · simp [hA]
    · by_cases hB : i ∈ B
      · simp [hA, hB]
      · by_cases hx : ξ i <;> simp [hA, hB, hx]
  refine ⟨(ρ, ys, zs), ?_, ?_⟩
  · unfold encR
    rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    rintro ⟨a, b⟩ ⟨a', b'⟩ heq
    simp only at heq
    rw [hword, hword] at heq
    have hAeq : ey a = ey a' := by
      apply Subtype.ext
      funext ⟨i, hi⟩
      have := congrFun heq i
      simpa [rectWord, hi] using this
    have hBeq : ez b = ez b' := by
      apply Subtype.ext
      funext ⟨i, hi⟩
      have := congrFun heq i
      have hiA : i ∉ A := fun h => Finset.disjoint_left.1 hAB h hi
      simpa [rectWord, hi, hiA] using this
    rw [ey.injective hAeq, ez.injective hBeq]
  · intro w hw
    unfold encR at hw
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.1 hw
    simp only
    rw [hword]
    exact hS _ (hY's (ey a).2) _ (hZ's (ez b).2)

/-! ### lem:mark -/

theorem mark_proved : MarkStatement := by
  classical
  intro lam hlam0 hlam1 D hD
  have hDpos : (0 : ℝ) < D := lt_trans (by positivity) hD
  have hD1 : 1 ≤ D := by exact_mod_cast (show (1 : ℝ) ≤ D by
    have : (0 : ℝ) < D := hDpos
    rcases Nat.eq_zero_or_pos D with h | h
    · simp [h] at this
    · exact_mod_cast h)
  refine ⟨D ^ 2 + 1, fun n hn => ?_⟩
  set β := ⌊lam * n⌋₊ with hβ
  set T := D ^ 2 with hT
  have hn0 : n ≠ 0 := by omega
  -- the field
  obtain ⟨g, hg, hirr, hdeg⟩ := exists_irreducible_monic n hn0
  haveI : Fact (Irreducible g) := ⟨hirr⟩
  have hb := toK_bijective hg hdeg
  letI : Fintype (AdjoinRoot g) := Fintype.ofBijective (toK g) hb
  have hKcard : Fintype.card (AdjoinRoot g) = 2 ^ n := by
    rw [← Fintype.card_of_bijective hb]; simp
  -- parameters
  have hβn : β ≤ n := by
    have : (β : ℝ) ≤ n := (Nat.floor_le (by positivity)).trans (by nlinarith)
    exact_mod_cast this
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_pow _ _ hD1
  have hTK : T ≤ Fintype.card (AdjoinRoot g) := by
    rw [hKcard]
    have := Nat.lt_two_pow_self (n := n)
    omega
  -- key exponent inequality: 1 + 2n + 2nD + β < β D²
  have hexp : 1 + 2 * n + 2 * n * D + β < β * T := by
    have hβr : lam * n - 1 < β := by
      have := Nat.lt_floor_add_one (lam * n); push_cast at this ⊢; linarith
    have hlamD : 8 < lam * D := by rwa [div_lt_iff₀ hlam0, mul_comm] at hD
    have hnr : ((D : ℝ) ^ 2 + 1) ≤ n := by exact_mod_cast hn
    have hβnr : (β : ℝ) ≤ n := by exact_mod_cast hβn
    have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    have key : (1 + 2 * n + 2 * n * D + β : ℝ) < β * T := by
      rw [hT]; push_cast
      have h1 : (lam * n - 1) * (D : ℝ) ^ 2 ≤ β * (D : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hβr.le (by positivity)
      have h2 : 8 * D * n ≤ lam * n * (D : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hlamD.le (show (0 : ℝ) ≤ D * n by positivity)
        linarith
      nlinarith
    exact_mod_cast key
  -- averaging objects
  let K := AdjoinRoot g
  let G := goodSet g hg β
  have hG : G.card = 2 ^ (n - β) := card_goodSet hg hdeg β hβn
  let Mk : (Fin T → K) → Finset (Word n) := fun A =>
    (univ : Finset (Word n)).filter fun ξ => ev A (toK g ξ) ∈ G
  let Good := (univ : Finset (Fin T → K)).filter fun A => 2 ^ n * G.card ≤ 2 * (Mk A).card * 2 ^ n
  let Bad := (univ : Finset (Fin T → K)).filter fun A => HasRect {ξ : Word n | ev A (toK g ξ) ∈ G} D
  have hAcard : Fintype.card (Fin T → K) = (2 ^ n) ^ T := by
    rw [Fintype.card_fun, hKcard, Fintype.card_fin]
  -- reverse Markov: |G| |𝒜| ≤ 2 |K| |Good|, here |K| = 2^n
  have hgood : G.card * (2 ^ n) ^ T ≤ 2 * 2 ^ n * Good.card := by
    have hsum := sum_card_mark (F := K) hT1 hTK (fun ξ : Word n => toK g ξ) G
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hKcard] at hsum
    have hle : ∀ A ∈ (univ : Finset (Fin T → K)),
        2 * 2 ^ n * (Mk A).card ≤ 2 ^ n * G.card + (if A ∈ Good then 2 * 2 ^ n * 2 ^ n else 0) := by
      intro A _
      by_cases hA : A ∈ Good
      · rw [if_pos hA]
        have : (Mk A).card ≤ 2 ^ n := by
          calc (Mk A).card ≤ (univ : Finset (Word n)).card := card_filter_le _ _
            _ = 2 ^ n := by simp
        nlinarith
      · rw [if_neg hA]
        simp only [Good, mem_filter, mem_univ, true_and, not_le] at hA
        nlinarith
    have h1 := sum_le_sum hle
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, hAcard, sum_ite_mem, univ_inter,
      sum_const, smul_eq_mul, smul_eq_mul] at h1
    -- h1 : 2·2^n·∑|Mk| ≤ (2^n)^T·(2^n|G|) + |Good|·(2·2^n·2^n)
    have hS : ∑ A : Fin T → K, (Mk A).card = 2 ^ n * (G.card * (2 ^ n) ^ (T - 1)) := hsum
    rw [hS] at h1
    have hpowT : (2 ^ n) ^ T = 2 ^ n * (2 ^ n) ^ (T - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpowT] at h1 ⊢
    have hpos : 0 < 2 ^ n := by positivity
    nlinarith
  -- rectangles: Bad ⊆ ⋃_x {A : encR x ⊆ Mk A}, each of size |G|^T
  have hbad : Bad.card ≤ (4 ^ n * (2 ^ n) ^ D * (2 ^ n) ^ D) * G.card ^ T := by
    let X := (Fin n → Fin 4) × (Fin D → Word n) × (Fin D → Word n)
    let E : X → Finset (Fin T → K) := fun x =>
      if (encR x).card = T then (univ : Finset (Fin T → K)).filter
        (fun A => ∀ y ∈ (encR x).image (toK g), ev A y ∈ G) else ∅
    have hsub : Bad ⊆ (univ : Finset X).biUnion E := by
      intro A hA
      obtain ⟨x, hxc, hxS⟩ := hasRect_encR (mem_filter.1 hA).2
      refine mem_biUnion.2 ⟨x, mem_univ _, ?_⟩
      simp only [E, hxc, hT, if_true, mem_filter, mem_univ, true_and, mem_image]
      rintro y ⟨ξ, hξ, rfl⟩
      exact hxS ξ hξ
    have hE : ∀ x, (E x).card ≤ G.card ^ T := by
      intro x
      simp only [E]
      split_ifs with hx
      · have hPc : ((encR x).image (toK g)).card = T := by
          rw [card_image_of_injective _ hb.1, hx]
        have := card_ev_mem (T := T) ((encR x).image (toK g)) ((encR x).image (toK g)) hPc
          subset_rfl G
        rw [this, hPc, Nat.sub_self, pow_zero, mul_one]
      · simp
    calc Bad.card ≤ ((univ : Finset X).biUnion E).card := card_le_card hsub
      _ ≤ ∑ x : X, (E x).card := card_biUnion_le
      _ ≤ ∑ _x : X, G.card ^ T := sum_le_sum fun x _ => hE x
      _ = _ := by
          rw [sum_const, card_univ, smul_eq_mul]
          congr 1
          simp [X, Fintype.card_prod, Fintype.card_fun] <;> ring
  -- Bad is smaller than Good
  have hlt : Bad.card < Good.card := by
    -- 2·2^n·|Bad| < |G|·(2^n)^T
    have h1 : 2 * 2 ^ n * ((4 ^ n * (2 ^ n) ^ D * (2 ^ n) ^ D) * G.card ^ T)
        < G.card * (2 ^ n) ^ T := by
      rw [hG]
      have e1 : 2 * 2 ^ n * (4 ^ n * (2 ^ n) ^ D * (2 ^ n) ^ D * (2 ^ (n - β)) ^ T)
          = 2 ^ (1 + n + 2 * n + n * D + n * D + (n - β) * T) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        simp only [← pow_mul, ← pow_add, pow_one]
        ring_nf
      have e2 : 2 ^ (n - β) * (2 ^ n) ^ T = 2 ^ ((n - β) + n * T) := by
        rw [← pow_mul, ← pow_add]
      rw [e1, e2]
      apply Nat.pow_lt_pow_right (by norm_num)
      have : (n - β) * T + β * T = n * T := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hβn]
      nlinarith
    have h2 := Nat.mul_le_mul_left (2 * 2 ^ n) hbad
    have h3 : 2 * 2 ^ n * Bad.card < 2 * 2 ^ n * Good.card := by
      calc 2 * 2 ^ n * Bad.card ≤ _ := h2
        _ < _ := h1
        _ ≤ _ := hgood
    exact Nat.lt_of_mul_lt_mul_left h3
  obtain ⟨A, hAg, hAb⟩ : ∃ A ∈ Good, A ∉ Bad := by
    by_contra hcon
    push Not at hcon
    exact absurd (card_le_card fun A hA => hcon A hA) (not_le.2 hlt)
  -- read off the bits
  let eK := Equiv.ofBijective (fun ξ : Word n => toK g ξ) hb
  let ab : ℕ → Word n := fun i => if h : i < T then eK.symm (A ⟨i, h⟩) else fun _ => false
  have hab : ∀ i (h : i < D ^ 2), toK g (ab i) = A ⟨i, h⟩ := by
    intro i h
    simp only [ab]
    rw [dif_pos (show i < T from h)]
    exact eK.apply_symm_apply (A ⟨i, h⟩)
  have hmk : ∀ ξ, markPred n β D (coeffBits g) ab ξ ↔ ev A (toK g ξ) ∈ G :=
    fun ξ => markPred_iff hg hdeg β D A ab hab ξ
  refine ⟨coeffBits g, ab, ?_, ?_⟩
  · have hcard : (univ.filter (markPred n β D (coeffBits g) ab)).card = (Mk A).card := by
      apply card_bij (fun ξ _ => ξ)
      · intro ξ hξ
        simp only [Mk, mem_filter, mem_univ, true_and] at hξ ⊢
        exact (hmk ξ).1 hξ
      · intro a _ b _ h; exact h
      · intro ξ hξ
        refine ⟨ξ, ?_, rfl⟩
        simp only [Mk, mem_filter, mem_univ, true_and] at hξ ⊢
        exact (hmk ξ).2 hξ
    rw [hcard]
    have hA := (mem_filter.1 hAg).2
    rw [hG] at hA
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ n * 2 ^ (n - β) ≤ 2 * (Mk A).card * 2 ^ n := by exact_mod_cast hA
    have e : (2 : ℝ) ^ (β + 1) * 2 ^ (n - β) = 2 * 2 ^ n := by
      rw [← pow_add, show β + 1 + (n - β) = n + 1 by omega, pow_succ]; ring
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n, pow_pos (show (0 : ℝ) < 2 by norm_num) (n - β)]
  · intro hR
    apply hAb
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    obtain ⟨A', B', ξ, Y, Z, h1, h2, h3, h4, h5, h6⟩ := hR
    exact ⟨A', B', ξ, Y, Z, h1, h2, h3, h4, h5, fun y hy z hz => (hmk _).1 (h6 y hy z hz)⟩

end ReadB
