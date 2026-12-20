/-
  ReadB/MainBound.lean — paper §9, proof of thm:main at one input length (the counting).
-/
import ReadB.MainCore

open Polynomial Finset

namespace ReadB

open Classical in
theorem core_bound {N ℓ n D β : ℕ} (gb : Word n) (ab : ℕ → Word n) {ε C : ℝ}
    (hℓ : ℓ = Nat.clog 2 (N + 1)) (hn : n = (N - 2 * ℓ) / (2 * (D ^ 2 + 1)))
    (hD2 : 2 ≤ D) (hDℓ : D < 2 ^ ℓ) (hβℓ : β < 2 ^ ℓ) (hN : 2 * ℓ ≤ N) (hn1 : 1 ≤ n)
    (hβ1 : 1 ≤ β) (hβn : β ≤ n)
    (hmark1 : (2 : ℝ) ^ n / 2 ^ (β + 1)
      ≤ ((univ : Finset (Word n)).filter (markPred n β D gb ab)).card)
    (hmark2 : ¬ HasRect {ξ | markPred n β D gb ab ξ} D)
    (hdens : ∀ f : Word n → Prop, ¬ HasRect {x | f x} D → ∀ B' : BP n,
      (∀ x, B'.Accepts x → f x) → (B'.size : ℝ) ≤ Real.exp (ε * n) →
      (((univ : Finset (Word n)).filter
          (fun x => ∃ w, B'.AcceptingPath x w ∧ (cost w : ℝ) ≤ 3 * C * n)).card : ℝ)
        < 2 ^ n * Real.exp (-(ε * n)))
    (B : BP N) (hacc : ∀ x : Word N, B.Accepts x ↔ InP (List.ofFn x))
    (hshort : ∀ x : Word N, InP (List.ofFn x) → ∃ w, B.AcceptingPath x w ∧ (cost w : ℝ) ≤ C * N)
    (hsize : (B.size : ℝ) ≤ Real.exp (ε * n)) (hN3 : (N : ℝ) ≤ 3 * (D ^ 2 + 1) * n)
    (hC : 0 ≤ C) :
    (1 : ℝ) / 2 ^ (β + 1) < (D ^ 2 + 1) * Real.exp (-(ε * n)) := by
  classical
  have hs1 : 0 < D ^ 2 + 1 := by positivity
  let p0 : Fin (D ^ 2 + 1) := ⟨0, hs1⟩
  let M := (univ : Finset (Word n)).filter (markPred n β D gb ab)
  let Q : (Fin (D ^ 2 + 1) → Word n) → Prop := fun bb =>
    markPred n β D gb ab (bxor (blk bb) (D ^ 2 + 1))
  let Y := (univ : Finset (Fin (D ^ 2 + 1) → Word n)).filter Q
  let σ : (Fin (D ^ 2 + 1) → Word n) → Fin (D ^ 2 + 1) → Subst N n := fun bb p =>
    blockSubst (N := N) (ℓ := ℓ) (β := β) gb ab bb p
  let Zp : Fin (D ^ 2 + 1) → (Fin (D ^ 2 + 1) → Word n) → Prop := fun p bb =>
    ∃ w', (B.restrict (σ bb p)).AcceptingPath (bb p) w' ∧ (cost w' : ℝ) ≤ 3 * C * n
  let Z : Fin (D ^ 2 + 1) → Finset (Fin (D ^ 2 + 1) → Word n) := fun p => univ.filter (Zp p)
  have hcardR : (Fintype.card (Fin (D ^ 2 + 1) → Word n) : ℝ) = ((2 : ℝ) ^ n) ^ (D ^ 2 + 1) := by
    simp [Fintype.card_fun]
  -- the translate: replacing block p by y xors y into a fixed word
  have hxor : ∀ (r : Fin (D ^ 2 + 1) → Word n) (p : Fin (D ^ 2 + 1)), ∃ c : Word n,
      ∀ y, bxor (blk (Function.update r p y)) (D ^ 2 + 1) = wxor y c := by
    intro r p
    refine ⟨bxor (fun q => if q = (p : ℕ) then (fun _ => false) else blk r q) (D ^ 2 + 1), ?_⟩
    intro y
    funext j
    rw [blk_update]
    exact bxor_update (blk r) p y (D ^ 2 + 1) p.2 j
  -- Claim 1: |M| (2^n)^s ≤ |Y| 2^n
  have claim1 : (M.card : ℝ) * ((2 : ℝ) ^ n) ^ (D ^ 2 + 1) ≤ (Y.card : ℝ) * 2 ^ n := by
    rw [card_mul_eq_sum_update p0 Q]
    rw [← hcardR, ← card_univ, mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r _
    obtain ⟨c, hc⟩ := hxor r p0
    have : M.card ≤ ((univ : Finset (Word n)).filter fun y => Q (Function.update r p0 y)).card := by
      apply card_le_card_of_injOn (fun ξ => wxor ξ c)
      · intro ξ hξ
        simp only [M, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hξ
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Q, hc, wxor_wxor]
        exact hξ
      · intro ξ _ ξ' _ h
        have := congrArg (fun z => wxor z c) h
        simpa [wxor_wxor] using this
    exact_mod_cast this
  -- Claim 2: Y ⊆ ⋃_p Z_p
  have claim2 : Y ⊆ univ.biUnion Z := by
    intro bb hbb
    have hQ : Q bb := (mem_filter.1 hbb).2
    have hin : InP (List.ofFn (emb N ℓ n D β gb ab bb)) :=
      (InP_tmpl gb ab (blk bb) hℓ hn hD2 hDℓ hβℓ hN hn1 hβ1 hβn).2 hQ
    obtain ⟨w, hw, hcw⟩ := hshort _ hin
    let cnt : Fin (D ^ 2 + 1) → ℕ := fun p =>
      (lits w).countP (fun l => decide (InBlk ℓ n D p l.var))
    have hsum : ∑ p, cnt p ≤ cost w :=
      sum_countP_blocks_le (fun (p : Fin (D ^ 2 + 1)) (l : Lit N) => InBlk ℓ n D p l.var)
        (fun l p q hp hq => Fin.ext (inBlk_unique hp hq)) (lits w)
    obtain ⟨p, hp⟩ : ∃ p, (cnt p : ℝ) ≤ 3 * C * n := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ _p : Fin (D ^ 2 + 1), 3 * C * (n : ℝ) < ∑ p, (cnt p : ℝ) :=
        sum_lt_sum_of_nonempty univ_nonempty fun p _ => hcon p
      have h2 : (∑ p, (cnt p : ℝ)) ≤ cost w := by exact_mod_cast hsum
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      push_cast at h1
      have h3 : C * (N : ℝ) ≤ C * (3 * (D ^ 2 + 1) * n) := mul_le_mul_of_nonneg_left hN3 hC
      nlinarith
    have happ : (σ bb p).apply (bb p) = emb N ℓ n D β gb ab bb := by
      simp only [σ]; rw [blockSubst_apply, Function.update_eq_self]
    rw [← happ] at hw
    obtain ⟨w', hw', hcw'⟩ := BP.restrict_path hw
    refine mem_biUnion.2 ⟨p, mem_univ _, mem_filter.2 ⟨mem_univ _, w', hw', ?_⟩⟩
    have : (lits w).countP (fun l => ((σ bb p) l.var).isLeft) = cnt p := by
      apply List.countP_congr
      intro l _
      simp only [σ, blockSubst_isLeft]
    rw [this] at hcw'
    calc (cost w' : ℝ) ≤ cnt p := by exact_mod_cast hcw'
      _ ≤ _ := hp
  -- Claim 3: |Z_p| 2^n < (2^n)^s 2^n e^{-εn}
  have claim3 : ∀ p, ((Z p).card : ℝ) * 2 ^ n
      < ((2 : ℝ) ^ n) ^ (D ^ 2 + 1) * (2 ^ n * Real.exp (-(ε * n))) := by
    intro p
    rw [card_mul_eq_sum_update p (Zp p)]
    rw [← hcardR, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro r _
    obtain ⟨c, hc⟩ := hxor r p
    have hset : ((univ : Finset (Word n)).filter fun y => Zp p (Function.update r p y))
        = (univ : Finset (Word n)).filter
            (fun y => ∃ w, (B.restrict (σ r p)).AcceptingPath y w ∧ (cost w : ℝ) ≤ 3 * C * n) := by
      apply filter_congr
      intro y _
      simp only [Zp, σ, Function.update_self]
      rw [blockSubst_update gb ab r p y]
    rw [hset]
    apply hdens (fun y => markPred n β D gb ab (wxor y c))
    · intro hR
      exact hmark2 (HasRect.of_wxor c hR)
    · intro y hy
      have h1 := BP.restrict_accepts hy
      simp only [σ] at h1
      rw [blockSubst_apply] at h1
      have h2 := (hacc _).1 h1
      have h3 := (InP_tmpl gb ab (blk (Function.update r p y)) hℓ hn hD2 hDℓ hβℓ hN hn1 hβ1
        hβn).1 h2
      rwa [hc] at h3
    · calc ((B.restrict (σ r p)).size : ℝ) ≤ B.size := by exact_mod_cast BP.restrict_size_le _ _
        _ ≤ _ := hsize
  -- combine
  have hY : (Y.card : ℝ) * 2 ^ n
      < (D ^ 2 + 1) * (((2 : ℝ) ^ n) ^ (D ^ 2 + 1) * (2 ^ n * Real.exp (-(ε * n)))) := by
    have h1 : (Y.card : ℝ) ≤ ∑ p, ((Z p).card : ℝ) := by
      exact_mod_cast (card_le_card claim2).trans card_biUnion_le
    have h2 : ∑ p, ((Z p).card : ℝ) * 2 ^ n
        < ∑ _p : Fin (D ^ 2 + 1), ((2 : ℝ) ^ n) ^ (D ^ 2 + 1) * (2 ^ n * Real.exp (-(ε * n))) :=
      sum_lt_sum_of_nonempty univ_nonempty fun p _ => claim3 p
    rw [← sum_mul] at h2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (D ^ 2 + 1) := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hM : (M.card : ℝ) < (D ^ 2 + 1) * (2 ^ n * Real.exp (-(ε * n))) := by
    have := claim1.trans_lt hY
    have e : (D ^ 2 + 1 : ℝ) * (((2 : ℝ) ^ n) ^ (D ^ 2 + 1) * (2 ^ n * Real.exp (-(ε * n))))
        = ((D ^ 2 + 1) * (2 ^ n * Real.exp (-(ε * n)))) * ((2 : ℝ) ^ n) ^ (D ^ 2 + 1) := by ring
    rw [e] at this
    exact lt_of_mul_lt_mul_right this hpos.le
  have := hmark1.trans_lt hM
  rw [div_lt_iff₀ (by positivity)] at this
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

end ReadB
