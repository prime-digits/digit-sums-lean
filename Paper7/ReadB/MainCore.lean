/-
  ReadB/MainCore.lean — paper §9, proof of thm:main: the counting argument at one input length.
  Blocks `bb : Fin s → Word n`; for each block `p` the program is restricted to block `p` with
  the other blocks fixed; the density theorem bounds each restriction; averaging over the
  other blocks and summing over `p` contradicts the density of yes-instances.
-/
import ReadB.Language

open Polynomial Finset

namespace ReadB

section Core

variable {N ℓ n D β : ℕ} (gb : Word n) (ab : ℕ → Word n)

/-- Blocks as a function on `ℕ` (zero beyond `s`). -/
def blk {s : ℕ} (bb : Fin s → Word n) : ℕ → Word n :=
  fun q => if h : q < s then bb ⟨q, h⟩ else fun _ => false

/-- The template input with blocks `bb`. -/
def emb (N ℓ n D β : ℕ) (gb : Word n) (ab : ℕ → Word n) (bb : Fin (D ^ 2 + 1) → Word n) :
    Word N :=
  tmpl N ℓ n D β gb ab (blk bb)

/-- Start of the block region. -/
def base (ℓ n D : ℕ) : ℕ := 2 * ℓ + n + D ^ 2 * n

/-- Variable `v` lies in block `p`. -/
def InBlk (ℓ n D : ℕ) (p : ℕ) (v : ℕ) : Prop := base ℓ n D + p * n ≤ v ∧ v < base ℓ n D + p * n + n

instance (ℓ n D p v : ℕ) : Decidable (InBlk ℓ n D p v) := by unfold InBlk; infer_instance

theorem inBlk_unique {ℓ n D p q v : ℕ} (hp : InBlk ℓ n D p v) (hq : InBlk ℓ n D q v) : p = q := by
  unfold InBlk at hp hq
  have h1 := div_mod_block (n := n) (i := p) (j := v - base ℓ n D - p * n) (by omega)
  have h2 := div_mod_block (n := n) (i := q) (j := v - base ℓ n D - q * n) (by omega)
  have e1 : p * n + (v - base ℓ n D - p * n) = v - base ℓ n D := by omega
  have e2 : q * n + (v - base ℓ n D - q * n) = v - base ℓ n D := by omega
  rw [e1] at h1; rw [e2] at h2
  rw [← h1.1, ← h2.1]

theorem blk_update {s : ℕ} (bb : Fin s → Word n) (p : Fin s) (y : Word n) :
    blk (Function.update bb p y) = fun q => if q = (p : ℕ) then y else blk bb q := by
  funext q
  unfold blk
  by_cases hq : q = (p : ℕ)
  · subst hq; simp
  · rw [if_neg hq]
    split_ifs with h
    · rw [Function.update_of_ne]; intro e; apply hq; rw [← e]
    · rfl

/-- Reading a variable of block `p` of the template. -/
theorem emb_on (bb : Fin (D ^ 2 + 1) → Word n) (p : Fin (D ^ 2 + 1)) (y : Word n) (v : Fin N)
    (hv : InBlk ℓ n D p v) :
    emb N ℓ n D β gb ab (Function.update bb p y) v
      = y ⟨v - base ℓ n D - p * n, by unfold InBlk at hv; omega⟩ := by
  unfold InBlk base at hv
  have hp := p.2
  have hpm : ((p : ℕ) + 1) * n ≤ (D ^ 2 + 1) * n := Nat.mul_le_mul_right _ hp
  unfold emb tmpl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by nlinarith),
    if_pos (by nlinarith)]
  have hj : (v : ℕ) - base ℓ n D - p * n < n := by unfold base; omega
  have e : (v : ℕ) - 2 * ℓ - n - D ^ 2 * n = p * n + ((v : ℕ) - base ℓ n D - p * n) := by
    unfold base; omega
  rw [e, (div_mod_block hj).1, (div_mod_block hj).2]
  simp [ext, blk, hj, show (p : ℕ) ≤ D ^ 2 by omega]

/-- Variables outside block `p` do not see block `p`. -/
theorem emb_off (bb : Fin (D ^ 2 + 1) → Word n) (p : Fin (D ^ 2 + 1)) (y : Word n) (v : Fin N)
    (hv : ¬ InBlk ℓ n D p v) :
    emb N ℓ n D β gb ab (Function.update bb p y) v = emb N ℓ n D β gb ab bb v := by
  unfold emb tmpl
  rw [blk_update]
  split_ifs with h1 h2 h3 h4 h5 <;> try rfl
  -- block region: the block read is not `p`
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h5 h4; omega
    · exact h
  set q := ((v : ℕ) - 2 * ℓ - n - D ^ 2 * n) / n with hqdef
  have hq : q ≠ (p : ℕ) := by
    intro hqp
    apply hv
    unfold InBlk base
    have h1' := Nat.div_mul_le_self ((v : ℕ) - 2 * ℓ - n - D ^ 2 * n) n
    have h2' := Nat.lt_div_mul_add (a := (v : ℕ) - 2 * ℓ - n - D ^ 2 * n) hn
    rw [← hqdef, hqp] at h1' h2'
    constructor <;> omega
  simp [hq]

/-- The substitution restricting to block `p`, the other variables fixed as in `emb bb`. -/
def blockSubst (bb : Fin (D ^ 2 + 1) → Word n) (p : Fin (D ^ 2 + 1)) : Subst N n := fun v =>
  if h : InBlk ℓ n D p v then .inl ⟨v - base ℓ n D - p * n, by unfold InBlk at h; omega⟩
  else .inr (emb N ℓ n D β gb ab bb v)

theorem blockSubst_apply (bb : Fin (D ^ 2 + 1) → Word n) (p : Fin (D ^ 2 + 1)) (y : Word n) :
    (blockSubst (N := N) (ℓ := ℓ) (β := β) gb ab bb p).apply y
      = emb N ℓ n D β gb ab (Function.update bb p y) := by
  funext v
  unfold Subst.apply blockSubst
  by_cases hv : InBlk ℓ n D p v
  · rw [dif_pos hv, emb_on gb ab bb p y v hv]
  · rw [dif_neg hv, emb_off gb ab bb p y v hv]

theorem blockSubst_update (bb : Fin (D ^ 2 + 1) → Word n) (p : Fin (D ^ 2 + 1)) (y : Word n) :
    blockSubst (N := N) (ℓ := ℓ) (β := β) gb ab (Function.update bb p y) p
      = blockSubst (N := N) (ℓ := ℓ) (β := β) gb ab bb p := by
  funext v
  unfold blockSubst
  by_cases hv : InBlk ℓ n D p v
  · rw [dif_pos hv, dif_pos hv]
  · rw [dif_neg hv, dif_neg hv, emb_off gb ab bb p y v hv]

theorem blockSubst_isLeft (bb : Fin (D ^ 2 + 1) → Word n) (p : Fin (D ^ 2 + 1)) (v : Fin N) :
    ((blockSubst (N := N) (ℓ := ℓ) (β := β) gb ab bb p) v).isLeft = decide (InBlk ℓ n D p v) := by
  unfold blockSubst
  by_cases hv : InBlk ℓ n D p v <;> simp [hv]

end Core

/-- Disjoint tests: summed over blocks, the numbers of tests of each block are at most the
total number of tests. -/
theorem sum_countP_blocks_le {α : Type*} {s : ℕ} (P : Fin s → α → Prop) [∀ p a, Decidable (P p a)]
    (hdis : ∀ a p q, P p a → P q a → p = q) (L : List α) :
    ∑ p : Fin s, L.countP (fun a => decide (P p a)) ≤ L.length := by
  classical
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.countP_cons, List.length_cons, sum_add_distrib]
    have : ∑ p : Fin s, (if decide (P p a) = true then 1 else 0) ≤ 1 := by
      rw [← card_filter]
      apply card_le_one.2
      intro p hp q hq
      simp only [mem_filter, decide_eq_true_eq] at hp hq
      exact hdis a p q hp.2 hq.2
    omega

/-- Double counting over one block: `2^n |Q| = ∑_r #{y : Q(update r p y)}`. -/
theorem card_mul_eq_sum_update {n s : ℕ} (p : Fin s) (Q : (Fin s → Word n) → Prop)
    [DecidablePred Q] :
    ((univ.filter Q).card : ℝ) * 2 ^ n
      = ∑ r : Fin s → Word n, ((univ.filter fun y : Word n => Q (Function.update r p y)).card : ℝ) := by
  classical
  let e : (Fin s → Word n) × Word n ≃ (Fin s → Word n) × Word n :=
    { toFun := fun x => (Function.update x.1 p x.2, x.1 p)
      invFun := fun x => (Function.update x.1 p x.2, x.1 p)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h1 : ∑ r : Fin s → Word n, ((univ.filter fun y : Word n => Q (Function.update r p y)).card : ℝ)
      = ∑ x : (Fin s → Word n) × Word n, if Q (Function.update x.1 p x.2) then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro r _
    rw [natCast_card_filter]
  have h2 : ∑ x : (Fin s → Word n) × Word n, (if Q (Function.update x.1 p x.2) then (1 : ℝ) else 0)
      = ∑ x : (Fin s → Word n) × Word n, if Q x.1 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ (fun x => rfl)
  rw [h1, h2, Fintype.sum_prod_type]
  rw [natCast_card_filter, sum_mul]
  apply sum_congr rfl; intro r _
  by_cases hQ : Q r <;> simp [hQ, Fintype.card_fun]

end ReadB
