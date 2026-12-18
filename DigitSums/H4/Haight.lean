import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

/-!
# Haight's difference-basis construction (INT §2, first paragraph)

For every `d ≥ 1` there are `m` and `E ⊆ ZMod m` with `0 ∈ E`, `E - E = ZMod m` and
`10 d |dE| < m`.

Construction (graph sets, as in INT §2): for a map `f : G → G` put
`E_f = {f x} ∪ {f x + x}`; then `E_f - E_f = G` trivially, and every `d`-fold sum is a
"tuple sum" `∑_j (f x_j + β_j x_j)`. The *level* of a tuple is the number of distinct
arguments. Starting from the trivial group, at each step we pass from `H = ZMod m` to
`H × ZMod Q`, `Q` a product of distinct new primes `q_π > d`, one for each pattern
`π : H → Fin (d+1) × Fin (d+1)` (multiplicities `a`, `b` of each argument), and put
`f'(h, y) = (f h, c h * y)` with `c h ≡ -b_π(h)/a_π(h) (mod q_π)` (CRT).
A tuple sum of level `≤ l+1` either projects to a sum of level `≤ l` in `H`, or the
projection is injective on its arguments and then its `q_π`-coordinate vanishes for the
pattern `π` of the projected tuple. Hence the density of level-`≤ (l+1)` sums grows by at
most `∑ 1/q_π`, which we make `≤ 1/(20 d²)`. CRT (`ZMod.chineseRemainder`) keeps the
group cyclic. After `d` steps the density of `dE` is `≤ 1/(20 d)`.
-/

open Finset

namespace H4

namespace HaightAux

/-- the tuple sum `∑_j (f x_j + β_j x_j)`. -/
def tupSum {G : Type*} [AddCommGroup G] {n : ℕ} (f : G → G) (x : Fin n → G)
    (β : Fin n → Bool) : G :=
  ∑ j, (f (x j) + if β j then x j else 0)

/-- the level: number of distinct arguments. -/
def lev {G : Type*} [DecidableEq G] {n : ℕ} (x : Fin n → G) : ℕ := (univ.image x).card

/-- values of tuple sums of level `≤ l`. -/
def S {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (n l : ℕ) (f : G → G) :
    Finset G :=
  ((univ : Finset ((Fin n → G) × (Fin n → Bool))).filter (fun p => lev p.1 ≤ l)).image
    (fun p => tupSum f p.1 p.2)

lemma S_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ} (hn : 1 ≤ n)
    (f : G → G) : S n 0 f = ∅ := by
  rw [S, image_eq_empty, filter_eq_empty_iff]
  rintro ⟨x, β⟩ _
  simp only [lev, nonpos_iff_eq_zero, card_eq_zero, image_eq_empty]
  intro h
  have : (⟨0, hn⟩ : Fin n) ∈ (univ : Finset (Fin n)) := mem_univ _
  rw [h] at this
  simp at this

lemma S_transfer {G G' : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup G']
    [Fintype G'] [DecidableEq G'] (e : G ≃+ G') (f : G → G) (n l : ℕ) :
    (S n l (fun z => e (f (e.symm z)))).card ≤ (S n l f).card := by
  calc _ ≤ ((S n l f).image e).card := by
        apply card_le_card
        intro z hz
        simp only [S, mem_image, mem_filter, mem_univ, true_and] at hz ⊢
        obtain ⟨⟨x, β⟩, hlev, rfl⟩ := hz
        refine ⟨tupSum f (fun j => e.symm (x j)) β, ⟨(fun j => e.symm (x j), β), ?_, rfl⟩, ?_⟩
        · simp only [lev] at hlev ⊢
          rw [show (fun j => e.symm (x j)) = e.symm ∘ x from rfl, ← image_image,
            card_image_of_injective _ e.symm.injective]
          exact hlev
        · simp only [tupSum, map_sum, map_add]
          refine sum_congr rfl (fun j _ => ?_)
          split_ifs <;> simp
    _ ≤ _ := card_image_le

lemma nfold_subset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → G) :
    ∀ n : ℕ, ∀ s ∈ nfold (univ.image f ∪ univ.image (fun x => f x + x)) n,
      ∃ x : Fin n → G, ∃ β : Fin n → Bool, tupSum f x β = s
  | 0, s, hs => by
      simp only [nfold, mem_singleton] at hs
      exact ⟨Fin.elim0, Fin.elim0, by simp [tupSum, hs]⟩
  | n + 1, s, hs => by
      simp only [nfold] at hs
      obtain ⟨a, ha, u, hu, rfl⟩ := Finset.mem_add.1 hs
      obtain ⟨x, β, rfl⟩ := nfold_subset f n a ha
      rcases mem_union.1 hu with hu | hu
      · obtain ⟨v, -, rfl⟩ := mem_image.1 hu
        refine ⟨Fin.cons v x, Fin.cons false β, ?_⟩
        simp only [tupSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp [add_comm]
      · obtain ⟨v, -, rfl⟩ := mem_image.1 hu
        refine ⟨Fin.cons v x, Fin.cons true β, ?_⟩
        simp only [tupSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp [add_comm]

lemma nfold_subset_S {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (f : G → G)
    (n : ℕ) : nfold (univ.image f ∪ univ.image (fun x => f x + x)) n ⊆ S n n f := by
  intro s hs
  obtain ⟨x, β, rfl⟩ := nfold_subset f n s hs
  simp only [S, mem_image, mem_filter, mem_univ, true_and]
  refine ⟨(x, β), ?_, rfl⟩
  exact card_image_le.trans (by simp)

lemma key_sum {F : Type*} [Field F] {n : ℕ} {H : Type*} [DecidableEq H] (h : Fin n → H)
    (β : Fin n → Bool) (y : Fin n → F) (hy : ∀ i j, h i = h j → y i = y j)
    (hA : ∀ j, (((univ.filter fun i => h i = h j).card : ℕ) : F) ≠ 0) :
    ∑ j, ((-(((univ.filter fun i => h i = h j ∧ β i = true).card : ℕ) : F) *
      (((univ.filter fun i => h i = h j).card : ℕ) : F)⁻¹ + if β j then 1 else 0) * y j) = 0 := by
  set A : Fin n → F := fun j => (((univ.filter fun i => h i = h j).card : ℕ) : F) with hAdef
  have hAeq : ∀ i j, h i = h j → A i = A j := by
    intro i j hij; simp only [A, hij]
  have h1 : ∀ j, (((univ.filter fun i => h i = h j ∧ β i = true).card : ℕ) : F) * (A j)⁻¹ * y j
      = ∑ i, if h i = h j then (if β i then (A i)⁻¹ * y i else 0) else 0 := by
    intro j
    rw [natCast_card_filter, sum_mul, sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases hij : h i = h j
    · rw [← hAeq i j hij, ← hy i j hij]
      by_cases hb : β i <;> simp [hij, hb]
    · simp [hij]
  have h2 : ∀ i, (∑ j, if h i = h j then (if β i then (A i)⁻¹ * y i else 0) else 0)
      = if β i then y i else 0 := by
    intro i
    by_cases hb : β i
    · simp only [hb, if_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : (((univ.filter fun j => h i = h j).card : ℕ) : F) = A i := by
        simp only [A]
        congr 2
        ext k
        simp [eq_comm]
      rw [this, ← mul_assoc, mul_inv_cancel₀ (hA i), one_mul]
    · simp [hb]
  calc _ = ∑ j, ((if β j then y j else 0) -
        (((univ.filter fun i => h i = h j ∧ β i = true).card : ℕ) : F) * (A j)⁻¹ * y j) := by
        refine sum_congr rfl (fun j _ => ?_)
        by_cases hb : β j <;> simp [hb, A] <;> ring
    _ = 0 := by
        rw [sum_sub_distrib]
        simp_rw [h1]
        rw [sum_comm]
        simp_rw [h2]
        simp


lemma step_mem {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {n l Q : ℕ} [NeZero Q]
    (f : H → H) (c : H → ZMod Q) {ι : Type*} (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (hqn : ∀ i, n < q i) (hdvd : ∀ i, q i ∣ Q) (pat : (Fin n → H) → (Fin n → Bool) → ι)
    (hc : ∀ (h : Fin n → H) (β : Fin n → Bool) (j : Fin n),
      ZMod.castHom (hdvd (pat h β)) (ZMod (q (pat h β))) (c (h j)) =
        -(((univ.filter fun i => h i = h j ∧ β i = true).card : ℕ) : ZMod (q (pat h β))) *
          (((univ.filter fun i => h i = h j).card : ℕ) : ZMod (q (pat h β)))⁻¹)
    (z : H × ZMod Q) (hz : z ∈ S n (l + 1) (fun p : H × ZMod Q => (f p.1, c p.1 * p.2))) :
    z.1 ∈ S n l f ∨ ∃ i, ZMod.castHom (hdvd i) (ZMod (q i)) z.2 = 0 := by
  simp only [S, mem_image, mem_filter, mem_univ, true_and] at hz
  obtain ⟨⟨x, β⟩, hlev, rfl⟩ := hz
  set hx : Fin n → H := fun j => (x j).1 with hhx
  have hfst : (tupSum (fun p : H × ZMod Q => (f p.1, c p.1 * p.2)) x β).1 = tupSum f hx β := by
    simp only [tupSum, Prod.fst_sum]
    refine sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp [hx]
  have hsnd : (tupSum (fun p : H × ZMod Q => (f p.1, c p.1 * p.2)) x β).2
      = ∑ j, (c (hx j) * (x j).2 + if β j then (x j).2 else 0) := by
    simp only [tupSum, Prod.snd_sum]
    refine sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp [hx]
  have hle : lev hx ≤ lev x := by
    unfold lev
    rw [show hx = Prod.fst ∘ x from rfl, ← image_image]
    exact card_image_le
  by_cases hl : lev hx ≤ l
  · left
    rw [hfst]
    simp only [S, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨(hx, β), hl, rfl⟩
  · right
    have heq : ((univ.image x).image Prod.fst).card = (univ.image x).card := by
      have hlev' : lev x ≤ l + 1 := hlev
      have : lev hx = lev x := by omega
      unfold lev at this
      rwa [show hx = Prod.fst ∘ x from rfl, ← image_image] at this
    rw [card_image_iff] at heq
    have hinj : ∀ i j, hx i = hx j → x i = x j := fun i j hij =>
      heq (mem_image_of_mem x (mem_univ i)) (mem_image_of_mem x (mem_univ j)) hij
    refine ⟨pat hx β, ?_⟩
    haveI : Fact (q (pat hx β)).Prime := ⟨hq _⟩
    rw [hsnd, map_sum, ← key_sum hx β
      (fun j => ZMod.castHom (hdvd (pat hx β)) (ZMod (q (pat hx β))) (x j).2) ?_ ?_]
    · refine sum_congr rfl (fun j _ => ?_)
      rw [map_add, map_mul, hc hx β j]
      split_ifs <;> (try simp only [map_zero]) <;> ring
    · intro i j hij
      simp only [hinj i j hij]
    · intro j hz
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hpos : 0 < (univ.filter fun i => hx i = hx j).card :=
        card_pos.2 ⟨j, by simp⟩
      have hle' : (univ.filter fun i => hx i = hx j).card ≤ n :=
        (card_filter_le _ _).trans (by simp)
      have := Nat.le_of_dvd hpos hz
      have := hqn (pat hx β)
      omega

lemma ker_card {Q q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q) :
    ((univ : Finset (ZMod Q)).filter (fun y => ZMod.castHom h (ZMod q) y = 0)).card * q = Q := by
  let φ := (ZMod.castHom h (ZMod q)).toAddMonoidHom
  have hs : Function.Surjective φ := fun x => ⟨(x.val : ZMod Q), by simp [φ]⟩
  have h1 := φ.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top,
    Nat.card_zmod, Nat.card_zmod] at h1
  have h2 : Nat.card φ.ker =
      ((univ : Finset (ZMod Q)).filter (fun y => ZMod.castHom h (ZMod q) y = 0)).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun y => by simp [φ]))
  rw [← h2]
  exact h1

lemma step_card {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {n l Q : ℕ} [NeZero Q]
    (f : H → H) (c : H → ZMod Q) {ι : Type*} [Fintype ι] (q : ι → ℕ) (hq : ∀ i, (q i).Prime)
    (hqn : ∀ i, n < q i) (hdvd : ∀ i, q i ∣ Q) (pat : (Fin n → H) → (Fin n → Bool) → ι)
    (hc : ∀ (h : Fin n → H) (β : Fin n → Bool) (j : Fin n),
      ZMod.castHom (hdvd (pat h β)) (ZMod (q (pat h β))) (c (h j)) =
        -(((univ.filter fun i => h i = h j ∧ β i = true).card : ℕ) : ZMod (q (pat h β))) *
          (((univ.filter fun i => h i = h j).card : ℕ) : ZMod (q (pat h β)))⁻¹) :
    ((S n (l + 1) (fun p : H × ZMod Q => (f p.1, c p.1 * p.2))).card : ℝ) ≤
      (S n l f).card * Q + ∑ i, (Fintype.card H : ℝ) * (Q / q i) := by
  classical
  let K : ι → Finset (ZMod Q) := fun i =>
    (univ : Finset (ZMod Q)).filter (fun y => ZMod.castHom (hdvd i) (ZMod (q i)) y = 0)
  have hsub : S n (l + 1) (fun p : H × ZMod Q => (f p.1, c p.1 * p.2)) ⊆
      ((S n l f) ×ˢ (univ : Finset (ZMod Q))) ∪
        univ.biUnion (fun i => (univ : Finset H) ×ˢ K i) := by
    intro z hz
    rcases step_mem f c q hq hqn hdvd pat hc z hz with h | ⟨i, hi⟩
    · exact mem_union_left _ (mem_product.2 ⟨h, mem_univ _⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _,
        mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩⟩)
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  simp only [card_product, card_univ, ZMod.card] at h1
  have hK : ∀ i, ((K i).card : ℝ) = Q / q i := by
    intro i
    haveI : NeZero (q i) := ⟨(hq i).ne_zero⟩
    have := ker_card (hdvd i)
    have hq0 : (q i : ℝ) ≠ 0 := by exact_mod_cast (hq i).ne_zero
    rw [eq_div_iff hq0]
    exact_mod_cast this
  calc ((S n (l + 1) (fun p : H × ZMod Q => (f p.1, c p.1 * p.2))).card : ℝ)
      ≤ (((S n l f).card * Q + ∑ i, Fintype.card H * (K i).card : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = _ := by
        push_cast
        simp_rw [hK]

lemma exists_primes (ι : Type*) [Fintype ι] (N : ℕ) :
    ∃ q : ι → ℕ, Function.Injective q ∧ ∀ i, (q i).Prime ∧ N < q i := by
  have hinf : {p : ℕ | p.Prime ∧ N < p}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (max a N + 1)
    exact ⟨p, ⟨hp2, by omega⟩, by omega⟩
  let emb := hinf.natEmbedding
  let eqv := Fintype.equivFin ι
  refine ⟨fun i => (emb (eqv i)).1, ?_, fun i => (emb (eqv i)).2⟩
  intro i j h
  have := emb.injective (Subtype.ext h)
  exact eqv.injective (Fin.ext this)

lemma levels (n : ℕ) (hn : 1 ≤ n) : ∀ l : ℕ, ∃ m : ℕ, ∃ _ : NeZero m,
    ∃ f : ZMod m → ZMod m, f 0 = 0 ∧
      ((S n l f).card : ℝ) ≤ l / (20 * (n : ℝ) ^ 2) * m
  | 0 => ⟨1, inferInstance, fun _ => 0, rfl, by rw [S_zero hn]; simp⟩
  | l + 1 => by
    obtain ⟨m, hm, f, hf0, hbound⟩ := levels n hn l
    let ι := ZMod m → Fin (n + 1) × Fin (n + 1)
    let N := 20 * n ^ 2 * Fintype.card ι + m + n
    obtain ⟨q, hqinj, hq⟩ := exists_primes ι N
    have hqp : ∀ i, (q i).Prime := fun i => (hq i).1
    have hqn : ∀ i, n < q i := fun i => by have := (hq i).2; omega
    have hcop : Pairwise (Function.onFun Nat.Coprime q) := fun i j hij =>
      (Nat.coprime_primes (hqp i) (hqp j)).2 (hqinj.ne hij)
    let Q := ∏ i, q i
    haveI hQ : NeZero Q := ⟨Finset.prod_ne_zero_iff.2 (fun i _ => (hqp i).ne_zero)⟩
    have hdvd : ∀ i, q i ∣ Q := fun i => dvd_prod_of_mem q (mem_univ i)
    have hmQ : Nat.Coprime m Q := by
      apply Nat.Coprime.prod_right
      intro i _
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd (hqp i)]
      intro hdv
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hdv
      have := (hq i).2
      omega
    haveI hfact : ∀ i, Fact (q i).Prime := fun i => ⟨hqp i⟩
    let c : ZMod m → ZMod Q := fun h => (ZMod.prodEquivPi q hcop).symm
      (fun i => -(((i h).2 : ℕ) : ZMod (q i)) * (((i h).1 : ℕ) : ZMod (q i))⁻¹)
    let pat : (Fin n → ZMod m) → (Fin n → Bool) → ι := fun h β v =>
      (⟨(univ.filter fun i => h i = v).card,
          Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩,
        ⟨(univ.filter fun i => h i = v ∧ β i = true).card,
          Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩)
    have hc : ∀ (h : Fin n → ZMod m) (β : Fin n → Bool) (j : Fin n),
        ZMod.castHom (hdvd (pat h β)) (ZMod (q (pat h β))) (c (h j)) =
          -(((univ.filter fun i => h i = h j ∧ β i = true).card : ℕ) : ZMod (q (pat h β))) *
            (((univ.filter fun i => h i = h j).card : ℕ) : ZMod (q (pat h β)))⁻¹ := by
      intro h β j
      rw [← ZMod.prodEquivPi_apply q hcop]
      simp only [c, RingEquiv.apply_symm_apply]
      rfl
    have hcard := step_card f c q hqp hqn hdvd pat hc (l := l)
    let f' : ZMod m × ZMod Q → ZMod m × ZMod Q := fun p => (f p.1, c p.1 * p.2)
    let e : ZMod m × ZMod Q ≃+ ZMod (m * Q) := (ZMod.chineseRemainder hmQ).symm.toAddEquiv
    have hmQ0 : NeZero (m * Q) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne Q)⟩
    refine ⟨m * Q, hmQ0, fun z => e (f' (e.symm z)), ?_, ?_⟩
    · simp [f', hf0]
    · have htr := S_transfer e f' n (l + 1)
      have hN : (0 : ℝ) < N := by positivity
      have hsum : ∑ i, (Fintype.card (ZMod m) : ℝ) * ((Q : ℝ) / q i)
          ≤ Fintype.card ι * ((m : ℝ) * Q / N) := by
        rw [show (Fintype.card ι : ℝ) * ((m : ℝ) * Q / N) = ∑ _i : ι, ((m : ℝ) * Q / N) by
          rw [sum_const, card_univ, nsmul_eq_mul]]
        apply sum_le_sum
        intro i _
        rw [ZMod.card, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left (by positivity) hN
        exact_mod_cast (hq i).2.le
      have hNle : (20 * (n : ℝ) ^ 2 * Fintype.card ι) ≤ N := by
        have : 20 * n ^ 2 * Fintype.card ι ≤ N :=
          le_trans (Nat.le_add_right _ m) (Nat.le_add_right _ n)
        exact_mod_cast this
      have hn0 : (0 : ℝ) < 20 * (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      have hfin : (Fintype.card ι : ℝ) * ((m : ℝ) * Q / N) ≤ 1 / (20 * (n : ℝ) ^ 2) * (m * Q) := by
        rw [div_mul_eq_mul_div, one_mul, mul_div_assoc', div_le_div_iff₀ hN hn0]
        have : (0 : ℝ) ≤ m * Q := by positivity
        nlinarith
      calc ((S n (l + 1) fun z => e (f' (e.symm z))).card : ℝ)
          ≤ (S n (l + 1) f').card := by exact_mod_cast htr
        _ ≤ (S n l f).card * Q + ∑ i, (Fintype.card (ZMod m) : ℝ) * (Q / q i) := hcard
        _ ≤ (l / (20 * (n : ℝ) ^ 2) * m) * Q + 1 / (20 * (n : ℝ) ^ 2) * (m * Q) := by
          gcongr
          exact hsum.trans hfin
        _ = ((l + 1 : ℕ) : ℝ) / (20 * (n : ℝ) ^ 2) * ((m * Q : ℕ) : ℝ) := by
          push_cast
          ring

end HaightAux

open HaightAux in
theorem haight (d : ℕ) (hd : 1 ≤ d) :
    ∃ m : ℕ, ∃ _ : NeZero m, ∃ E : Finset (ZMod m), (0 : ZMod m) ∈ E ∧
      (∀ t : ZMod m, ∃ x ∈ E, ∃ y ∈ E, x - y = t) ∧ 10 * d * (nfold E d).card < m := by
  obtain ⟨m, hm, f, hf0, hbound⟩ := levels d hd d
  refine ⟨m, hm, univ.image f ∪ univ.image (fun x => f x + x), ?_, ?_, ?_⟩
  · exact mem_union_left _ (mem_image.2 ⟨0, mem_univ _, hf0⟩)
  · intro t
    exact ⟨f t + t, mem_union_right _ (mem_image.2 ⟨t, mem_univ _, rfl⟩), f t,
      mem_union_left _ (mem_image.2 ⟨t, mem_univ _, rfl⟩), by abel⟩
  · have hsub := card_le_card (nfold_subset_S f d)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have key : ((10 * d * (nfold (univ.image f ∪ univ.image (fun x => f x + x)) d).card : ℕ) : ℝ)
        < m := by
      push_cast
      have h1 : ((nfold (univ.image f ∪ univ.image (fun x => f x + x)) d).card : ℝ)
          ≤ d / (20 * (d : ℝ) ^ 2) * m := le_trans (by exact_mod_cast hsub) hbound
      have h2 : (d : ℝ) / (20 * (d : ℝ) ^ 2) = 1 / (20 * d) := by field_simp
      rw [h2] at h1
      calc (10 : ℝ) * d * _ ≤ 10 * d * (1 / (20 * d) * m) := by gcongr
        _ = m / 2 := by field_simp; ring
        _ < m := by linarith
    exact_mod_cast key

theorem haight_nat (d : ℕ) (hd : 1 ≤ d) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ E : Finset ℕ, (∀ x ∈ E, x < m) ∧ 0 ∈ E ∧
      (∀ t : ℤ, ∃ x ∈ E, ∃ y ∈ E, (x : ℤ) - y ≡ t [ZMOD m]) ∧
      10 * d * ((nfold E d).image (· % m)).card < m := by
  obtain ⟨m, hm, E, h0, hdiff, hcard⟩ := haight d hd
  refine ⟨m, Nat.one_le_iff_ne_zero.2 (NeZero.ne m), E.image ZMod.val, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_image.1 hx
    exact ZMod.val_lt y
  · exact mem_image.2 ⟨0, h0, ZMod.val_zero⟩
  · intro t
    obtain ⟨x, hx, y, hy, hxy⟩ := hdiff (t : ZMod m)
    refine ⟨x.val, mem_image_of_mem _ hx, y.val, mem_image_of_mem _ hy, ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp [ZMod.natCast_val, hxy]
  · have hmem : ∀ k, ∀ s ∈ nfold (E.image ZMod.val) k, (s : ZMod m) ∈ nfold E k := by
      intro k
      induction k with
      | zero => intro s hs; simp only [nfold, mem_singleton] at hs ⊢; simp [hs]
      | succ k ih =>
        intro s hs
        simp only [nfold] at hs ⊢
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hs
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hb
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        exact Finset.add_mem_add (ih a ha) hu
    have hsub : (nfold (E.image ZMod.val) d).image (· % m) ⊆ (nfold E d).image ZMod.val := by
      intro s hs
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
      exact mem_image.2 ⟨(a : ZMod m), hmem d a ha, ZMod.val_natCast m a⟩
    calc 10 * d * ((nfold (E.image ZMod.val) d).image (· % m)).card
        ≤ 10 * d * (nfold E d).card :=
          Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)
      _ < m := hcard


end H4
