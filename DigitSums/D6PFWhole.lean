/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L028 Target 2 (Paper D6 `long_progressions.tex`, §3.2 `lem:P` and §4.4 `lem:F`):
upgrades the elementary building blocks of `D6Phase1`, `PaperIVDigits`, and `D6Section36` into the
whole statements of:
- **Lemma `lem:P` (§3.2)** (`lem_P_piece`, `lem_P_box`, `lem_P_boxCirc`):
  small-denominator Fourier bound `|Ê(θ)| ≤ 2 exp(-K p₀ / 26) + t · 2^{3 - L/8}` on both `B` and `B°`.
- **Lemma `lem:F` (§4.4)** (`lem_F_piece`, `lem_F_cF_lower`):
  characteristic-function decay `|E_P e(γ · S)| ≤ exp(-c_F L dist(γ, ℤ^m)²)` on a piece `P`
  and the parameter lower bound `c_F ≥ c(C₀, t, m) W^{-4t} / log W`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D6Phase1
import DigitSums.D6Section36

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D6PFWhole

open Finset Real DigitSums DigitSums.D6Phase1 DigitSums.D6Section36

/-! ## Section 1: Existence of non-orthogonal vectors `v₀` and disjoint bit-block factorization -/

/-- Existence of `v₀ ∈ {0, …, m}^t` not orthogonal to any nonzero `c_j` (pigeonhole over `{0,…,m}^t`). -/
theorem exists_v0 {t m : ℕ} (ht : 1 ≤ t) (c : Fin m → Fin t → ℤ) (hc : ∀ j, c j ≠ 0) :
    ∃ v₀ : Fin t → ℕ, (∀ e, v₀ e ≤ m) ∧ (∀ j, dotZ (c j) v₀ ≠ 0) := by
  set U : Finset (Fin t → ℕ) := Fintype.piFinset fun _ : Fin t => Finset.range (m + 1)
  have hU_card : U.card = (m + 1) ^ t := by
    simp [U, Fintype.card_piFinset]
  have hzero_le : ∀ j : Fin m, (U.filter (fun v => dotZ (c j) v = 0)).card ≤ (m + 1) ^ (t - 1) := by
    intro j
    have hne : ∃ e₀ : Fin t, c j e₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hc j (funext h)
    obtain ⟨e₀, he₀⟩ := hne
    set S_j := U.filter (fun v => dotZ (c j) v = 0)
    set T_j : Finset ({e : Fin t // e ≠ e₀} → ℕ) :=
      Fintype.piFinset fun _ => Finset.range (m + 1)
    have hinj : Set.InjOn (fun (v : Fin t → ℕ) (e : {e : Fin t // e ≠ e₀}) => v e.1) (S_j : Set (Fin t → ℕ)) := by
      intro v₁ hv₁ v₂ hv₂ hEq
      have hv₁' := (Finset.mem_filter.1 hv₁).2
      have hv₂' := (Finset.mem_filter.1 hv₂).2
      have hother : ∀ e : Fin t, e ≠ e₀ → v₁ e = v₂ e := fun e he => congrFun hEq ⟨e, he⟩
      funext e
      by_cases he : e = e₀
      · subst e
        have h1 : dotZ (c j) v₁ = c j e₀ * (v₁ e₀ : ℤ) +
            ∑ e' ∈ Finset.univ.erase e₀, c j e' * (v₁ e' : ℤ) := by
          unfold dotZ; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
        have h2 : dotZ (c j) v₂ = c j e₀ * (v₂ e₀ : ℤ) +
            ∑ e' ∈ Finset.univ.erase e₀, c j e' * (v₂ e' : ℤ) := by
          unfold dotZ; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
        have hsum_eq : ∑ e' ∈ Finset.univ.erase e₀, c j e' * (v₁ e' : ℤ) =
            ∑ e' ∈ Finset.univ.erase e₀, c j e' * (v₂ e' : ℤ) := by
          refine Finset.sum_congr rfl fun e' he' => ?_
          rw [hother e' (Finset.ne_of_mem_erase he')]
        have hmul : c j e₀ * (v₁ e₀ : ℤ) = c j e₀ * (v₂ e₀ : ℤ) := by linarith
        have hcast : (v₁ e₀ : ℤ) = (v₂ e₀ : ℤ) := mul_left_cancel₀ he₀ hmul
        exact_mod_cast hcast
      · exact hother e he
    have hmaps : Set.MapsTo (fun (v : Fin t → ℕ) (e : {e : Fin t // e ≠ e₀}) => v e.1)
        (S_j : Set (Fin t → ℕ)) (T_j : Set ({e : Fin t // e ≠ e₀} → ℕ)) := by
      intro v hv
      have hvU : v ∈ U := (Finset.mem_filter.1 hv).1
      rw [Fintype.mem_piFinset] at hvU
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro e; exact hvU e.1
    have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
    have hT_card : T_j.card = (m + 1) ^ (t - 1) := by
      simp only [T_j, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
      have hcsub : Fintype.card {e : Fin t // e ≠ e₀} = t - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcsub]
    exact hcard.trans hT_card.le
  set Bad := Finset.univ.biUnion fun j : Fin m => U.filter (fun v => dotZ (c j) v = 0)
  have hBad_lt : Bad.card < U.card := by
    have h1 : Bad.card ≤ ∑ j : Fin m, (U.filter (fun v => dotZ (c j) v = 0)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ j : Fin m, (U.filter (fun v => dotZ (c j) v = 0)).card ≤ m * (m + 1) ^ (t - 1) := by
      calc ∑ j : Fin m, (U.filter (fun v => dotZ (c j) v = 0)).card
          ≤ ∑ _j : Fin m, (m + 1) ^ (t - 1) := Finset.sum_le_sum fun j _ => hzero_le j
        _ = m * (m + 1) ^ (t - 1) := by simp
    have h3 : m * (m + 1) ^ (t - 1) < (m + 1) ^ t := by
      have hpow : (m + 1) ^ t = (m + 1) * (m + 1) ^ (t - 1) := by
        have : t = (t - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hpow]
      have hpos : 0 < (m + 1) ^ (t - 1) := by positivity
      nlinarith
    rw [hU_card]; exact lt_of_le_of_lt (h1.trans h2) h3
  have hne : (U \ Bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : U ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v₀, hv₀⟩ := hne
  rw [Finset.mem_sdiff] at hv₀
  refine ⟨v₀, ?_, ?_⟩
  · intro e
    have := (Fintype.mem_piFinset.1 hv₀.1) e
    rw [Finset.mem_range] at this; omega
  · intro j h0
    apply hv₀.2
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨hv₀.1, h0⟩⟩

/-- Vectorized split of `Fintype.piFinset (fun e => range (2 ^ lam e))` at `[a, a + w)`. -/
private theorem sum_pi_two_pow_split {t a w : ℕ} {lam : Fin t → ℕ} (haw : ∀ e, a + w ≤ lam e)
    (f : (Fin t → ℕ) → ℝ) :
    ∑ x ∈ Fintype.piFinset (fun e : Fin t => Finset.range (2 ^ lam e)), f x =
      ∑ lo ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ a)),
        ∑ mid ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w)),
          ∑ hi ∈ Fintype.piFinset (fun e : Fin t => Finset.range (2 ^ (lam e - (a + w)))),
            f (fun e => lo e + 2 ^ a * (mid e + 2 ^ w * hi e)) := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij (fun x _ =>
      ((fun e => x e % 2 ^ a, fun e => x e / 2 ^ a % 2 ^ w), fun e => x e / 2 ^ (a + w)))
    ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨fun e => Nat.mod_lt _ (by positivity), fun e => Nat.mod_lt _ (by positivity)⟩, fun e => ?_⟩
    have hxe : x e < 2 ^ lam e := Finset.mem_range.1 (hx e)
    have hpow : 2 ^ lam e = 2 ^ (a + w) * 2 ^ (lam e - (a + w)) := by
      rw [← pow_add]; congr 1; exact (Nat.add_sub_of_le (haw e)).symm
    rw [hpow] at hxe
    exact Nat.div_lt_of_lt_mul (by linarith)
  · intro x₁ _ x₂ _ h
    have hlo : (fun e => x₁ e % 2 ^ a) = (fun e => x₂ e % 2 ^ a) := congrArg (fun p => p.1.1) h
    have hmid : (fun e => x₁ e / 2 ^ a % 2 ^ w) = (fun e => x₂ e / 2 ^ a % 2 ^ w) := congrArg (fun p => p.1.2) h
    have hhi : (fun e => x₁ e / 2 ^ (a + w)) = (fun e => x₂ e / 2 ^ (a + w)) := congrArg Prod.snd h
    funext e
    have h1 := congrFun hlo e
    have h2 := congrFun hmid e
    have h3 := congrFun hhi e
    have hdiv1 : x₁ e / 2 ^ (a + w) = (x₁ e / 2 ^ a) / 2 ^ w := by rw [pow_add, Nat.div_div_eq_div_mul]
    have hdiv2 : x₂ e / 2 ^ (a + w) = (x₂ e / 2 ^ a) / 2 ^ w := by rw [pow_add, Nat.div_div_eq_div_mul]
    have e1 := Nat.div_add_mod (x₁ e) (2 ^ a)
    have e2 := Nat.div_add_mod (x₂ e) (2 ^ a)
    have e3 := Nat.div_add_mod (x₁ e / 2 ^ a) (2 ^ w)
    have e4 := Nat.div_add_mod (x₂ e / 2 ^ a) (2 ^ w)
    rw [hdiv1, hdiv2] at h3
    have hq : x₁ e / 2 ^ a = x₂ e / 2 ^ a := by rw [← e3, ← e4, h3, h2]
    rw [← e1, ← e2, hq, h1]
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range] at hp
    obtain ⟨⟨hlo, hmid⟩, hhi⟩ := hp
    refine ⟨fun e => p.1.1 e + 2 ^ a * (p.1.2 e + 2 ^ w * p.2 e), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro e
      rw [Finset.mem_range]
      have hpow : 2 ^ lam e = 2 ^ a * (2 ^ w * 2 ^ (lam e - (a + w))) := by
        rw [← pow_add, ← pow_add]; congr 1; have := haw e; omega
      rw [hpow]
      have hm1 : p.1.2 e + 2 ^ w * p.2 e < 2 ^ w * 2 ^ (lam e - (a + w)) := by
        have := hmid e; have := hhi e; nlinarith
      have := hlo e
      nlinarith
    · refine Prod.ext (Prod.ext (funext fun e => ?_) (funext fun e => ?_)) (funext fun e => ?_)
      · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlo e)]
      · dsimp only
        rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a), Nat.div_eq_of_lt (hlo e), zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hmid e)]
      · dsimp only
        rw [pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a), Nat.div_eq_of_lt (hlo e), zero_add,
          Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ w), Nat.div_eq_of_lt (hmid e), zero_add]
  · intro x _
    congr 1; funext e
    dsimp only
    have hdiv : x e / 2 ^ (a + w) = (x e / 2 ^ a) / 2 ^ w := by rw [pow_add, Nat.div_div_eq_div_mul]
    rw [hdiv]
    have e1 := Nat.div_add_mod (x e / 2 ^ a) (2 ^ w)
    have e2 := Nat.div_add_mod (x e) (2 ^ a)
    have hstep : 2 ^ a * (x e / 2 ^ a) = 2 ^ a * (x e / 2 ^ a % 2 ^ w + 2 ^ w * (x e / 2 ^ a / 2 ^ w)) := by
      conv_lhs => rw [← e1]
      ring
    omega

/-- Bit-slice `cont` at `[b, b + w')` depends only on `lo` when `b + w' ≤ a`. -/
private theorem cont_of_split_lo {t a b w' : ℕ} (hbw : b + w' ≤ a)
    (lo hi : Fin t → ℕ) :
    cont (fun e => lo e + 2 ^ a * hi e) b w' = cont lo b w' := by
  funext e
  unfold cont
  have hpow : 2 ^ a = 2 ^ b * (2 ^ w' * 2 ^ (a - (b + w'))) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  dsimp only
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ b),
    mul_assoc, Nat.add_mul_mod_self_left]

/-- Bit-slice `cont` at `[a, a + w)` of `lo + 2^a * (mid + 2^w * hi)` is `mid`. -/
private theorem cont_of_split_mid {t a w : ℕ}
    (lo mid hi : Fin t → ℕ) (hlo : ∀ e, lo e < 2 ^ a) (hmid : ∀ e, mid e < 2 ^ w) :
    cont (fun e => lo e + 2 ^ a * (mid e + 2 ^ w * hi e)) a w = mid := by
  funext e
  unfold cont
  rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a), Nat.div_eq_of_lt (hlo e), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hmid e)]

/-- Sub-slice of `cont`: if `cont y b W = cont x b W` and `[a, a + w) ⊆ [b, b + W)`, then
`cont y a w = cont x a w`. -/
private theorem cont_of_cont_sub {t b W a w : ℕ} {x y : Fin t → ℕ}
    (hba : b ≤ a) (haw : a + w ≤ b + W) (h : cont y b W = cont x b W) :
    cont y a w = cont x a w := by
  funext e
  have he := congrFun h e
  simp only [cont] at he ⊢
  have hstep : ∀ z : ℕ, z / 2 ^ a % 2 ^ w = (z / 2 ^ b % 2 ^ W) / 2 ^ (a - b) % 2 ^ w := by
    intro z
    have ha : a = b + (a - b) := by omega
    have hW : W = (a - b) + (w + (b + W - (a + w))) := by omega
    have h1 : z / 2 ^ a = (z / 2 ^ b) / 2 ^ (a - b) := by
      conv_lhs => rw [ha, pow_add, ← Nat.div_div_eq_div_mul]
    rw [h1]
    set q := z / 2 ^ b
    have hpowW : 2 ^ W = 2 ^ (a - b) * (2 ^ w * 2 ^ (b + W - (a + w))) := by
      rw [← pow_add, ← pow_add, ← hW]
    have hq : q = q % 2 ^ W + 2 ^ (a - b) * (2 ^ w * (2 ^ (b + W - (a + w)) * (q / 2 ^ W))) := by
      have e1 := Nat.div_add_mod q (2 ^ W)
      have e2 : 2 ^ W * (q / 2 ^ W) = 2 ^ (a - b) * (2 ^ w * (2 ^ (b + W - (a + w)) * (q / 2 ^ W))) := by
        rw [hpowW]; ring
      omega
    conv_lhs => rw [hq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ (a - b)),
      Nat.add_mul_mod_self_left]
  rw [hstep (y e), he, ← hstep (x e)]

/-- **Product-factorization of disjoint bit-blocks on `[0, 2^lam)^t`**:
for `K` ordered disjoint intervals `[a u, a u + w u)` inside `[0, lam e)` for all `e`,
the average of `∏ u : Fin K, g u (cont x (a u) (w u))` over uniform `x ∈ [0, 2^lam)^t`
equals the product of the per-block averages. -/
theorem prod_slot_avg_pi {t : ℕ} : ∀ (K : ℕ) (lam : Fin t → ℕ) (a w : Fin K → ℕ)
    (_hord : ∀ u v : Fin K, u < v → a u + w u ≤ a v)
    (_hbound : ∀ u : Fin K, ∀ e : Fin t, a u + w u ≤ lam e)
    (g : (u : Fin K) → (Fin t → ℕ) → ℝ),
    (∑ x ∈ Fintype.piFinset (fun e : Fin t => Finset.range (2 ^ lam e)),
        ∏ u : Fin K, g u (cont x (a u) (w u))) /
      ((∏ e : Fin t, (2 : ℝ) ^ lam e)) =
    ∏ u : Fin K,
      ((∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w u)), g u v) /
        ((2 : ℝ) ^ (t * w u))) := by
  intro K
  induction K with
  | zero =>
    intro lam _ _ _ _ _
    simp only [Fin.prod_univ_zero, Finset.sum_const, Fintype.card_piFinset, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hpos : (0 : ℝ) < ∏ e : Fin t, (2 : ℝ) ^ lam e := by positivity
    push_cast
    exact div_self hpos.ne'
  | succ K ih =>
    intro lam a w hord hbound g
    let aK := a (Fin.last K)
    let wK := w (Fin.last K)
    have haw : ∀ e : Fin t, aK + wK ≤ lam e := hbound (Fin.last K)
    rw [sum_pi_two_pow_split haw]
    have hterm : ∀ lo ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ aK)),
        ∀ mid ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ wK)),
        ∀ hi ∈ Fintype.piFinset (fun e : Fin t => Finset.range (2 ^ (lam e - (aK + wK)))),
          (∏ u : Fin (K + 1), g u (cont (fun e => lo e + 2 ^ aK * (mid e + 2 ^ wK * hi e)) (a u) (w u))) =
            (∏ u : Fin K, g u.castSucc (cont lo (a u.castSucc) (w u.castSucc))) * g (Fin.last K) mid := by
      intro lo hlo mid hmid _ _
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun u _ => ?_
        have hlt : u.castSucc < Fin.last K := Fin.castSucc_lt_last u
        rw [cont_of_split_lo (hord u.castSucc (Fin.last K) hlt)]
      · rw [cont_of_split_mid lo mid _
          (fun e => Finset.mem_range.1 (Fintype.mem_piFinset.1 hlo e))
          (fun e => Finset.mem_range.1 (Fintype.mem_piFinset.1 hmid e))]
    have hsum :
        (∑ lo ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ aK)),
          ∑ mid ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ wK)),
            ∑ hi ∈ Fintype.piFinset (fun e : Fin t => Finset.range (2 ^ (lam e - (aK + wK)))),
              ∏ u : Fin (K + 1), g u (cont (fun e => lo e + 2 ^ aK * (mid e + 2 ^ wK * hi e)) (a u) (w u))) =
        (∑ lo ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ aK)),
          ∏ u : Fin K, g u.castSucc (cont lo (a u.castSucc) (w u.castSucc))) *
        (∑ mid ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ wK)), g (Fin.last K) mid) *
        (∏ e : Fin t, (2 : ℝ) ^ (lam e - (aK + wK))) := by
      trans (∑ lo ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ aK)),
        ∑ mid ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ wK)),
          ∑ hi ∈ Fintype.piFinset (fun e : Fin t => Finset.range (2 ^ (lam e - (aK + wK)))),
            (∏ u : Fin K, g u.castSucc (cont lo (a u.castSucc) (w u.castSucc))) * g (Fin.last K) mid)
      · refine Finset.sum_congr rfl fun lo hlo => Finset.sum_congr rfl fun mid hmid =>
          Finset.sum_congr rfl fun hi hhi => hterm lo hlo mid hmid hi hhi
      · simp_rw [Finset.sum_const, Fintype.card_piFinset, Finset.card_range, nsmul_eq_mul]
        have hstep1 : ∀ lo,
            (∑ mid ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ wK)),
              ((∏ e : Fin t, 2 ^ (lam e - (aK + wK)) : ℕ) : ℝ) *
                ((∏ u : Fin K, g u.castSucc (cont lo (a u.castSucc) (w u.castSucc))) * g (Fin.last K) mid)) =
            ((∏ e : Fin t, 2 ^ (lam e - (aK + wK)) : ℕ) : ℝ) *
              (∏ u : Fin K, g u.castSucc (cont lo (a u.castSucc) (w u.castSucc))) *
              (∑ mid ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ wK)), g (Fin.last K) mid) := by
          intro lo
          simp_rw [← mul_assoc, ← Finset.mul_sum]
        simp_rw [hstep1, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
        push_cast
        ring
    rw [hsum]
    have hden : (∏ e : Fin t, (2 : ℝ) ^ lam e) =
        (∏ _e : Fin t, (2 : ℝ) ^ aK) * (2 : ℝ) ^ (t * wK) *
          (∏ e : Fin t, (2 : ℝ) ^ (lam e - (aK + wK))) := by
      have htw : (2 : ℝ) ^ (t * wK) = ∏ _e : Fin t, (2 : ℝ) ^ wK := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [htw, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [← pow_add, ← pow_add]
      congr 1; have := haw e; omega
    have hhi_pos : (0 : ℝ) < ∏ e : Fin t, (2 : ℝ) ^ (lam e - (aK + wK)) := by positivity
    rw [hden, mul_div_mul_right _ _ hhi_pos.ne', mul_div_mul_comm, Fin.prod_univ_castSucc]
    congr 1
    exact ih (fun _ => aK) (fun u => a u.castSucc) (fun u => w u.castSucc)
      (fun u v huv => hord u.castSucc v.castSucc (Fin.castSucc_lt_castSucc_iff.2 huv))
      (fun u _ => hord u.castSucc (Fin.last K) (Fin.castSucc_lt_last u))
      (fun u => g u.castSucc)

/-- Version of `prod_slot_avg_pi` on a dyadic box piece `bpiece lam n_p`. -/
theorem prod_slot_avg_bpiece {t K : ℕ} (lam n_p : Fin t → ℕ) (a w : Fin K → ℕ)
    (hord : ∀ u v : Fin K, u < v → a u + w u ≤ a v)
    (hbound : ∀ u : Fin K, ∀ e : Fin t, a u + w u ≤ lam e)
    (g : (u : Fin K) → (Fin t → ℕ) → ℝ) :
    (∑ x ∈ bpiece lam n_p, ∏ u : Fin K, g u (cont x (a u) (w u))) / ((bpiece lam n_p).card : ℝ) =
    ∏ u : Fin K,
      ((∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w u)), g u v) /
        ((2 : ℝ) ^ (t * w u))) := by
  have hcard : ((bpiece lam n_p).card : ℝ) = ∏ e : Fin t, (2 : ℝ) ^ lam e := by
    have hc : (bpiece lam n_p).card = ∏ e : Fin t, 2 ^ lam e := by
      unfold bpiece dyad
      rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [Nat.card_Ico, mul_add, mul_one, Nat.add_sub_cancel_left]
    exact_mod_cast hc
  rw [hcard]
  have hsum_eq :
      ∑ x ∈ bpiece lam n_p, ∏ u : Fin K, g u (cont x (a u) (w u)) =
      ∑ x' ∈ Fintype.piFinset (fun e : Fin t => Finset.range (2 ^ lam e)),
        ∏ u : Fin K, g u (cont x' (a u) (w u)) := by
    refine Finset.sum_bij (fun x _ => fun e => x e % 2 ^ lam e) ?_ ?_ ?_ ?_
    · intro x _
      rw [Fintype.mem_piFinset]
      intro e; exact Finset.mem_range.2 (Nat.mod_lt _ (by positivity))
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := mem_bpiece.1 hx₁
      have h2 := mem_bpiece.1 hx₂
      funext e
      have hm := congrFun hEq e
      have e1 := Nat.div_add_mod (x₁ e) (2 ^ lam e)
      have e2 := Nat.div_add_mod (x₂ e) (2 ^ lam e)
      have d1 : x₁ e / 2 ^ lam e = n_p e := h1 e
      have d2 : x₂ e / 2 ^ lam e = n_p e := h2 e
      rw [d1] at e1; rw [d2] at e2; omega
    · intro x' hx'
      rw [Fintype.mem_piFinset] at hx'
      refine ⟨fun e => 2 ^ lam e * n_p e + x' e, ?_, ?_⟩
      · rw [mem_bpiece]
        intro e
        have hx'e : x' e < 2 ^ lam e := Finset.mem_range.1 (hx' e)
        rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx'e, add_zero]
      · funext e
        have hx'e : x' e < 2 ^ lam e := Finset.mem_range.1 (hx' e)
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx'e]
    · intro x hx
      have h1 := mem_bpiece.1 hx
      refine Finset.prod_congr rfl fun u _ => ?_
      congr 1; funext e
      have hx_eq : x e = x e % 2 ^ lam e + 2 ^ lam e * n_p e := by
        have e1 := Nat.div_add_mod (x e) (2 ^ lam e)
        have d1 := h1 e
        rw [d1] at e1; omega
      unfold cont
      have hpow : 2 ^ lam e = 2 ^ a u * (2 ^ w u * 2 ^ (lam e - (a u + w u))) := by
        rw [← pow_add, ← pow_add]; congr 1; have := hbound u e; omega
      dsimp only
      have hx_eq' : x e = x e % 2 ^ lam e + 2 ^ a u * (2 ^ w u * (2 ^ (lam e - (a u + w u)) * n_p e)) := by
        have hmul : 2 ^ lam e * n_p e = 2 ^ a u * (2 ^ w u * (2 ^ (lam e - (a u + w u)) * n_p e)) := by
          rw [hpow]; ring
        linarith
      conv_lhs => rw [hx_eq', Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a u),
        Nat.add_mul_mod_self_left]
  rw [hsum_eq]
  exact prod_slot_avg_pi K lam a w hord hbound g

/-! ## Section 2: Shared `(ℤ/2ℤ)^K` Commuting-Involution Orbit-Averaging Bound -/

/-- Apply a subset `ε : Fin K → Bool` of commuting involutions `ι : Fin K → α → α`. -/
def applyMask {α : Type*} : ∀ {K : ℕ}, (Fin K → α → α) → (Fin K → Bool) → α → α
  | 0, _, _, x => x
  | _ + 1, ι, ε, x =>
    let x' := applyMask (fun u => ι u.castSucc) (fun u => ε u.castSucc) x
    if ε (Fin.last _) then ι (Fin.last _) x' else x'

private theorem applyMask_mem {α : Type*} {S : Finset α} :
    ∀ {K : ℕ} (ι : Fin K → α → α),
    (∀ u, ∀ x ∈ S, ι u x ∈ S) →
    ∀ (ε : Fin K → Bool) {x : α}, x ∈ S → applyMask ι ε x ∈ S
  | 0, _, _, _, _, hx => hx
  | _ + 1, ι, hS, ε, _, hx => by
    simp only [applyMask]
    have hx' := applyMask_mem (fun u => ι u.castSucc) (fun u => hS u.castSucc) (fun u => ε u.castSucc) hx
    split_ifs
    · exact hS (Fin.last _) _ hx'
    · exact hx'

private theorem applyMask_comm_single {α : Type*} :
    ∀ {K : ℕ} (ι : Fin K → α → α) (f : α → α),
    (∀ u x, ι u (f x) = f (ι u x)) →
    ∀ (ε : Fin K → Bool) (x : α), applyMask ι ε (f x) = f (applyMask ι ε x)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, ι, f, hcomm, ε, x => by
    simp only [applyMask]
    rw [applyMask_comm_single (fun u => ι u.castSucc) f (fun u => hcomm u.castSucc)]
    split_ifs
    · exact hcomm (Fin.last _) _
    · rfl

private theorem applyMask_invol {α : Type*} :
    ∀ {K : ℕ} (ι : Fin K → α → α),
    (∀ u x, ι u (ι u x) = x) →
    (∀ u v x, ι u (ι v x) = ι v (ι u x)) →
    ∀ (ε : Fin K → Bool) (x : α), applyMask ι ε (applyMask ι ε x) = x
  | 0, _, _, _, _, _ => rfl
  | n + 1, ι, hinv, hcomm, ε, x => by
    simp only [applyMask]
    let ι' : Fin n → α → α := fun u => ι u.castSucc
    let ε' : Fin n → Bool := fun u => ε u.castSucc
    have ih := applyMask_invol ι' (fun u => hinv u.castSucc) (fun u v => hcomm u.castSucc v.castSucc) ε'
    split_ifs
    · rw [applyMask_comm_single ι' (ι (Fin.last n)) (fun u => hcomm u.castSucc (Fin.last n)),
        hinv (Fin.last n), ih]
    · exact ih x

private theorem applyMask_phase {α : Type*} :
    ∀ {K : ℕ} (ι : Fin K → α → α) (φ : α → ℝ) (Δ : Fin K → α → ℝ),
    (∀ u x, φ (ι u x) = φ x + Δ u x) →
    (∀ u v x, u ≠ v → Δ u (ι v x) = Δ u x) →
    ∀ (ε : Fin K → Bool) (x : α),
      φ (applyMask ι ε x) = φ x + ∑ u : Fin K, if ε u then Δ u x else 0
  | 0, _, _, _, _, _, _, _ => by simp [applyMask]
  | K + 1, ι, φ, Δ, hφ, hΔinv, ε, x => by
    simp only [applyMask]
    have hΔ_mask : ∀ x, Δ (Fin.last K) (applyMask (fun u => ι u.castSucc) (fun u => ε u.castSucc) x) =
        Δ (Fin.last K) x := by
      have aux : ∀ (m : ℕ) (ι' : Fin m → α → α) (ε' : Fin m → Bool) (y : α),
          (∀ u z, Δ (Fin.last K) (ι' u z) = Δ (Fin.last K) z) →
          Δ (Fin.last K) (applyMask ι' ε' y) = Δ (Fin.last K) y := by
        intro m
        induction m with
        | zero => intros; rfl
        | succ m ihm =>
          intro ι' ε' y h
          simp only [applyMask]
          split_ifs
          · rw [h (Fin.last m), ihm _ _ _ (fun u => h u.castSucc)]
          · exact ihm _ _ _ (fun u => h u.castSucc)
      exact fun y => aux K (fun u => ι u.castSucc) (fun u => ε u.castSucc) y
        (fun u z => hΔinv (Fin.last K) u.castSucc z (Fin.castSucc_lt_last u).ne')
    have ih := applyMask_phase (fun u => ι u.castSucc) φ (fun u => Δ u.castSucc)
      (fun u => hφ u.castSucc)
      (fun u v z huv => hΔinv u.castSucc v.castSucc z (by simpa using huv))
      (fun u => ε u.castSucc) x
    rw [Fin.sum_univ_castSucc]
    split_ifs with hlast
    · rw [hφ (Fin.last K), ih, hΔ_mask x]; ring
    · rw [ih, add_zero]

/-- **Commuting-involution orbit-averaging bound** (shared core of `lem:P` and `lem:F`):
if `ι_0, …, ι_{K-1}` are commuting involutions preserving `S`, with `φ(ι_u x) = φ(x) + Δ_u(x)`
where `Δ_u` is invariant under `ι_v` (`v ≠ u`), and `|Δ_u(x)| = |δ_u|` when `good u x = true`
and `Δ_u(x) = 0` when `good u x = false`, then
`‖∑ x ∈ S, D6Section36.ee (φ x)‖ ≤ ∑ x ∈ S, ∏ u : Fin K, (if good u x then |cos(π δ_u)| else 1)`. -/
theorem commuting_involution_bound {α : Type*} {K : ℕ} (S : Finset α)
    (ι : Fin K → α → α) (φ : α → ℝ) (good : Fin K → α → Bool) (δ : Fin K → ℝ)
    (Δ : Fin K → α → ℝ)
    (hS : ∀ u, ∀ x ∈ S, ι u x ∈ S)
    (hinv : ∀ u x, ι u (ι u x) = x)
    (hcomm : ∀ u v x, ι u (ι v x) = ι v (ι u x))
    (hφ : ∀ u x, φ (ι u x) = φ x + Δ u x)
    (hΔinv : ∀ u v x, u ≠ v → Δ u (ι v x) = Δ u x)
    (hΔgood : ∀ u x, (good u x = false → Δ u x = 0) ∧
      (good u x = true → Δ u x = δ u ∨ Δ u x = -δ u)) :
    ‖∑ x ∈ S, D6Section36.ee (φ x)‖ ≤
      ∑ x ∈ S, ∏ u : Fin K, if good u x then |Real.cos (Real.pi * δ u)| else 1 := by
  have havg : (∑ x ∈ S, D6Section36.ee (φ x)) =
      ((1 : ℂ) / (2 : ℂ) ^ K) *
        ∑ x ∈ S, ∑ ε : Fin K → Bool, D6Section36.ee (φ (applyMask ι ε x)) := by
    have hswap : ∀ ε : Fin K → Bool, ∑ x ∈ S, D6Section36.ee (φ (applyMask ι ε x)) = ∑ x ∈ S, D6Section36.ee (φ x) := by
      intro ε
      refine Finset.sum_bij (fun x _ => applyMask ι ε x)
        (fun x hx => applyMask_mem ι hS ε hx)
        (fun x₁ _ x₂ _ h => by
          have := congrArg (applyMask ι ε) h
          rwa [applyMask_invol ι hinv hcomm, applyMask_invol ι hinv hcomm] at this)
        (fun y hy => ⟨applyMask ι ε y, applyMask_mem ι hS ε hy, applyMask_invol ι hinv hcomm ε y⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_comm]
    simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((2 : ℂ) ^ K) ≠ 0 := pow_ne_zero K (by norm_num)
    push_cast
    rw [one_div, inv_mul_cancel_left₀ h2]
  rw [havg, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hfactor : ∑ ε : Fin K → Bool, D6Section36.ee (φ (applyMask ι ε x)) =
      D6Section36.ee (φ x) * ∏ u : Fin K, ((1 : ℂ) + D6Section36.ee (Δ u x)) := by
    have hsplit : ∀ ε : Fin K → Bool,
        D6Section36.ee (φ (applyMask ι ε x)) = D6Section36.ee (φ x) * D6Section36.ee (∑ u : Fin K, if ε u then Δ u x else 0) := by
      intro ε
      rw [applyMask_phase ι φ Δ hφ hΔinv]
      unfold D6Section36.ee
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    simp_rw [hsplit]; rw [← Finset.mul_sum, sum_bool_ee_eq_prod]
  rw [hfactor, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat, norm_mul]
  have hee_unit : ‖D6Section36.ee (φ x)‖ = 1 := by
    unfold D6Section36.ee
    have heq : 2 * Real.pi * Complex.I * (φ x : ℂ) = ((2 * Real.pi * φ x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hee_unit, one_mul, norm_prod]
  simp_rw [norm_one_add_ee]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  rw [one_div, inv_mul_cancel_left₀ h2pos.ne']
  refine le_of_eq (Finset.prod_congr rfl fun u _ => ?_)
  cases hgu : good u x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(hΔgood u x).1 hgu, mul_zero, Real.cos_zero, abs_one]
  · simp only [↓reduceIte]
    rcases (hΔgood u x).2 hgu with hpos | hneg
    · rw [hpos]
    · rw [hneg, mul_neg, Real.cos_neg]

/-! ## Section 3: Lemma `lem:P` (§3.2) — Small denominators on a piece, `B`, and `B°` -/

/-- Goodness predicate for a `lem:P` slot `[s - 2r, s + d + r)` at content `U₀`, coordinate `e₀`. -/
def isGoodSlotP {t : ℕ} (s d r : ℕ) (U₀ : Fin t → ℕ) (e₀ : Fin t) (x : Fin t → ℕ) : Bool :=
  decide (cont x (s - 2 * r) r = U₀ ∧
    cont x (s - r) r = U₀ ∧
    cont x (s + d - 2 * r) r = U₀ ∧
    cont x (s + d - r) r = U₀ ∧
    ((cont x s r = U₀ ∧ cont x (s + d) r = Function.update U₀ e₀ (U₀ e₀ + 1)) ∨
     (cont x s r = Function.update U₀ e₀ (U₀ e₀ + 1) ∧ cont x (s + d) r = U₀)))

/-- Exact probability of a single `lem:P` slot being good on uniform `[0, 2^(d + 3r))^t` is `2 / 2^(6rt)`. -/
private theorem goodSlotP_prob {t d r : ℕ} (hr : 1 ≤ r) (hd : 3 * r ≤ d)
    (U₀ : Fin t → ℕ) (e₀ : Fin t) (hU₀ : ∀ e, U₀ e + 1 < 2 ^ r) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ (d + 3 * r))),
        if isGoodSlotP (2 * r) d r U₀ e₀ v then (1 : ℝ) else 0) /
      ((2 : ℝ) ^ (t * (d + 3 * r))) = 2 / (2 : ℝ) ^ (6 * r * t) := by
  let U₁ := Function.update U₀ e₀ (U₀ e₀ + 1)
  have hU₀_lt : ∀ e, U₀ e < 2 ^ r := fun e => by have := hU₀ e; omega
  have hU₁_lt : ∀ e, U₁ e < 2 ^ r := by
    intro e; by_cases he : e = e₀
    · subst e; simp [U₁, hU₀ e₀]
    · simp [U₁, Function.update_of_ne he, hU₀_lt e]
  have hU_ne : U₀ ≠ U₁ := by
    intro h
    have := congrFun h e₀
    simp [U₁] at this
  let a6 : Fin 6 → ℕ := ![0, r, 2 * r, d, d + r, d + 2 * r]
  let w6 : Fin 6 → ℕ := fun _ => r
  have hord6 : ∀ u v : Fin 6, u < v → a6 u + w6 u ≤ a6 v := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp [a6, w6] at huv ⊢ <;> omega
  have hbd6 : ∀ u : Fin 6, ∀ _e : Fin t, a6 u + w6 u ≤ d + 3 * r := by
    intro u _; fin_cases u <;> simp [a6, w6] <;> omega
  have hdecomp : ∀ v : Fin t → ℕ,
      (if isGoodSlotP (2 * r) d r U₀ e₀ v then (1 : ℝ) else 0) =
      (∏ u : Fin 6, if cont v (a6 u) (w6 u) = (if u = 5 then U₁ else U₀) then (1 : ℝ) else 0) +
      (∏ u : Fin 6, if cont v (a6 u) (w6 u) = (if u = 2 then U₁ else U₀) then (1 : ℝ) else 0) := by
    intro v
    have hprod_eq : ∀ (T : Fin 6 → Fin t → ℕ),
        (∏ u : Fin 6, if cont v (a6 u) (w6 u) = T u then (1 : ℝ) else 0) =
        if ∀ u : Fin 6, cont v (a6 u) (w6 u) = T u then 1 else 0 := by
      intro T
      by_cases h : ∀ u : Fin 6, cont v (a6 u) (w6 u) = T u
      · simp [h]
      · simp only [h, ↓reduceIte]
        push Not at h
        obtain ⟨u, hu⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])
    rw [hprod_eq, hprod_eq]
    unfold isGoodSlotP
    have h1 : (∀ u : Fin 6, cont v (a6 u) (w6 u) = if u = 5 then U₁ else U₀) ↔
        (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) r = U₀ ∧
         cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧ cont v (d + 2 * r) r = U₁) := by
      constructor
      · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
      · rintro ⟨h0, h1, h2, h3, h4, h5⟩ u; fin_cases u <;> assumption
    have h2 : (∀ u : Fin 6, cont v (a6 u) (w6 u) = if u = 2 then U₁ else U₀) ↔
        (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) r = U₁ ∧
         cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧ cont v (d + 2 * r) r = U₀) := by
      constructor
      · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
      · rintro ⟨h0, h1, h2, h3, h4, h5⟩ u; fin_cases u <;> assumption
    have h2r : 2 * r - 2 * r = 0 := by omega
    have hr1 : 2 * r - r = r := by omega
    have hdr2 : 2 * r + d - 2 * r = d := by omega
    have hdr1 : 2 * r + d - r = d + r := by omega
    have hd2r : 2 * r + d = d + 2 * r := by omega
    simp only [h2r, hr1, hdr2, hdr1]
    simp only [hd2r, h1, h2]
    by_cases hA : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) r = U₀ ∧
        cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧ cont v (d + 2 * r) r = U₁
    · have hnotB : ¬ (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) r = U₁ ∧
          cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧ cont v (d + 2 * r) r = U₀) := by
        intro hB; exact hU_ne (hA.2.2.1.symm.trans hB.2.2.1)
      have hG : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧
          ((cont v (2 * r) r = U₀ ∧ cont v (d + 2 * r) r = Function.update U₀ e₀ (U₀ e₀ + 1)) ∨
           (cont v (2 * r) r = Function.update U₀ e₀ (U₀ e₀ + 1) ∧ cont v (d + 2 * r) r = U₀)) :=
        ⟨hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2.1, Or.inl ⟨hA.2.2.1, hA.2.2.2.2.2⟩⟩
      rw [decide_eq_true hG]; simp [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2, hU_ne, hU_ne.symm]
    · by_cases hB : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) r = U₁ ∧
          cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧ cont v (d + 2 * r) r = U₀
      · have hG : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧
            ((cont v (2 * r) r = U₀ ∧ cont v (d + 2 * r) r = Function.update U₀ e₀ (U₀ e₀ + 1)) ∨
             (cont v (2 * r) r = Function.update U₀ e₀ (U₀ e₀ + 1) ∧ cont v (d + 2 * r) r = U₀)) :=
          ⟨hB.1, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.1, Or.inr ⟨hB.2.2.1, hB.2.2.2.2.2⟩⟩
        rw [decide_eq_true hG]; simp [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2, hU_ne, hU_ne.symm]
      · have hnotG : ¬ (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v d r = U₀ ∧ cont v (d + r) r = U₀ ∧
            ((cont v (2 * r) r = U₀ ∧ cont v (d + 2 * r) r = U₁) ∨
             (cont v (2 * r) r = U₁ ∧ cont v (d + 2 * r) r = U₀))) := by
          rintro ⟨c0, c1, c3, c4, ⟨c2, c5⟩ | ⟨c2, c5⟩⟩
          · exact hA ⟨c0, c1, c2, c3, c4, c5⟩
          · exact hB ⟨c0, c1, c2, c3, c4, c5⟩
        simp only [hA, hB, ↓reduceIte, add_zero]
        dsimp only [U₁] at hnotG; rw [decide_eq_false hnotG]; simp
  simp_rw [hdecomp, Finset.sum_add_distrib, add_div]
  have hden : (2 : ℝ) ^ (t * (d + 3 * r)) = ∏ _e : Fin t, (2 : ℝ) ^ (d + 3 * r) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  simp_rw [hden]
  rw [prod_slot_avg_pi 6 (fun _ => d + 3 * r) a6 w6 hord6 hbd6
      (fun u v => if v = (if u = 5 then U₁ else U₀) then (1 : ℝ) else 0),
    prod_slot_avg_pi 6 (fun _ => d + 3 * r) a6 w6 hord6 hbd6
      (fun u v => if v = (if u = 2 then U₁ else U₀) then (1 : ℝ) else 0)]
  have hsingle : ∀ T : Fin t → ℕ, (∀ e, T e < 2 ^ r) →
      (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ r)),
        if v = T then (1 : ℝ) else 0) = 1 := by
    intro T hT
    rw [Finset.sum_ite_eq']
    simp [Fintype.mem_piFinset.2 fun e => Finset.mem_range.2 (hT e)]
  have hP1 : (∏ u : Fin 6,
      (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w6 u)),
        if v = (if u = 5 then U₁ else U₀) then (1 : ℝ) else 0) / (2 : ℝ) ^ (t * w6 u)) =
      1 / (2 : ℝ) ^ (6 * r * t) := by
    have hterm1 : ∀ u : Fin 6,
        (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w6 u)),
          if v = (if u = 5 then U₁ else U₀) then (1 : ℝ) else 0) / (2 : ℝ) ^ (t * w6 u) =
        1 / (2 : ℝ) ^ (t * r) := by
      intro u; dsimp only [w6]
      split_ifs
      · rw [hsingle U₁ hU₁_lt]
      · rw [hsingle U₀ hU₀_lt]
    rw [Finset.prod_congr rfl fun u _ => hterm1 u, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_pow, one_pow, ← pow_mul]
    congr 2; ring
  have hP2 : (∏ u : Fin 6,
      (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w6 u)),
        if v = (if u = 2 then U₁ else U₀) then (1 : ℝ) else 0) / (2 : ℝ) ^ (t * w6 u)) =
      1 / (2 : ℝ) ^ (6 * r * t) := by
    have hterm2 : ∀ u : Fin 6,
        (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w6 u)),
          if v = (if u = 2 then U₁ else U₀) then (1 : ℝ) else 0) / (2 : ℝ) ^ (t * w6 u) =
        1 / (2 : ℝ) ^ (t * r) := by
      intro u; dsimp only [w6]
      split_ifs
      · rw [hsingle U₁ hU₁_lt]
      · rw [hsingle U₀ hU₀_lt]
    rw [Finset.prod_congr rfl fun u _ => hterm2 u, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      div_pow, one_pow, ← pow_mul]
    congr 2; ring
  rw [hP1, hP2]; ring

/-- `isGoodSlotP s d r U₀ e₀ x` depends only on `cont x (s - 2*r) (d + 3*r)`. -/
private theorem isGoodSlotP_eq_cont {t s d r : ℕ} (hs : 2 * r ≤ s) (hd : 3 * r ≤ d)
    (U₀ : Fin t → ℕ) (e₀ : Fin t) (x : Fin t → ℕ) :
    isGoodSlotP s d r U₀ e₀ x = isGoodSlotP (2 * r) d r U₀ e₀ (cont x (s - 2 * r) (d + 3 * r)) := by
  have hsub : ∀ k : ℕ, k + r ≤ d + 3 * r →
      cont (cont x (s - 2 * r) (d + 3 * r)) k r = cont x (s - 2 * r + k) r := by
    intro k hk
    funext e; unfold cont
    have h1 : x e / 2 ^ (s - 2 * r) / 2 ^ k = x e / 2 ^ (s - 2 * r + k) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    set q := x e / 2 ^ (s - 2 * r)
    have hpow : 2 ^ (d + 3 * r) = 2 ^ k * (2 ^ r * 2 ^ (d + 3 * r - (k + r))) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hq : q = q % 2 ^ (d + 3 * r) + 2 ^ k * (2 ^ r * (2 ^ (d + 3 * r - (k + r)) * (q / 2 ^ (d + 3 * r)))) := by
      have e1 := Nat.div_add_mod q (2 ^ (d + 3 * r))
      have e2 : 2 ^ (d + 3 * r) * (q / 2 ^ (d + 3 * r)) =
          2 ^ k * (2 ^ r * (2 ^ (d + 3 * r - (k + r)) * (q / 2 ^ (d + 3 * r)))) := by rw [hpow]; ring
      omega
    rw [← h1]
    conv_rhs => rw [hq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k), Nat.add_mul_mod_self_left]
  unfold isGoodSlotP
  have h0 : cont (cont x (s - 2 * r) (d + 3 * r)) (2 * r - 2 * r) r = cont x (s - 2 * r) r := by
    rw [show 2 * r - 2 * r = 0 by omega, hsub 0 (by omega), add_zero]
  have h1 : cont (cont x (s - 2 * r) (d + 3 * r)) (2 * r - r) r = cont x (s - r) r := by
    rw [show 2 * r - r = r by omega, hsub r (by omega), show s - 2 * r + r = s - r by omega]
  have h2 : cont (cont x (s - 2 * r) (d + 3 * r)) (2 * r) r = cont x s r := by
    rw [hsub (2 * r) (by omega), show s - 2 * r + 2 * r = s by omega]
  have h3 : cont (cont x (s - 2 * r) (d + 3 * r)) (2 * r + d - 2 * r) r = cont x (s + d - 2 * r) r := by
    rw [show 2 * r + d - 2 * r = d by omega, hsub d (by omega), show s - 2 * r + d = s + d - 2 * r by omega]
  have h4 : cont (cont x (s - 2 * r) (d + 3 * r)) (2 * r + d - r) r = cont x (s + d - r) r := by
    rw [show 2 * r + d - r = d + r by omega, hsub (d + r) (by omega), show s - 2 * r + (d + r) = s + d - r by omega]
  have h5 : cont (cont x (s - 2 * r) (d + 3 * r)) (2 * r + d) r = cont x (s + d) r := by
    rw [hsub (2 * r + d) (by omega), show s - 2 * r + (2 * r + d) = s + d by omega]
  simp only [h0, h1, h2, h3, h4, h5]

/-- `swapXY s d r` preserves `cont` on any interval disjoint from `[s, s + d + r)`. -/
private theorem cont_swapXY_disjoint {t s d r a w : ℕ} (hrd : r ≤ d) (x : Fin t → ℕ)
    (hdisj : a + w ≤ s ∨ s + d + r ≤ a) :
    cont (swapXY s d r x) a w = cont x a w := by
  obtain ⟨hlow, _, hhigh, _, _, _⟩ := swapXY_spec s d r hrd x
  funext e
  unfold cont
  rcases hdisj with hle | hge
  · have hmod := hlow e
    have hpow : 2 ^ s = 2 ^ a * (2 ^ w * 2 ^ (s - (a + w))) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hstep : ∀ y : ℕ, y / 2 ^ a % 2 ^ w = (y % 2 ^ s) / 2 ^ a % 2 ^ w := by
      intro y
      have hy : y = y % 2 ^ s + 2 ^ a * (2 ^ w * (2 ^ (s - (a + w)) * (y / 2 ^ s))) := by
        have e1 := Nat.div_add_mod y (2 ^ s)
        have e2 : 2 ^ s * (y / 2 ^ s) = 2 ^ a * (2 ^ w * (2 ^ (s - (a + w)) * (y / 2 ^ s))) := by rw [hpow]; ring
        omega
      conv_lhs => rw [hy, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a), Nat.add_mul_mod_self_left]
    rw [hstep (swapXY s d r x e), hmod, ← hstep (x e)]
  · have hdiv := hhigh e
    have hpow : 2 ^ a = 2 ^ (s + d + r) * 2 ^ (a - (s + d + r)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]

/-- `swapXY s d r` preserves `isGoodSlotP` on itself and on any disjoint slot. -/
private theorem isGoodSlotP_swapXY {t s d r s' d' : ℕ} (hd : 3 * r ≤ d) (hd' : 3 * r ≤ d')
    (hs : 2 * r ≤ s) (hs' : 2 * r ≤ s') (U₀ : Fin t → ℕ) (e₀ : Fin t) (x : Fin t → ℕ)
    (hcase : (s' = s ∧ d' = d) ∨ (s' + d' + r ≤ s - 2 * r) ∨ (s + d + r ≤ s' - 2 * r)) :
    isGoodSlotP s' d' r U₀ e₀ (swapXY s d r x) = isGoodSlotP s' d' r U₀ e₀ x := by
  have hrd : r ≤ d := by omega
  rcases hcase with ⟨hs_eq, hd_eq⟩ | hlt | hgt
  · subst s'; subst d'
    obtain ⟨_, hmid, _, hX', hY', _⟩ := swapXY_spec s d r hrd x
    unfold isGoodSlotP
    have hZ1 : cont (swapXY s d r x) (s - 2 * r) r = cont x (s - 2 * r) r :=
      cont_swapXY_disjoint hrd x (Or.inl (by omega))
    have hZ2 : cont (swapXY s d r x) (s - r) r = cont x (s - r) r :=
      cont_swapXY_disjoint hrd x (Or.inl (by omega))
    have hZ3 : cont (swapXY s d r x) (s + d - 2 * r) r = cont x (s + d - 2 * r) r :=
      cont_of_cont_sub (by omega) (by omega) hmid
    have hZ4 : cont (swapXY s d r x) (s + d - r) r = cont x (s + d - r) r :=
      cont_of_cont_sub (by omega) (by omega) hmid
    simp only [hZ1, hZ2, hZ3, hZ4, hX', hY']
    congr 1; exact propext ⟨fun ⟨a, b, c, d', h⟩ => ⟨a, b, c, d', (h.imp And.symm And.symm).symm⟩,
      fun ⟨a, b, c, d', h⟩ => ⟨a, b, c, d', (h.imp And.symm And.symm).symm⟩⟩
  · unfold isGoodSlotP
    have h1 := cont_swapXY_disjoint hrd x (Or.inl (show s' - 2 * r + r ≤ s by omega))
    have h2 := cont_swapXY_disjoint hrd x (Or.inl (show s' - r + r ≤ s by omega))
    have h3 := cont_swapXY_disjoint hrd x (Or.inl (show s' + d' - 2 * r + r ≤ s by omega))
    have h4 := cont_swapXY_disjoint hrd x (Or.inl (show s' + d' - r + r ≤ s by omega))
    have h5 := cont_swapXY_disjoint hrd x (Or.inl (show s' + r ≤ s by omega))
    have h6 := cont_swapXY_disjoint hrd x (Or.inl (show s' + d' + r ≤ s by omega))
    simp only [h1, h2, h3, h4, h5, h6]
  · unfold isGoodSlotP
    have h1 := cont_swapXY_disjoint (w := r) hrd x (Or.inr (show s + d + r ≤ s' - 2 * r by omega))
    have h2 := cont_swapXY_disjoint (w := r) hrd x (Or.inr (show s + d + r ≤ s' - r by omega))
    have h3 := cont_swapXY_disjoint (w := r) hrd x (Or.inr (show s + d + r ≤ s' + d' - 2 * r by omega))
    have h4 := cont_swapXY_disjoint (w := r) hrd x (Or.inr (show s + d + r ≤ s' + d' - r by omega))
    have h5 := cont_swapXY_disjoint (w := r) hrd x (Or.inr (show s + d + r ≤ s' by omega))
    have h6 := cont_swapXY_disjoint (w := r) hrd x (Or.inr (show s + d + r ≤ s' + d' by omega))
    simp only [h1, h2, h3, h4, h5, h6]

/-- Disjoint `swapXY` operations commute. -/
private theorem swapXY_comm_disjoint {t s₁ d₁ s₂ d₂ r : ℕ} (h1 : r ≤ d₁) (h2 : r ≤ d₂)
    (hdisj : s₁ + d₁ + r ≤ s₂) (x : Fin t → ℕ) :
    swapXY s₁ d₁ r (swapXY s₂ d₂ r x) = swapXY s₂ d₂ r (swapXY s₁ d₁ r x) := by
  -- Both sides agree on mod 2^(s₁ + d₁ + r) and div 2^(s₁ + d₁ + r)!
  let B := s₁ + d₁ + r
  have hmod : ∀ e, swapXY s₁ d₁ r (swapXY s₂ d₂ r x) e % 2 ^ B =
      swapXY s₂ d₂ r (swapXY s₁ d₁ r x) e % 2 ^ B := by
    intro e
    -- Since B ≤ s₂, swapXY s₂ d₂ r preserves mod 2^B (hence mod 2^s₁ and all cont inside [0, B))
    have h2low : ∀ y : Fin t → ℕ, swapXY s₂ d₂ r y e % 2 ^ B = y e % 2 ^ B := by
      intro y
      have hlo := (swapXY_spec s₂ d₂ r h2 y).1 e
      have hpow : 2 ^ s₂ = 2 ^ B * 2 ^ (s₂ - B) := by rw [← pow_add]; congr 1; omega
      have hstep : ∀ z : ℕ, z % 2 ^ B = (z % 2 ^ s₂) % 2 ^ B := by
        intro z; rw [hpow, Nat.mod_mul_right_mod]
      rw [hstep (swapXY s₂ d₂ r y e), hlo, ← hstep (y e)]
    rw [h2low (swapXY s₁ d₁ r x)]
    -- On the LHS, swapXY s₁ d₁ r y e % 2^B depends only on y e % 2^B!
    have h1mod : ∀ y : Fin t → ℕ, swapXY s₁ d₁ r y e % 2 ^ B =
        assemble s₁ d₁ r (y e % 2 ^ s₁) (y e / 2 ^ (s₁ + d₁) % 2 ^ r)
          (y e / 2 ^ (s₁ + r) % 2 ^ (d₁ - r)) (y e / 2 ^ s₁ % 2 ^ r) 0 := by
      intro y
      have ha : assemble s₁ d₁ r (y e % 2 ^ s₁) (y e / 2 ^ (s₁ + d₁) % 2 ^ r)
          (y e / 2 ^ (s₁ + r) % 2 ^ (d₁ - r)) (y e / 2 ^ s₁ % 2 ^ r) 0 < 2 ^ B := by
        unfold assemble
        have hA : y e % 2 ^ s₁ < 2 ^ s₁ := Nat.mod_lt _ (by positivity)
        have hX : y e / 2 ^ (s₁ + d₁) % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
        have hC : y e / 2 ^ (s₁ + r) % 2 ^ (d₁ - r) < 2 ^ (d₁ - r) := Nat.mod_lt _ (by positivity)
        have hY : y e / 2 ^ s₁ % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
        have hpow : 2 ^ B = 2 ^ s₁ * (2 ^ r * (2 ^ (d₁ - r) * 2 ^ r)) := by
          simp only [B, ← pow_add]; congr 1; omega
        rw [hpow]
        have t1 : y e / 2 ^ s₁ % 2 ^ r + 2 ^ r * 0 < 2 ^ r := by omega
        have t2 : y e / 2 ^ (s₁ + r) % 2 ^ (d₁ - r) + 2 ^ (d₁ - r) * (y e / 2 ^ s₁ % 2 ^ r + 2 ^ r * 0) <
            2 ^ (d₁ - r) * 2 ^ r := by
          have := Nat.mul_le_mul_left (2 ^ (d₁ - r)) t1
          nlinarith
        have t3 : y e / 2 ^ (s₁ + d₁) % 2 ^ r + 2 ^ r *
            (y e / 2 ^ (s₁ + r) % 2 ^ (d₁ - r) + 2 ^ (d₁ - r) * (y e / 2 ^ s₁ % 2 ^ r + 2 ^ r * 0)) <
            2 ^ r * (2 ^ (d₁ - r) * 2 ^ r) := by
          have := Nat.mul_le_mul_left (2 ^ r) t2
          nlinarith
        have := Nat.mul_le_mul_left (2 ^ s₁) t3
        nlinarith
      have hdecomp : swapXY s₁ d₁ r y e =
          assemble s₁ d₁ r (y e % 2 ^ s₁) (y e / 2 ^ (s₁ + d₁) % 2 ^ r)
            (y e / 2 ^ (s₁ + r) % 2 ^ (d₁ - r)) (y e / 2 ^ s₁ % 2 ^ r) 0 +
          2 ^ B * (y e / 2 ^ B) := by
        unfold swapXY assemble
        have hpow : 2 ^ B = 2 ^ s₁ * (2 ^ r * (2 ^ (d₁ - r) * 2 ^ r)) := by
          simp only [B, ← pow_add]; congr 1; omega
        rw [hpow]; ring
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    rw [h1mod (swapXY s₂ d₂ r x), h1mod x]
    have hA : swapXY s₂ d₂ r x e % 2 ^ s₁ = x e % 2 ^ s₁ := by
      have hpow : 2 ^ B = 2 ^ s₁ * 2 ^ (B - s₁) := by rw [← pow_add]; congr 1; simp only [B]; omega
      have hstep : ∀ z : ℕ, z % 2 ^ s₁ = (z % 2 ^ B) % 2 ^ s₁ := fun z => by rw [hpow, Nat.mod_mul_right_mod]
      rw [hstep (swapXY s₂ d₂ r x e), h2low x, ← hstep (x e)]
    have hX := congrFun (cont_swapXY_disjoint h2 x (Or.inl (show s₁ + d₁ + r ≤ s₂ by omega))) e
    have hC := congrFun (cont_swapXY_disjoint h2 x (Or.inl (show s₁ + r + (d₁ - r) ≤ s₂ by omega))) e
    have hY := congrFun (cont_swapXY_disjoint h2 x (Or.inl (show s₁ + r ≤ s₂ by omega))) e
    simp only [cont] at hX hC hY
    rw [hA, hX, hC, hY]
  have hdiv : ∀ e, swapXY s₁ d₁ r (swapXY s₂ d₂ r x) e / 2 ^ B =
      swapXY s₂ d₂ r (swapXY s₁ d₁ r x) e / 2 ^ B := by
    intro e
    have h1hi : ∀ y : Fin t → ℕ, swapXY s₁ d₁ r y e / 2 ^ B = y e / 2 ^ B :=
      fun y => (swapXY_spec s₁ d₁ r h1 y).2.2.1 e
    rw [h1hi (swapXY s₂ d₂ r x)]
    -- swapXY s₂ d₂ r y e / 2^B depends only on y e / 2^B because B ≤ s₂!
    have h2div : ∀ y : Fin t → ℕ, swapXY s₂ d₂ r y e / 2 ^ B =
        assemble (s₂ - B) d₂ r (y e / 2 ^ B % 2 ^ (s₂ - B))
          (y e / 2 ^ (s₂ + d₂) % 2 ^ r) (y e / 2 ^ (s₂ + r) % 2 ^ (d₂ - r))
          (y e / 2 ^ s₂ % 2 ^ r) (y e / 2 ^ (s₂ + d₂ + r)) := by
      intro y
      unfold swapXY assemble
      have hpow : 2 ^ s₂ = 2 ^ B * 2 ^ (s₂ - B) := by rw [← pow_add]; congr 1; omega
      have h1' : (y e % 2 ^ s₂ + 2 ^ s₂ * (y e / 2 ^ (s₂ + d₂) % 2 ^ r + 2 ^ r *
          (y e / 2 ^ (s₂ + r) % 2 ^ (d₂ - r) + 2 ^ (d₂ - r) * (y e / 2 ^ s₂ % 2 ^ r + 2 ^ r * (y e / 2 ^ (s₂ + d₂ + r)))))) / 2 ^ B =
          y e % 2 ^ s₂ / 2 ^ B + 2 ^ (s₂ - B) * (y e / 2 ^ (s₂ + d₂) % 2 ^ r + 2 ^ r *
          (y e / 2 ^ (s₂ + r) % 2 ^ (d₂ - r) + 2 ^ (d₂ - r) * (y e / 2 ^ s₂ % 2 ^ r + 2 ^ r * (y e / 2 ^ (s₂ + d₂ + r))))) := by
        have hp : 2 ^ s₂ * (y e / 2 ^ (s₂ + d₂) % 2 ^ r + 2 ^ r *
          (y e / 2 ^ (s₂ + r) % 2 ^ (d₂ - r) + 2 ^ (d₂ - r) * (y e / 2 ^ s₂ % 2 ^ r + 2 ^ r * (y e / 2 ^ (s₂ + d₂ + r))))) =
          2 ^ B * (2 ^ (s₂ - B) * (y e / 2 ^ (s₂ + d₂) % 2 ^ r + 2 ^ r *
          (y e / 2 ^ (s₂ + r) % 2 ^ (d₂ - r) + 2 ^ (d₂ - r) * (y e / 2 ^ s₂ % 2 ^ r + 2 ^ r * (y e / 2 ^ (s₂ + d₂ + r)))))) := by
          rw [hpow]; ring
        rw [hp, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ B)]
      rw [h1']
      congr 1
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [h2div x, h2div (swapXY s₁ d₁ r x), h1hi x]
    have hX := congrFun (cont_swapXY_disjoint (w := r) h1 x (Or.inr (show B ≤ s₂ + d₂ by omega))) e
    have hC := congrFun (cont_swapXY_disjoint (w := d₂ - r) h1 x (Or.inr (show B ≤ s₂ + r by omega))) e
    have hY := congrFun (cont_swapXY_disjoint (w := r) h1 x (Or.inr (show B ≤ s₂ by omega))) e
    have hH : swapXY s₁ d₁ r x e / 2 ^ (s₂ + d₂ + r) = x e / 2 ^ (s₂ + d₂ + r) := by
      have hpow : 2 ^ (s₂ + d₂ + r) = 2 ^ B * 2 ^ (s₂ + d₂ + r - B) := by rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1hi x]
    simp only [cont] at hX hC hY
    rw [hX, hC, hY, hH]
  funext e
  have e1 := Nat.div_add_mod (swapXY s₁ d₁ r (swapXY s₂ d₂ r x) e) (2 ^ B)
  have e2 := Nat.div_add_mod (swapXY s₂ d₂ r (swapXY s₁ d₁ r x) e) (2 ^ B)
  rw [← e1, ← e2, hmod e, hdiv e]

/-- `swapXY s d r` preserves membership in `bpiece lam n_p` when `s + d + r ≤ lam e` for all `e`. -/
private theorem swapXY_mem_bpiece {t s d r : ℕ} (hrd : r ≤ d) {lam n_p : Fin t → ℕ}
    (hbd : ∀ e, s + d + r ≤ lam e) {x : Fin t → ℕ} (hx : x ∈ bpiece lam n_p) :
    swapXY s d r x ∈ bpiece lam n_p := by
  rw [mem_bpiece] at hx ⊢
  intro e
  have hhi := (swapXY_spec s d r hrd x).2.2.1 e
  have hpow : 2 ^ lam e = 2 ^ (s + d + r) * 2 ^ (lam e - (s + d + r)) := by
    rw [← pow_add]; congr 1; have := hbd e; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, hhi, Nat.div_div_eq_div_mul, ← hpow]
  exact hx e

set_option maxHeartbeats 800000 in
/-- **Paper: D6 §3.2, Lemma `lem:P` on a single long dyadic piece `P = bpiece lam n_p`**:
under hypothesis `(H)` on the window `[i₀, i₀ + lenI) ⊆ [0, min_e lam e)`, for nonzero rational
`θ_e = a_θ e / b` with odd denominator `b ≥ 3`, `b ≤ 2^n`, `n ≥ 2`, forcing width `r` with
`4 W (C₀ + 2)^2 t m ≤ 2^r`, `p₀ = 2 / 2^{6rt}`, and `K * (6r + n) ≤ lenI`,
`‖∑_{x ∈ E ∩ P} e(θ · x)‖ ≤ 2 exp(-K p₀ / 26) |P|`. -/
theorem lem_P_piece {t m W C₀ L r b n K i₀ lenI : ℕ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hW : 1 ≤ W) (hr : 1 ≤ r)
    (c : Fin m → Fin t → ℤ) (hc : ∀ j e, |c j e| ≤ C₀) (hc0 : ∀ j, c j ≠ 0)
    (β : Fin m → ℤ) (k : Fin m → ℕ)
    (lam n_p : Fin t → ℕ)
    (hwindow : ∀ e, i₀ + lenI ≤ lam e)
    (b_H : Fin m → ℤ) (hb_H : ∀ j, b_H j = 0 ∨ b_H j = 1)
    (hH : ∀ j, ∀ i ∈ Finset.Ico i₀ (i₀ + lenI), eps2 (β j) i = b_H j)
    (hpos : ∀ x ∈ bpiece lam n_p, ∀ j, 0 ≤ (W : ℤ) * dotZ (c j) x + β j)
    (hhi : ∀ x ∈ bpiece lam n_p, ∀ j, (W : ℤ) * dotZ (c j) x + β j < 2 ^ L)
    (hr_bound : 4 * W * (C₀ + 2) ^ 2 * t * m ≤ 2 ^ r)
    (a_θ : Fin t → ℤ) (hb3 : 3 ≤ b) (hbodd : Odd b) (hn2 : 2 ≤ n) (hbn : b ≤ 2 ^ n)
    (hθ_nz : ∃ e₀ : Fin t, ¬ ((b : ℤ) ∣ a_θ e₀))
    (hK_fit : K * (6 * r + n) ≤ lenI) :
    let E : (Fin t → ℕ) → Prop :=
      fun x => ∀ j, DigitSums.s ((W : ℤ) * dotZ (c j) x + β j).toNat = k j
    let θ : Fin t → ℝ := fun e => (a_θ e : ℝ) / (b : ℝ)
    let p₀ : ℝ := 2 / (2 : ℝ) ^ (6 * r * t)
    ‖∑ x ∈ (bpiece lam n_p).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ ≤
      2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((bpiece lam n_p).card : ℝ) := by
  intro E θ p₀
  obtain ⟨e₀, he₀⟩ := hθ_nz
  obtain ⟨v₀, hv₀_le, hv₀_nz⟩ := exists_v0 ht c hc0
  let U₀ : Fin t → ℕ := fun e => (C₀ + 2) * v₀ e
  have hU₀_lt : ∀ e, U₀ e + 1 < 2 ^ r := by
    intro e
    have h1 : (C₀ + 2) * v₀ e ≤ (C₀ + 2) * m := Nat.mul_le_mul_left _ (hv₀_le e)
    have h2 : (C₀ + 2) * m + 1 < 4 * W * (C₀ + 2) ^ 2 * t * m := by
      have hcm : 2 ≤ (C₀ + 2) * m := by nlinarith
      have hsq : (C₀ + 2) * m ≤ (C₀ + 2) ^ 2 * m := by
        have : C₀ + 2 ≤ (C₀ + 2) ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right m this
      have hwt : 1 ≤ W * t := by nlinarith
      have hmul : (C₀ + 2) ^ 2 * m ≤ W * t * ((C₀ + 2) ^ 2 * m) := Nat.le_mul_of_pos_left _ hwt
      have heq : 4 * W * (C₀ + 2) ^ 2 * t * m = 4 * (W * t * ((C₀ + 2) ^ 2 * m)) := by ring
      omega
    have := hr_bound
    dsimp only [U₀]; omega
  -- Construct K disjoint slots in [i₀, i₀ + lenI) with doubling lemma distances d_u ∈ [3r, 3r + n)
  let base : Fin K → ℕ := fun u => i₀ + u.1 * (6 * r + n)
  let s_slot : Fin K → ℕ := fun u => base u + 2 * r
  have hd_ex : ∀ u : Fin K, ∃ d : ℕ, 3 * r ≤ d ∧ d < 3 * r + n ∧
      (1 : ℝ) / 8 ≤ distInt (((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ (s_slot u) * θ e₀)) := by
    intro u
    have hcop : IsCoprime ((2 : ℤ) ^ (s_slot u)) (b : ℤ) := by
      have h2b : Nat.Coprime (2 ^ (s_slot u)) b :=
        Nat.Coprime.pow_left (s_slot u) (Nat.coprime_two_left.mpr hbodd)
      exact_mod_cast h2b.isCoprime
    have hndvd' : ¬ ((b : ℤ) ∣ (2 : ℤ) ^ (s_slot u) * a_θ e₀) := fun hdvd =>
      he₀ (hcop.symm.dvd_of_dvd_mul_left hdvd)
    obtain ⟨d, hd1, hd2, hdist⟩ := doubling_lemma_lemP_rat (r := r) hb3 hbodd hn2 hbn hndvd'
    refine ⟨d, hd1, hd2, ?_⟩
    have heq : (((2 : ℤ) ^ (s_slot u) * a_θ e₀ : ℤ) : ℝ) / (b : ℝ) = (2 : ℝ) ^ (s_slot u) * θ e₀ := by
      simp only [θ]; push_cast; ring
    rwa [heq] at hdist
  choose d_slot hd_lo hd_hi hd_dist using hd_ex
  let w_slot : Fin K → ℕ := fun u => d_slot u + 3 * r
  have hslot_ord : ∀ u v : Fin K, u < v → base u + w_slot u ≤ base v := by
    intro u v huv
    have hdu := hd_hi u
    have hlt : u.1 + 1 ≤ v.1 := huv
    simp only [base, w_slot]
    nlinarith
  have hslot_bd : ∀ u : Fin K, ∀ e : Fin t, base u + w_slot u ≤ lam e := by
    intro u e
    have hdu := hd_hi u
    have hu : u.1 + 1 ≤ K := u.2
    have hle : base u + w_slot u ≤ i₀ + lenI := by
      simp only [base, w_slot]; nlinarith
    exact hle.trans (hwindow e)
  -- Define the K commuting involutions ι_u
  let good : Fin K → (Fin t → ℕ) → Bool := fun u x => isGoodSlotP (s_slot u) (d_slot u) r U₀ e₀ x
  let ι : Fin K → (Fin t → ℕ) → (Fin t → ℕ) := fun u x =>
    if good u x then swapXY (s_slot u) (d_slot u) r x else x
  let φ : (Fin t → ℕ) → ℝ := fun x => ∑ e : Fin t, θ e * (x e : ℝ)
  let δ : Fin K → ℝ := fun u => ((2 : ℝ) ^ (d_slot u) - 1) * ((2 : ℝ) ^ (s_slot u) * θ e₀)
  let Δ : Fin K → (Fin t → ℕ) → ℝ := fun u x => φ (ι u x) - φ x
  -- Verify commuting_involution_bound hypotheses
  have hgood_pres : ∀ u v x, good u (ι v x) = good u x := by
    intro u v x
    simp only [ι]
    split_ifs with hgv
    · refine isGoodSlotP_swapXY (hd_lo v) (hd_lo u) (by simp [s_slot]) (by simp [s_slot]) U₀ e₀ x ?_
      rcases lt_trichotomy u v with huv | rfl | hvu
      · right; left
        have := hslot_ord u v huv; simp only [base, s_slot, w_slot] at this ⊢; omega
      · left; exact ⟨rfl, rfl⟩
      · right; right
        have := hslot_ord v u hvu; simp only [base, s_slot, w_slot] at this ⊢; omega
    · rfl
  have hinv : ∀ u x, ι u (ι u x) = x := by
    intro u x
    by_cases hgu : good u x = true
    · have hgu' : good u (ι u x) = true := by rw [hgood_pres, hgu]
      simp only [ι, hgu, ↓reduceIte] at hgu' ⊢
      simp only [hgu', ↓reduceIte]
      exact (swapXY_spec (s_slot u) (d_slot u) r (by have := hd_lo u; omega) x).2.2.2.2.2
    · have hgf : good u x = false := Bool.eq_false_iff.2 hgu
      simp only [ι, hgf, Bool.false_eq_true, ↓reduceIte]
  have hcomm : ∀ u v x, ι u (ι v x) = ι v (ι u x) := by
    intro u v x
    by_cases huv : u = v
    · subst huv; rfl
    · have hguv : good u (ι v x) = good u x := hgood_pres u v x
      have hgvu : good v (ι u x) = good v x := hgood_pres v u x
      cases hgu : good u x <;> cases hgv : good v x
      · simp only [ι, hgu, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [ι, hgu, hgv, Bool.false_eq_true, ↓reduceIte] at hguv ⊢
        simp only [hguv, Bool.false_eq_true, ↓reduceIte]
      · simp only [ι, hgu, hgv, Bool.false_eq_true, ↓reduceIte] at hgvu ⊢
        simp only [hgvu, Bool.false_eq_true, ↓reduceIte]
      · simp only [ι, hgu, hgv, ↓reduceIte] at hguv hgvu ⊢
        simp only [hguv, hgvu, ↓reduceIte]
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact swapXY_comm_disjoint (by have := hd_lo u; omega) (by have := hd_lo v; omega)
            (by have := hslot_ord u v hlt; simp only [base, s_slot, w_slot] at this ⊢; omega) x
        · exact (swapXY_comm_disjoint (by have := hd_lo v; omega) (by have := hd_lo u; omega)
            (by have := hslot_ord v u hgt; simp only [base, s_slot, w_slot] at this ⊢; omega) x).symm
  have hS : ∀ u, ∀ x ∈ (bpiece lam n_p).filter E, ι u x ∈ (bpiece lam n_p).filter E := by
    intro u x hx
    rw [Finset.mem_filter] at hx ⊢
    simp only [ι]
    split_ifs with hgu
    · have hmem : swapXY (s_slot u) (d_slot u) r x ∈ bpiece lam n_p :=
        swapXY_mem_bpiece (by have := hd_lo u; omega)
          (fun e => by have := hslot_bd u e; simp only [base, s_slot, w_slot] at this ⊢; omega) hx.1
      refine ⟨hmem, fun j => ?_⟩
      have hgd : cont x (s_slot u - 2 * r) r = U₀ ∧
          cont x (s_slot u - r) r = U₀ ∧
          cont x (s_slot u + d_slot u - 2 * r) r = U₀ ∧
          cont x (s_slot u + d_slot u - r) r = U₀ ∧
          ((cont x (s_slot u) r = U₀ ∧ cont x (s_slot u + d_slot u) r = Function.update U₀ e₀ (U₀ e₀ + 1)) ∨
           (cont x (s_slot u) r = Function.update U₀ e₀ (U₀ e₀ + 1) ∧ cont x (s_slot u + d_slot u) r = U₀)) := by
        simpa [good, isGoodSlotP] using hgu
      obtain ⟨hlow, hmid, hhigh, hX', hY', _⟩ := swapXY_spec (s_slot u) (d_slot u) r (by have := hd_lo u; omega) x
      have hβ_slot : ∀ kk < d_slot u + 3 * r, eps2 (β j) (s_slot u - 2 * r + kk) = b_H j := by
        intro kk hkk
        apply hH j
        rw [Finset.mem_Ico]
        have hdu := hd_hi u
        have hu := u.2
        have heq : s_slot u - 2 * r = base u := by simp [s_slot]
        rw [heq]; simp only [base]
        constructor <;> nlinarith
      have hds := swap_digit_sum hW (c j) (hc j) v₀ hv₀_le (hv₀_nz j) hr_bound (β j)
        (by simp [s_slot]) (hd_lo u) (hb_H j) hβ_slot x (swapXY (s_slot u) (d_slot u) r x) e₀
        hgd.1 hgd.2.1 hgd.2.2.1 hgd.2.2.2.1 hgd.2.2.2.2 hlow hmid hhigh hX' hY'
        (hpos x hx.1 j) (hhi x hx.1 j) (hpos _ hmem j) (hhi _ hmem j)
      rw [hds, hx.2 j]
    · exact hx
  have hΔinv : ∀ u v x, u ≠ v → Δ u (ι v x) = Δ u x := by
    intro u v x huv
    simp only [Δ, φ]
    have hguv : good u (ι v x) = good u x := hgood_pres u v x
    cases hgu : good u x
    · simp only [ι, hgu, hguv, Bool.false_eq_true, ↓reduceIte, sub_self]
    · simp only [ι, hgu, hguv, ↓reduceIte]
      have hsub_eq : ∀ y : Fin t → ℕ, (∑ e : Fin t, θ e * (swapXY (s_slot u) (d_slot u) r y e : ℝ)) -
          (∑ e : Fin t, θ e * (y e : ℝ)) =
          ∑ e : Fin t, θ e * (((swapXY (s_slot u) (d_slot u) r y e : ℤ) - (y e : ℤ) : ℤ) : ℝ) := by
        intro y; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_; push_cast; ring
      rw [hsub_eq (ι v x), hsub_eq x]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 2
      rw [swapXY_sub (s_slot u) (d_slot u) r (by have := hd_lo u; omega),
        swapXY_sub (s_slot u) (d_slot u) r (by have := hd_lo u; omega)]
      simp only [ι]
      split_ifs with hgv
      · have hdisj : (s_slot u + d_slot u + r ≤ s_slot v) ∨ (s_slot v + d_slot v + r ≤ s_slot u) := by
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · left; have := hslot_ord u v hlt; simp only [base, s_slot, w_slot] at this ⊢; omega
          · right; have := hslot_ord v u hgt; simp only [base, s_slot, w_slot] at this ⊢; omega
        have h1 : cont (swapXY (s_slot v) (d_slot v) r x) (s_slot u + d_slot u) r = cont x (s_slot u + d_slot u) r :=
          cont_swapXY_disjoint (by have := hd_lo v; omega) x (by
            rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
        have h2 : cont (swapXY (s_slot v) (d_slot v) r x) (s_slot u) r = cont x (s_slot u) r :=
          cont_swapXY_disjoint (by have := hd_lo v; omega) x (by
            rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
        have h1e := congrFun h1 e; have h2e := congrFun h2 e
        simp only [cont] at h1e h2e
        rw [h1e, h2e]
      · rfl
  have hΔgood : ∀ u x, (good u x = false → Δ u x = 0) ∧
      (good u x = true → Δ u x = δ u ∨ Δ u x = -δ u) := by
    intro u x
    refine ⟨fun hgf => by simp [Δ, ι, hgf], fun hgt => ?_⟩
    have hgd : (cont x (s_slot u) r = U₀ ∧ cont x (s_slot u + d_slot u) r = Function.update U₀ e₀ (U₀ e₀ + 1)) ∨
        (cont x (s_slot u) r = Function.update U₀ e₀ (U₀ e₀ + 1) ∧ cont x (s_slot u + d_slot u) r = U₀) :=
      (by simpa [good, isGoodSlotP] using hgt : _ ∧ _ ∧ _ ∧ _ ∧ _).2.2.2.2
    obtain ⟨σ, hσ, hsub⟩ := swapXY_sub_good (s_slot u) (d_slot u) r (by have := hd_lo u; omega) x U₀ e₀ hgd
    have hΔ_eq : Δ u x = -(σ : ℝ) * δ u := by
      simp only [Δ, ι, hgt, ↓reduceIte, φ, δ]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ e : Fin t, θ e * (swapXY (s_slot u) (d_slot u) r x e : ℝ) - θ e * (x e : ℝ) =
          if e = e₀ then θ e₀ * ((σ : ℝ) * ((2 : ℝ) ^ (s_slot u) - (2 : ℝ) ^ (s_slot u + d_slot u))) else 0 := by
        intro e
        have hcast : ((swapXY (s_slot u) (d_slot u) r x e : ℤ) - (x e : ℤ) : ℝ) =
            if e = e₀ then (σ : ℝ) * ((2 : ℝ) ^ (s_slot u) - (2 : ℝ) ^ (s_slot u + d_slot u)) else 0 := by
          have := hsub e
          by_cases he : e = e₀
          · simp only [he, ↓reduceIte] at this ⊢; exact_mod_cast this
          · simp only [he, ↓reduceIte] at this ⊢; exact_mod_cast this
        by_cases he : e = e₀
        · subst e
          simp only [↓reduceIte] at hcast ⊢
          have : θ e₀ * (swapXY (s_slot u) (d_slot u) r x e₀ : ℝ) - θ e₀ * (x e₀ : ℝ) =
              θ e₀ * (((swapXY (s_slot u) (d_slot u) r x e₀ : ℤ) - (x e₀ : ℤ) : ℝ)) := by push_cast; ring
          rw [this, hcast]
        · simp only [he, ↓reduceIte] at hcast ⊢
          have : θ e * (swapXY (s_slot u) (d_slot u) r x e : ℝ) - θ e * (x e : ℝ) =
              θ e * (((swapXY (s_slot u) (d_slot u) r x e : ℤ) - (x e : ℤ) : ℝ)) := by push_cast; ring
          rw [this, hcast, mul_zero]
      rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_ite_eq', ite_eq_left_iff.2 (fun h => (h (Finset.mem_univ e₀)).elim), pow_add]
      ring
    rcases hσ with rfl | rfl
    · right; rw [hΔ_eq]; push_cast; ring
    · left; rw [hΔ_eq]; push_cast; ring
  -- Step 1: Orbit-averaging bound ≤ ∑_{x ∈ P} cos(π/8)^{G(x)}
  have horbit := commuting_involution_bound ((bpiece lam n_p).filter E) ι φ good δ Δ
    hS hinv hcomm (fun _ _ => by simp [Δ]) hΔinv hΔgood
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_le1 : Real.cos (Real.pi / 8) ≤ 1 := Real.cos_le_one _
  have hstep1 : ‖∑ x ∈ (bpiece lam n_p).filter E, D6Section36.ee (φ x)‖ ≤
      ∑ x ∈ bpiece lam n_p,
        Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => good u x = true)).card) := by
    refine horbit.trans ?_
    have h1 : ∑ x ∈ (bpiece lam n_p).filter E,
        (∏ u : Fin K, if good u x then |Real.cos (Real.pi * δ u)| else 1) ≤
        ∑ x ∈ (bpiece lam n_p).filter E,
          Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => good u x = true)).card) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hprod_eq : Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => good u x = true)).card) =
          ∏ u : Fin K, if good u x then Real.cos (Real.pi / 8) else 1 := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [hprod_eq]
      refine prod_le_prod_real Finset.univ _ _ (fun u _ => by split_ifs <;> positivity) fun u _ => ?_
      split_ifs
      · exact abs_cos_pi_le_cos_pi_div_eight (hd_dist u)
      · exact le_rfl
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => pow_nonneg hcos_nn _))
  -- Step 2: Group by good-slot indicator mask s : Fin K → Bool and apply product factorization
  have hP_pos : (0 : ℝ) < ((bpiece lam n_p).card : ℝ) := by
    have hc : (bpiece lam n_p).card = ∏ e : Fin t, 2 ^ lam e := by
      unfold bpiece dyad; rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun e _ => ?_; rw [Nat.card_Ico, mul_add, mul_one, Nat.add_sub_cancel_left]
    rw [hc]; positivity
  have hprob_mask : ∀ s : Fin K → Bool,
      (((bpiece lam n_p).filter (fun x => (fun u => good u x) = s)).card : ℝ) / ((bpiece lam n_p).card : ℝ) =
      ∏ u : Fin K, if s u then p₀ else 1 - p₀ := by
    intro s
    have hcard_sum : (((bpiece lam n_p).filter (fun x => (fun u => good u x) = s)).card : ℝ) =
        ∑ x ∈ bpiece lam n_p, ∏ u : Fin K,
          if isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ (cont x (base u) (w_slot u)) = s u then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hpeq : (∏ u : Fin K,
          if isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ (cont x (base u) (w_slot u)) = s u then (1 : ℝ) else 0) =
          if ∀ u : Fin K, good u x = s u then 1 else 0 := by
        have heq_u : ∀ u : Fin K,
            isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ (cont x (base u) (w_slot u)) = good u x := by
          intro u
          have := isGoodSlotP_eq_cont (s := s_slot u) (d := d_slot u) (r := r)
            (by simp [s_slot]) (hd_lo u) U₀ e₀ x
          have hsub : s_slot u - 2 * r = base u := by simp [s_slot]
          rw [hsub] at this
          exact this.symm
        simp_rw [heq_u]
        by_cases h : ∀ u : Fin K, good u x = s u
        · simp [h]
        · simp only [h, ↓reduceIte]
          push Not at h
          obtain ⟨u, hu⟩ := h
          exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])
      rw [hpeq]
      by_cases h : (fun u => good u x) = s
      · have h' : ∀ u, good u x = s u := congrFun h
        simp [h']
      · have h' : ¬ ∀ u, good u x = s u := fun hall => h (funext hall)
        simp [h, h']
    rw [hcard_sum, prod_slot_avg_bpiece lam n_p base w_slot hslot_ord hslot_bd
      (fun u v => if isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ v = s u then (1 : ℝ) else 0)]
    refine Finset.prod_congr rfl fun u _ => ?_
    cases hsu : s u
    · -- s u = false: complement of goodSlotP_prob
      have hcomp : ∀ v : Fin t → ℕ,
          (if isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ v = false then (1 : ℝ) else 0) =
          1 - (if isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ v = true then (1 : ℝ) else 0) := by
        intro v; cases isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ v <;> norm_num
      simp_rw [hcomp, Finset.sum_sub_distrib, sub_div]
      have htot : (∑ _v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w_slot u)), (1 : ℝ)) /
          (2 : ℝ) ^ (t * w_slot u) = 1 := by
        simp only [Finset.sum_const, Fintype.card_piFinset, Finset.card_range, nsmul_eq_mul, mul_one,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; rw [← pow_mul, mul_comm]
        exact div_self (by positivity)
      rw [htot]
      have hp := goodSlotP_prob hr (hd_lo u) U₀ e₀ hU₀_lt
      have heq1 : (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w_slot u)),
          if isGoodSlotP (2 * r) (d_slot u) r U₀ e₀ v = true then (1 : ℝ) else 0) /
          (2 : ℝ) ^ (t * w_slot u) = p₀ := by simpa [w_slot, p₀] using hp
      rw [heq1]; simp
    · -- s u = true
      have hp := goodSlotP_prob hr (hd_lo u) U₀ e₀ hU₀_lt
      simpa [w_slot, p₀] using hp
  -- Step 3: Split over G(s) ≤ K p₀ / 2 (Chernoff) vs G(s) > K p₀ / 2 (cos(π/8) ≤ exp(-1/13))
  have hp0_nn : 0 ≤ p₀ := by positivity
  have hp0_le1 : p₀ ≤ 1 := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (6 * r * t) := by
      have : 1 ≤ 6 * r * t := by nlinarith
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (6 * r * t) from Nat.pow_le_pow_right (by norm_num) this)
    dsimp only [p₀]
    exact (div_le_one (by positivity)).2 h1
  have havg_bound : (∑ x ∈ bpiece lam n_p,
      Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => good u x = true)).card)) /
      ((bpiece lam n_p).card : ℝ) ≤ 2 * Real.exp (-(K : ℝ) * p₀ / 26) := by
    -- Fiberwise sum over mask s : Fin K → Bool
    have hfib : (∑ x ∈ bpiece lam n_p,
        Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => good u x = true)).card)) =
        ∑ s : Fin K → Bool,
          (((bpiece lam n_p).filter (fun x => (fun u => good u x) = s)).card : ℝ) *
            Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x u => good u x) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hconst : ∀ x ∈ (bpiece lam n_p).filter (fun x => (fun u => good u x) = s),
          Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => good u x = true)).card) =
          Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) := by
        intro x hx
        have hs := (Finset.mem_filter.1 hx).2
        simp only [← hs]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hfib, Finset.sum_div]
    have hrew : ∀ s : Fin K → Bool,
        (((bpiece lam n_p).filter (fun x => (fun u => good u x) = s)).card : ℝ) *
          Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) /
          ((bpiece lam n_p).card : ℝ) =
        (∏ u : Fin K, if s u then p₀ else 1 - p₀) *
          Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) := by
      intro s; rw [mul_div_right_comm, hprob_mask s]
    simp_rw [hrew]
    set SmallMask := Finset.univ.filter (fun s : Fin K → Bool =>
      ((Finset.univ.filter (fun u : Fin K => s u = true)).card : ℝ) ≤ (K : ℝ) * p₀ / 2)
    set BigMask := Finset.univ.filter (fun s : Fin K → Bool =>
      ¬ (((Finset.univ.filter (fun u : Fin K => s u = true)).card : ℝ) ≤ (K : ℝ) * p₀ / 2))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin K → Bool => ((Finset.univ.filter (fun u : Fin K => s u = true)).card : ℝ) ≤ (K : ℝ) * p₀ / 2)]
    have hSmall : ∑ s ∈ SmallMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀) *
        Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) ≤
        Real.exp (-(K : ℝ) * p₀ / 26) := by
      have h1 : ∑ s ∈ SmallMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀) *
          Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) ≤
          ∑ s ∈ SmallMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hpr_nn : 0 ≤ ∏ u : Fin K, if s u then p₀ else 1 - p₀ :=
          Finset.prod_nonneg fun u _ => by split_ifs <;> linarith
        exact mul_le_of_le_one_right hpr_nn (pow_le_one₀ hcos_nn hcos_le1)
      have h2 := chernoff_lower_tail_half K hp0_nn hp0_le1
      have h3 : Real.exp (-(K : ℝ) * p₀ / 8) ≤ Real.exp (-(K : ℝ) * p₀ / 26) := by
        apply Real.exp_le_exp.2
        have hKp : 0 ≤ (K : ℝ) * p₀ := by positivity
        linarith
      exact (h1.trans h2).trans h3
    have hBig : ∑ s ∈ BigMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀) *
        Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) ≤
        Real.exp (-(K : ℝ) * p₀ / 26) := by
      have h1 : ∑ s ∈ BigMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀) *
          Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) ≤
          ∑ s ∈ BigMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀) * Real.exp (-(K : ℝ) * p₀ / 26) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hpr_nn : 0 ≤ ∏ u : Fin K, if s u then p₀ else 1 - p₀ :=
          Finset.prod_nonneg fun u _ => by split_ifs <;> linarith
        refine mul_le_mul_of_nonneg_left ?_ hpr_nn
        have hgt : (K : ℝ) * p₀ / 2 < ((Finset.univ.filter (fun u : Fin K => s u = true)).card : ℝ) := by
          have := (Finset.mem_filter.1 hs).2; linarith
        calc Real.cos (Real.pi / 8) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card)
            ≤ Real.exp (-1 / 13) ^ ((Finset.univ.filter (fun u : Fin K => s u = true)).card) :=
              pow_le_pow_left₀ hcos_nn cos_pi_div_eight_bound _
          _ = Real.exp (((Finset.univ.filter (fun u : Fin K => s u = true)).card : ℝ) * (-1 / 13)) := by
              rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp (-(K : ℝ) * p₀ / 26) := by
              apply Real.exp_le_exp.2; linarith
      have hsum_prob : ∑ s : Fin K → Bool, (∏ u : Fin K, if s u then p₀ else 1 - p₀) = 1 := by
        have h := Fintype.prod_sum (fun (_u : Fin K) (b : Bool) => if b then p₀ else 1 - p₀)
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel, Finset.prod_const_one] at h
        exact h.symm
      have h2 : ∑ s ∈ BigMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀) ≤ 1 := by
        calc ∑ s ∈ BigMask, (∏ u : Fin K, if s u then p₀ else 1 - p₀)
            ≤ ∑ s : Fin K → Bool, (∏ u : Fin K, if s u then p₀ else 1 - p₀) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ BigMask) ?_
              intro mask _ _
              exact Finset.prod_nonneg fun u _ => by split_ifs <;> linarith
          _ = 1 := hsum_prob
      rw [← Finset.sum_mul] at h1
      exact h1.trans (mul_le_of_le_one_left (Real.exp_pos _).le h2)
    linarith
  exact hstep1.trans ((div_le_iff₀ hP_pos).1 havg_bound)

/-- Partition of `box a M` into `shortPart a M Λ` and disjoint long pieces `bpiece`. -/
private theorem box_partition_long_pieces {t : ℕ} (a M : Fin t → ℕ) (Λ : ℕ) :
    let Pset := (Fintype.piFinset fun e : Fin t => (dpieces (a e) (a e + M e)).toFinset).filter
      (fun p => ∀ e, Λ ≤ (p e).1)
    (box a M \ shortPart a M Λ) =
      Pset.biUnion (fun p => bpiece (fun e => (p e).1) (fun e => (p e).2)) ∧
    Set.PairwiseDisjoint (Pset : Set (Fin t → ℕ × ℕ))
      (fun p => bpiece (fun e => (p e).1) (fun e => (p e).2)) := by
  intro Pset
  have huniq : ∀ (e : Fin t) (y : ℕ), y ∈ Finset.Ico (a e) (a e + M e) →
      ∃! p ∈ (dpieces (a e) (a e + M e)).toFinset, y ∈ dyad p := by
    intro e y hy
    have hcnt := dpieces_count (a e) (a e + M e) y
    have hy' : a e ≤ y ∧ y < a e + M e := Finset.mem_Ico.1 hy
    simp only [hy'] at hcnt
    have hlen : ((dpieces (a e) (a e + M e)).filter (fun p => decide (y ∈ dyad p))).length = 1 := hcnt
    obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.1 hlen
    have hp_mem : p ∈ (dpieces (a e) (a e + M e)).filter (fun p => decide (y ∈ dyad p)) := by
      rw [hp_eq]; exact List.mem_singleton_self p
    rw [List.mem_filter] at hp_mem
    refine ⟨p, ⟨List.mem_toFinset.2 hp_mem.1, of_decide_eq_true hp_mem.2⟩, ?_⟩
    intro q ⟨hq1, hq2⟩
    have hq_mem : q ∈ (dpieces (a e) (a e + M e)).filter (fun p => decide (y ∈ dyad p)) :=
      List.mem_filter.2 ⟨List.mem_toFinset.1 hq1, decide_eq_true hq2⟩
    rw [hp_eq, List.mem_singleton] at hq_mem
    exact hq_mem
  have hsub_Ico : ∀ (e : Fin t) (p : ℕ × ℕ), p ∈ (dpieces (a e) (a e + M e)).toFinset →
      dyad p ⊆ Finset.Ico (a e) (a e + M e) := by
    intro e p hp y hy
    by_contra hnot
    have hcnt := dpieces_count (a e) (a e + M e) y
    have hnot' : ¬ (a e ≤ y ∧ y < a e + M e) := by simpa [Finset.mem_Ico] using hnot
    simp only [hnot', ↓reduceIte] at hcnt
    have hpos : 0 < ((dpieces (a e) (a e + M e)).filter (fun q => decide (y ∈ dyad q))).length :=
      List.length_pos_iff_exists_mem.2 ⟨p, List.mem_filter.2 ⟨List.mem_toFinset.1 hp, decide_eq_true hy⟩⟩
    omega
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Pset, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hxB, hxNotShort⟩
      have hxIco : ∀ e, x e ∈ Finset.Ico (a e) (a e + M e) := Fintype.mem_piFinset.1 hxB
      choose p hp_mem hp_uniq using fun e => huniq e (x e) (hxIco e)
      refine ⟨p, ⟨fun e => (hp_mem e).1, fun e => ?_⟩, ?_⟩
      · by_contra hlt
        push Not at hlt
        apply hxNotShort
        exact Finset.mem_filter.2 ⟨hxB, e, p e, List.mem_toFinset.1 (hp_mem e).1, hlt, (hp_mem e).2⟩
      · exact Fintype.mem_piFinset.2 fun e => (hp_mem e).2
    · rintro ⟨p, ⟨hp_in, hp_long⟩, hxP⟩
      have hxB : x ∈ box a M :=
        Fintype.mem_piFinset.2 fun e => hsub_Ico e (p e) (hp_in e) (Fintype.mem_piFinset.1 hxP e)
      refine ⟨hxB, fun hshort => ?_⟩
      obtain ⟨_, e, q, hq_in, hq_lt, hxq⟩ := Finset.mem_filter.1 hshort
      have hxe := Fintype.mem_piFinset.1 hxB e
      obtain ⟨_, _, hq_uniq⟩ := huniq e (x e) hxe
      have hqp : q = p e := (hq_uniq q ⟨List.mem_toFinset.2 hq_in, hxq⟩).trans
        (hq_uniq (p e) ⟨hp_in e, Fintype.mem_piFinset.1 hxP e⟩).symm
      rw [hqp] at hq_lt
      have := hp_long e
      omega
  · intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxp hxq
    apply hpq
    funext e
    have hpe := (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hp).1) e
    have hqe := (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hq).1) e
    have hxpe := Fintype.mem_piFinset.1 hxp e
    have hxqe := Fintype.mem_piFinset.1 hxq e
    have hxe := hsub_Ico e (p e) hpe hxpe
    obtain ⟨_, _, hq_uniq⟩ := huniq e (x e) hxe
    exact (hq_uniq (p e) ⟨hpe, hxpe⟩).trans (hq_uniq (q e) ⟨hqe, hxqe⟩).symm

/-- **Paper: D6 §3.2, Lemma `lem:P` on a box `B = box a M` (whole lemma)**:
under `(H)` on `B` (`[i₀, i₀ + lenI) ⊆ [0, Λ)` with `lenI ≥ L/8` and `2^(Λ + L/8) ≤ Mmin`),
for nonzero rational `θ_e = a_θ e / b` (`Odd b`, `3 ≤ b`, `b ≤ 2^n`, `2 ≤ n`),
`r` with `4 W (C₀ + 2)^2 t m ≤ 2^r`, `p₀ = 2 / 2^{6rt}`, and `K * (6r + n) ≤ lenI`:
`‖(∑_{x ∈ E ∩ B} e(θ · x)) / |B|‖ ≤ 2 exp(-K p₀ / 26) + t · 2^{3 - L/8}`. -/
theorem lem_P_box {t m W C₀ L r b n K i₀ lenI Λ Mmin : ℕ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hW : 1 ≤ W) (hr : 1 ≤ r)
    (c : Fin m → Fin t → ℤ) (hc : ∀ j e, |c j e| ≤ C₀) (hc0 : ∀ j, c j ≠ 0)
    (β : Fin m → ℤ) (k : Fin m → ℕ)
    (a M : Fin t → ℕ) (hMmin : ∀ e, Mmin ≤ M e) (hMpos : 1 ≤ Mmin)
    (hΛ : 2 ^ (Λ + L / 8) ≤ Mmin)
    (hI_sub : i₀ + lenI ≤ Λ)
    (b_H : Fin m → ℤ) (hb_H : ∀ j, b_H j = 0 ∨ b_H j = 1)
    (hH : ∀ j, ∀ i ∈ Finset.Ico i₀ (i₀ + lenI), eps2 (β j) i = b_H j)
    (hpos : ∀ x ∈ box a M, ∀ j, 0 ≤ (W : ℤ) * dotZ (c j) x + β j)
    (hhi : ∀ x ∈ box a M, ∀ j, (W : ℤ) * dotZ (c j) x + β j < 2 ^ L)
    (hr_bound : 4 * W * (C₀ + 2) ^ 2 * t * m ≤ 2 ^ r)
    (a_θ : Fin t → ℤ) (hb3 : 3 ≤ b) (hbodd : Odd b) (hn2 : 2 ≤ n) (hbn : b ≤ 2 ^ n)
    (hθ_nz : ∃ e₀ : Fin t, ¬ ((b : ℤ) ∣ a_θ e₀))
    (hK_fit : K * (6 * r + n) ≤ lenI) :
    let E : (Fin t → ℕ) → Prop :=
      fun x => ∀ j, DigitSums.s ((W : ℤ) * dotZ (c j) x + β j).toNat = k j
    let θ : Fin t → ℝ := fun e => (a_θ e : ℝ) / (b : ℝ)
    let p₀ : ℝ := 2 / (2 : ℝ) ^ (6 * r * t)
    ‖(∑ x ∈ (box a M).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))) / ((box a M).card : ℝ)‖ ≤
      2 * Real.exp (-(K : ℝ) * p₀ / 26) + (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
  intro E θ p₀
  have hB_pos : (0 : ℝ) < ((box a M).card : ℝ) := by
    rw [card_box]
    have : 0 < ∏ e : Fin t, M e := Finset.prod_pos fun e _ => by have := hMmin e; omega
    exact_mod_cast this
  obtain ⟨hpart, hdisj⟩ := box_partition_long_pieces a M Λ
  set Pset := (Fintype.piFinset fun e : Fin t => (dpieces (a e) (a e + M e)).toFinset).filter
    (fun p => ∀ e, Λ ≤ (p e).1)
  have hshort_sub : shortPart a M Λ ⊆ box a M := Finset.filter_subset _ _
  have hsplit_sum :
      ∑ x ∈ (box a M).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)) =
      (∑ x ∈ (shortPart a M Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))) +
      ∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
        D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)) := by
    have hdisj_sb : Disjoint (shortPart a M Λ) (box a M \ shortPart a M Λ) := disjoint_sdiff_self_right
    have hunion : box a M = shortPart a M Λ ∪ (box a M \ shortPart a M Λ) :=
      (Finset.union_sdiff_of_subset hshort_sub).symm
    have hf_union : (box a M).filter E =
        (shortPart a M Λ).filter E ∪ (box a M \ shortPart a M Λ).filter E := by
      conv_lhs => rw [hunion]; rw [Finset.filter_union]
    rw [hf_union, Finset.sum_union (hdisj_sb.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    rw [hpart, Finset.filter_biUnion]
    exact Finset.sum_biUnion (fun p hp q hq hpq =>
      (hdisj hp hq hpq).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hnorm_short : ‖∑ x ∈ (shortPart a M Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ ≤
      ((shortPart a M Λ).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hee1 : ∀ x : Fin t → ℕ, ‖D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ = 1 := by
      intro x; unfold D6Section36.ee
      set r_x : ℝ := ∑ e : Fin t, θ e * (x e : ℝ)
      have heq : 2 * ↑Real.pi * Complex.I * (r_x : ℂ) = ((2 * Real.pi * r_x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    simp_rw [hee1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_filter_le (shortPart a M Λ) E
  have hnorm_long : ‖∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
      D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ ≤
      2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((box a M).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hpiece_le : ∀ p ∈ Pset,
        ‖∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
            D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ ≤
          2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) := by
      intro p hp
      have hp_long : ∀ e, Λ ≤ (p e).1 := (Finset.mem_filter.1 hp).2
      have hp_sub : bpiece (fun e => (p e).1) (fun e => (p e).2) ⊆ box a M := by
        intro x hx
        have : x ∈ box a M \ shortPart a M Λ := by
          rw [hpart]; exact Finset.mem_biUnion.2 ⟨p, hp, hx⟩
        exact (Finset.mem_sdiff.1 this).1
      exact lem_P_piece ht hm hW hr c hc hc0 β k (fun e => (p e).1) (fun e => (p e).2)
        (fun e => hI_sub.trans (hp_long e)) b_H hb_H hH
        (fun x hx => hpos x (hp_sub hx)) (fun x hx => hhi x (hp_sub hx))
        hr_bound a_θ hb3 hbodd hn2 hbn hθ_nz hK_fit
    calc ∑ p ∈ Pset, ‖∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
            D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖
        ≤ ∑ p ∈ Pset, 2 * Real.exp (-(K : ℝ) * p₀ / 26) *
            ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) :=
          Finset.sum_le_sum hpiece_le
      _ = 2 * Real.exp (-(K : ℝ) * p₀ / 26) *
            ∑ p ∈ Pset, ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((box a M).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard_eq : (∑ p ∈ Pset, (bpiece (fun e => (p e).1) (fun e => (p e).2)).card) =
              (box a M \ shortPart a M Λ).card := by
            rw [hpart, Finset.card_biUnion hdisj]
          have hle : (box a M \ shortPart a M Λ).card ≤ (box a M).card :=
            Finset.card_le_card Finset.sdiff_subset
          have : ∑ p ∈ Pset, ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) =
              ((box a M \ shortPart a M Λ).card : ℝ) := by exact_mod_cast hcard_eq
          rw [this]; exact_mod_cast hle
  have hshort_div : ((shortPart a M Λ).card : ℝ) / ((box a M).card : ℝ) ≤
      (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
    have hsc := shortPart_card a M Λ hMmin
    have hscR : ((shortPart a M Λ).card : ℝ) * (Mmin : ℝ) ≤
        (t : ℝ) * (2 : ℝ) ^ (Λ + 1) * ((box a M).card : ℝ) := by exact_mod_cast hsc
    have hMmin_pos : (0 : ℝ) < (Mmin : ℝ) := by exact_mod_cast (by omega : 0 < Mmin)
    have h1 : ((shortPart a M Λ).card : ℝ) / ((box a M).card : ℝ) ≤
        (t : ℝ) * (2 : ℝ) ^ (Λ + 1) / (Mmin : ℝ) := by
      rw [div_le_div_iff₀ hB_pos hMmin_pos]; linarith
    have h2 : (2 : ℝ) ^ (Λ + L / 8) ≤ (Mmin : ℝ) := by exact_mod_cast hΛ
    have h3 : (2 : ℝ) ^ (Λ + 1) / (Mmin : ℝ) ≤ (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
      have hpow1 : (2 : ℝ) ^ (Λ + 1) / (2 : ℝ) ^ (Λ + L / 8) = (2 : ℝ) ^ ((1 : ℤ) - (L / 8 : ℕ)) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
      have hle1 : (2 : ℝ) ^ (Λ + 1) / (Mmin : ℝ) ≤ (2 : ℝ) ^ (Λ + 1) / (2 : ℝ) ^ (Λ + L / 8) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h2
      have hle2 : (2 : ℝ) ^ ((1 : ℤ) - (L / 8 : ℕ)) ≤ (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      exact (hle1.trans hpow1.le).trans hle2
    calc ((shortPart a M Λ).card : ℝ) / ((box a M).card : ℝ)
        ≤ (t : ℝ) * (2 : ℝ) ^ (Λ + 1) / (Mmin : ℝ) := h1
      _ = (t : ℝ) * ((2 : ℝ) ^ (Λ + 1) / (Mmin : ℝ)) := by ring
      _ ≤ (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsplit_sum]
  have htri := norm_add_le
    (∑ x ∈ (shortPart a M Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)))
    (∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
      D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)))
  calc ‖(∑ x ∈ (shortPart a M Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))) +
          ∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
            D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ / ((box a M).card : ℝ)
      ≤ (((shortPart a M Λ).card : ℝ) +
          2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((box a M).card : ℝ)) / ((box a M).card : ℝ) :=
        div_le_div_of_nonneg_right (htri.trans (add_le_add hnorm_short hnorm_long)) hB_pos.le
    _ = ((shortPart a M Λ).card : ℝ) / ((box a M).card : ℝ) + 2 * Real.exp (-(K : ℝ) * p₀ / 26) := by
        rw [add_div, mul_div_cancel_right₀ _ hB_pos.ne']
    _ ≤ 2 * Real.exp (-(K : ℝ) * p₀ / 26) + (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
        linarith

/-- **Paper: D6 §3.2, Lemma `lem:P` on the aligned sub-box `B° = boxCirc D a M` (whole lemma)**:
the exact same bound `|Ê°(θ)| ≤ 2 exp(-K p₀ / 26) + t · 2^{3 - L/8}` holds on `B° ⊂ B`
(where `D = 2^{L₁} ≥ 2`, `D² ≤ Mmin`, so every side of `B°` is at least `Mmin / 2`). -/
theorem lem_P_boxCirc {t m W C₀ L r b n K i₀ lenI Λ Mmin D : ℕ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hW : 1 ≤ W) (hr : 1 ≤ r)
    (c : Fin m → Fin t → ℤ) (hc : ∀ j e, |c j e| ≤ C₀) (hc0 : ∀ j, c j ≠ 0)
    (β : Fin m → ℤ) (k : Fin m → ℕ)
    (a M : Fin t → ℕ) (hMmin : ∀ e, Mmin ≤ M e)
    (hD2 : 2 ≤ D) (hDM : D * D ≤ Mmin)
    (hΛ : 2 ^ (Λ + L / 8) ≤ Mmin)
    (hI_sub : i₀ + lenI ≤ Λ)
    (b_H : Fin m → ℤ) (hb_H : ∀ j, b_H j = 0 ∨ b_H j = 1)
    (hH : ∀ j, ∀ i ∈ Finset.Ico i₀ (i₀ + lenI), eps2 (β j) i = b_H j)
    (hpos : ∀ x ∈ box a M, ∀ j, 0 ≤ (W : ℤ) * dotZ (c j) x + β j)
    (hhi : ∀ x ∈ box a M, ∀ j, (W : ℤ) * dotZ (c j) x + β j < 2 ^ L)
    (hr_bound : 4 * W * (C₀ + 2) ^ 2 * t * m ≤ 2 ^ r)
    (a_θ : Fin t → ℤ) (hb3 : 3 ≤ b) (hbodd : Odd b) (hn2 : 2 ≤ n) (hbn : b ≤ 2 ^ n)
    (hθ_nz : ∃ e₀ : Fin t, ¬ ((b : ℤ) ∣ a_θ e₀))
    (hK_fit : K * (6 * r + n) ≤ lenI) :
    let E : (Fin t → ℕ) → Prop :=
      fun x => ∀ j, DigitSums.s ((W : ℤ) * dotZ (c j) x + β j).toNat = k j
    let θ : Fin t → ℝ := fun e => (a_θ e : ℝ) / (b : ℝ)
    let p₀ : ℝ := 2 / (2 : ℝ) ^ (6 * r * t)
    ‖(∑ x ∈ (boxCirc D a M).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))) / ((boxCirc D a M).card : ℝ)‖ ≤
      2 * Real.exp (-(K : ℝ) * p₀ / 26) + (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
  intro E θ p₀
  have hDpos : 0 < D := by omega
  have hMmin4 : 4 ≤ Mmin := by nlinarith
  -- Express boxCirc D a M as box a° M°
  let a' : Fin t → ℕ := fun e => D * loB D (a e)
  let M' : Fin t → ℕ := fun e => D * (hiB D (a e) (M e) - loB D (a e))
  have hbox_eq : boxCirc D a M = D6Phase1.box a' M' := rfl
  have hM'_ge : ∀ e, Mmin / 2 ≤ M' e := by
    intro e
    obtain ⟨l1, l2⟩ := loB_facts hDpos (a e)
    obtain ⟨h1, h2⟩ := hiB_facts hDpos (a e) (M e)
    have hMe : Mmin ≤ M e := hMmin e
    have h4D : 4 * D ≤ M e + 4 := by
      by_cases hD4 : 4 ≤ D
      · have : 4 * D ≤ D * D := Nat.mul_le_mul_right D hD4
        omega
      · have : D = 2 ∨ D = 3 := by omega
        rcases this with rfl | rfl <;> nlinarith
    dsimp only [M']
    rw [Nat.mul_sub_left_distrib]
    omega
  have hsub : box a' M' ⊆ box a M := by
    rw [← hbox_eq]; exact boxCirc_subset hDpos a M
  rw [hbox_eq]
  -- Apply lem_P_box directly, noting Mmin / 2 ≥ 2^(Λ + L/8 - 1) gives t · 2^(2 - L/8) ≤ t · 2^(3 - L/8)!
  have hB'_pos : (0 : ℝ) < ((box a' M').card : ℝ) := by
    rw [card_box]
    have : 0 < ∏ e : Fin t, M' e := Finset.prod_pos fun e _ => by have := hM'_ge e; omega
    exact_mod_cast this
  obtain ⟨hpart, hdisj⟩ := box_partition_long_pieces a' M' Λ
  set Pset := (Fintype.piFinset fun e : Fin t => (dpieces (a' e) (a' e + M' e)).toFinset).filter
    (fun p => ∀ e, Λ ≤ (p e).1)
  have hshort_sub : shortPart a' M' Λ ⊆ box a' M' := Finset.filter_subset _ _
  have hsplit_sum :
      ∑ x ∈ (box a' M').filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)) =
      (∑ x ∈ (shortPart a' M' Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))) +
      ∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
        D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)) := by
    have hdisj_sb : Disjoint (shortPart a' M' Λ) (box a' M' \ shortPart a' M' Λ) := disjoint_sdiff_self_right
    have hunion : box a' M' = shortPart a' M' Λ ∪ (box a' M' \ shortPart a' M' Λ) :=
      (Finset.union_sdiff_of_subset hshort_sub).symm
    have hf_union : (box a' M').filter E =
        (shortPart a' M' Λ).filter E ∪ (box a' M' \ shortPart a' M' Λ).filter E := by
      conv_lhs => rw [hunion]; rw [Finset.filter_union]
    rw [hf_union, Finset.sum_union (hdisj_sb.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    rw [hpart, Finset.filter_biUnion]
    exact Finset.sum_biUnion (fun p hp q hq hpq =>
      (hdisj hp hq hpq).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hnorm_short : ‖∑ x ∈ (shortPart a' M' Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ ≤
      ((shortPart a' M' Λ).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hee1 : ∀ x : Fin t → ℕ, ‖D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ = 1 := by
      intro x; unfold D6Section36.ee
      set r_x : ℝ := ∑ e : Fin t, θ e * (x e : ℝ)
      have heq : 2 * ↑Real.pi * Complex.I * (r_x : ℂ) = ((2 * Real.pi * r_x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    simp_rw [hee1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_filter_le (shortPart a' M' Λ) E
  have hnorm_long : ‖∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
      D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ ≤
      2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((box a' M').card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hpiece_le : ∀ p ∈ Pset,
        ‖∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
            D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ ≤
          2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) := by
      intro p hp
      have hp_long : ∀ e, Λ ≤ (p e).1 := (Finset.mem_filter.1 hp).2
      have hp_sub : bpiece (fun e => (p e).1) (fun e => (p e).2) ⊆ box a M := by
        intro x hx
        have : x ∈ box a' M' \ shortPart a' M' Λ := by
          rw [hpart]; exact Finset.mem_biUnion.2 ⟨p, hp, hx⟩
        exact hsub (Finset.mem_sdiff.1 this).1
      exact lem_P_piece ht hm hW hr c hc hc0 β k (fun e => (p e).1) (fun e => (p e).2)
        (fun e => hI_sub.trans (hp_long e)) b_H hb_H hH
        (fun x hx => hpos x (hp_sub hx)) (fun x hx => hhi x (hp_sub hx))
        hr_bound a_θ hb3 hbodd hn2 hbn hθ_nz hK_fit
    calc ∑ p ∈ Pset, ‖∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
            D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖
        ≤ ∑ p ∈ Pset, 2 * Real.exp (-(K : ℝ) * p₀ / 26) *
            ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) :=
          Finset.sum_le_sum hpiece_le
      _ = 2 * Real.exp (-(K : ℝ) * p₀ / 26) *
            ∑ p ∈ Pset, ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((box a' M').card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcard_eq : (∑ p ∈ Pset, (bpiece (fun e => (p e).1) (fun e => (p e).2)).card) =
              (box a' M' \ shortPart a' M' Λ).card := by
            rw [hpart, Finset.card_biUnion hdisj]
          have hle : (box a' M' \ shortPart a' M' Λ).card ≤ (box a' M').card :=
            Finset.card_le_card Finset.sdiff_subset
          have : ∑ p ∈ Pset, ((bpiece (fun e => (p e).1) (fun e => (p e).2)).card : ℝ) =
              ((box a' M' \ shortPart a' M' Λ).card : ℝ) := by exact_mod_cast hcard_eq
          rw [this]; exact_mod_cast hle
  have hshort_div : ((shortPart a' M' Λ).card : ℝ) / ((box a' M').card : ℝ) ≤
      (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
    have hsc := shortPart_card a' M' Λ hM'_ge
    have hscR : ((shortPart a' M' Λ).card : ℝ) * ((Mmin / 2 : ℕ) : ℝ) ≤
        (t : ℝ) * (2 : ℝ) ^ (Λ + 1) * ((box a' M').card : ℝ) := by exact_mod_cast hsc
    have hM2_pos : (0 : ℝ) < ((Mmin / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Mmin / 2)
    have h1 : ((shortPart a' M' Λ).card : ℝ) / ((box a' M').card : ℝ) ≤
        (t : ℝ) * (2 : ℝ) ^ (Λ + 1) / ((Mmin / 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hB'_pos hM2_pos]; linarith
    have hM2_ge : (Mmin : ℝ) / 4 ≤ ((Mmin / 2 : ℕ) : ℝ) := by
      have : Mmin ≤ 4 * (Mmin / 2) := by omega
      have hR : (Mmin : ℝ) ≤ 4 * ((Mmin / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : (2 : ℝ) ^ (Λ + L / 8) / 4 ≤ ((Mmin / 2 : ℕ) : ℝ) := by
      have : (2 : ℝ) ^ (Λ + L / 8) ≤ (Mmin : ℝ) := by exact_mod_cast hΛ
      linarith
    have h3 : (2 : ℝ) ^ (Λ + 1) / ((Mmin / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
      have hpow1 : (2 : ℝ) ^ (Λ + 1) / ((2 : ℝ) ^ (Λ + L / 8) / 4) = (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
        rw [div_div_eq_mul_div, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add,
          ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2).trans hpow1.le
    calc ((shortPart a' M' Λ).card : ℝ) / ((box a' M').card : ℝ)
        ≤ (t : ℝ) * (2 : ℝ) ^ (Λ + 1) / ((Mmin / 2 : ℕ) : ℝ) := h1
      _ = (t : ℝ) * ((2 : ℝ) ^ (Λ + 1) / ((Mmin / 2 : ℕ) : ℝ)) := by ring
      _ ≤ (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsplit_sum]
  have htri := norm_add_le
    (∑ x ∈ (shortPart a' M' Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)))
    (∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
      D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ)))
  calc ‖(∑ x ∈ (shortPart a' M' Λ).filter E, D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))) +
          ∑ p ∈ Pset, ∑ x ∈ (bpiece (fun e => (p e).1) (fun e => (p e).2)).filter E,
            D6Section36.ee (∑ e : Fin t, θ e * (x e : ℝ))‖ / ((box a' M').card : ℝ)
      ≤ (((shortPart a' M' Λ).card : ℝ) +
          2 * Real.exp (-(K : ℝ) * p₀ / 26) * ((box a' M').card : ℝ)) / ((box a' M').card : ℝ) :=
        div_le_div_of_nonneg_right (htri.trans (add_le_add hnorm_short hnorm_long)) hB'_pos.le
    _ = ((shortPart a' M' Λ).card : ℝ) / ((box a' M').card : ℝ) + 2 * Real.exp (-(K : ℝ) * p₀ / 26) := by
        rw [add_div, mul_div_cancel_right₀ _ hB'_pos.ne']
    _ ≤ 2 * Real.exp (-(K : ℝ) * p₀ / 26) + (t : ℝ) * (2 : ℝ) ^ ((3 : ℤ) - (L / 8 : ℕ)) := by
        linarith

/-! ## Section 4: Lemma `lem:F` (§4.4) — Characteristic-function decay on a piece `P` and `c_F` lower bound -/

/-- Replace the bit-block `[s, s + R')` of `x` by `V` (assuming `V e < 2^R'`). -/
def replaceBlock {t : ℕ} (s R' : ℕ) (V x : Fin t → ℕ) : Fin t → ℕ :=
  fun e => x e % 2 ^ s + 2 ^ s * (V e + 2 ^ R' * (x e / 2 ^ (s + R')))

private theorem replaceBlock_spec {t : ℕ} (s R' : ℕ) (V x : Fin t → ℕ) (hV : ∀ e, V e < 2 ^ R') :
    (∀ e, replaceBlock s R' V x e % 2 ^ s = x e % 2 ^ s) ∧
    cont (replaceBlock s R' V x) s R' = V ∧
    (∀ e, replaceBlock s R' V x e / 2 ^ (s + R') = x e / 2 ^ (s + R')) := by
  refine ⟨fun e => ?_, funext fun e => ?_, fun e => ?_⟩
  · unfold replaceBlock
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
  · unfold cont replaceBlock
    rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ s),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hV e)]
  · unfold replaceBlock
    rw [pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ s),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ R'),
      Nat.div_eq_of_lt (hV e), zero_add]

private theorem replaceBlock_self {t : ℕ} (s R' : ℕ) (x : Fin t → ℕ) :
    replaceBlock s R' (cont x s R') x = x := by
  funext e; unfold replaceBlock cont
  have hdiv : x e / 2 ^ (s + R') = (x e / 2 ^ s) / 2 ^ R' := by rw [pow_add, Nat.div_div_eq_div_mul]
  rw [hdiv]
  have e1 := Nat.div_add_mod (x e / 2 ^ s) (2 ^ R')
  have e2 := Nat.div_add_mod (x e) (2 ^ s)
  have hstep : 2 ^ s * (x e / 2 ^ s) = 2 ^ s * (x e / 2 ^ s % 2 ^ R' + 2 ^ R' * (x e / 2 ^ s / 2 ^ R')) := by
    conv_lhs => rw [← e1]
    ring
  omega

private theorem cont_replaceBlock_disjoint {t s R' a w : ℕ} (V x : Fin t → ℕ) (hV : ∀ e, V e < 2 ^ R')
    (hdisj : a + w ≤ s ∨ s + R' ≤ a) :
    cont (replaceBlock s R' V x) a w = cont x a w := by
  obtain ⟨hlow, _, hhigh⟩ := replaceBlock_spec s R' V x hV
  funext e; unfold cont
  rcases hdisj with hle | hge
  · have hpow : 2 ^ s = 2 ^ a * (2 ^ w * 2 ^ (s - (a + w))) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hstep : ∀ y : ℕ, y / 2 ^ a % 2 ^ w = (y % 2 ^ s) / 2 ^ a % 2 ^ w := by
      intro y
      have hy : y = y % 2 ^ s + 2 ^ a * (2 ^ w * (2 ^ (s - (a + w)) * (y / 2 ^ s))) := by
        have e1 := Nat.div_add_mod y (2 ^ s)
        have e2 : 2 ^ s * (y / 2 ^ s) = 2 ^ a * (2 ^ w * (2 ^ (s - (a + w)) * (y / 2 ^ s))) := by rw [hpow]; ring
        omega
      conv_lhs => rw [hy, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a), Nat.add_mul_mod_self_left]
    rw [hstep (replaceBlock s R' V x e), hlow e, ← hstep (x e)]
  · have hpow : 2 ^ a = 2 ^ (s + R') * 2 ^ (a - (s + R')) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhigh e]

private theorem replaceBlock_comm_disjoint {t s₁ R₁ s₂ R₂ : ℕ} (V₁ V₂ x : Fin t → ℕ)
    (hV₁ : ∀ e, V₁ e < 2 ^ R₁) (hV₂ : ∀ e, V₂ e < 2 ^ R₂) (hdisj : s₁ + R₁ ≤ s₂) :
    replaceBlock s₁ R₁ V₁ (replaceBlock s₂ R₂ V₂ x) =
      replaceBlock s₂ R₂ V₂ (replaceBlock s₁ R₁ V₁ x) := by
  let B := s₁ + R₁
  funext e
  have hmod : replaceBlock s₁ R₁ V₁ (replaceBlock s₂ R₂ V₂ x) e % 2 ^ B =
      replaceBlock s₂ R₂ V₂ (replaceBlock s₁ R₁ V₁ x) e % 2 ^ B := by
    have h2low : ∀ y : Fin t → ℕ, replaceBlock s₂ R₂ V₂ y e % 2 ^ B = y e % 2 ^ B := by
      intro y
      have hlo := (replaceBlock_spec s₂ R₂ V₂ y hV₂).1 e
      have hpow : 2 ^ s₂ = 2 ^ B * 2 ^ (s₂ - B) := by rw [← pow_add]; congr 1; omega
      have hstep : ∀ z : ℕ, z % 2 ^ B = (z % 2 ^ s₂) % 2 ^ B := fun z => by rw [hpow, Nat.mod_mul_right_mod]
      rw [hstep (replaceBlock s₂ R₂ V₂ y e), hlo, ← hstep (y e)]
    rw [h2low (replaceBlock s₁ R₁ V₁ x)]
    have h1mod : ∀ y : Fin t → ℕ, replaceBlock s₁ R₁ V₁ y e % 2 ^ B = y e % 2 ^ s₁ + 2 ^ s₁ * V₁ e := by
      intro y; unfold replaceBlock
      have hlt : y e % 2 ^ s₁ + 2 ^ s₁ * V₁ e < 2 ^ B := by
        have h1 : y e % 2 ^ s₁ < 2 ^ s₁ := Nat.mod_lt _ (by positivity)
        have h2 : V₁ e < 2 ^ R₁ := hV₁ e
        have hpow : 2 ^ B = 2 ^ s₁ * 2 ^ R₁ := by simp only [B, pow_add]
        rw [hpow]
        have := Nat.mul_le_mul_left (2 ^ s₁) h2
        nlinarith
      have hdecomp : y e % 2 ^ s₁ + 2 ^ s₁ * (V₁ e + 2 ^ R₁ * (y e / 2 ^ (s₁ + R₁))) =
          (y e % 2 ^ s₁ + 2 ^ s₁ * V₁ e) + 2 ^ B * (y e / 2 ^ B) := by
        simp only [B, pow_add]; ring
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [h1mod (replaceBlock s₂ R₂ V₂ x), h1mod x]
    have hA : replaceBlock s₂ R₂ V₂ x e % 2 ^ s₁ = x e % 2 ^ s₁ := by
      have hpow : 2 ^ B = 2 ^ s₁ * 2 ^ R₁ := by simp only [B, pow_add]
      have hstep : ∀ z : ℕ, z % 2 ^ s₁ = (z % 2 ^ B) % 2 ^ s₁ := fun z => by rw [hpow, Nat.mod_mul_right_mod]
      rw [hstep (replaceBlock s₂ R₂ V₂ x e), h2low x, ← hstep (x e)]
    rw [hA]
  have hdiv : replaceBlock s₁ R₁ V₁ (replaceBlock s₂ R₂ V₂ x) e / 2 ^ B =
      replaceBlock s₂ R₂ V₂ (replaceBlock s₁ R₁ V₁ x) e / 2 ^ B := by
    have h1hi : ∀ y : Fin t → ℕ, replaceBlock s₁ R₁ V₁ y e / 2 ^ B = y e / 2 ^ B :=
      fun y => (replaceBlock_spec s₁ R₁ V₁ y hV₁).2.2 e
    rw [h1hi (replaceBlock s₂ R₂ V₂ x)]
    have h2div : ∀ y : Fin t → ℕ, replaceBlock s₂ R₂ V₂ y e / 2 ^ B =
        y e / 2 ^ B % 2 ^ (s₂ - B) + 2 ^ (s₂ - B) * (V₂ e + 2 ^ R₂ * (y e / 2 ^ (s₂ + R₂))) := by
      intro y; unfold replaceBlock
      have hpow : 2 ^ s₂ = 2 ^ B * 2 ^ (s₂ - B) := by rw [← pow_add]; congr 1; omega
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ B)]
      congr 1; rw [Nat.mod_mul_right_div_self]
    rw [h2div x, h2div (replaceBlock s₁ R₁ V₁ x), h1hi x]
    have hH : replaceBlock s₁ R₁ V₁ x e / 2 ^ (s₂ + R₂) = x e / 2 ^ (s₂ + R₂) := by
      have hpow : 2 ^ (s₂ + R₂) = 2 ^ B * 2 ^ (s₂ + R₂ - B) := by rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1hi x]
    rw [hH]
  have e1 := Nat.div_add_mod (replaceBlock s₁ R₁ V₁ (replaceBlock s₂ R₂ V₂ x) e) (2 ^ B)
  have e2 := Nat.div_add_mod (replaceBlock s₂ R₂ V₂ (replaceBlock s₁ R₁ V₁ x) e) (2 ^ B)
  rw [← e1, ← e2, hmod, hdiv]

/-- Goodness predicate for a `lem:F` slot `[s - 2r, s + R')` with forcing content `U₀` and
toggle pair `(XM, XM1)`. -/
def isGoodSlotF {t : ℕ} (s r R' : ℕ) (U₀ XM XM1 : Fin t → ℕ) (x : Fin t → ℕ) : Bool :=
  decide (cont x (s - 2 * r) r = U₀ ∧ cont x (s - r) r = U₀ ∧
    (cont x s R' = XM ∨ cont x s R' = XM1))

/-- Toggle involution on a `lem:F` slot `[s - 2r, s + R')`. -/
def toggleF {t : ℕ} (s r R' : ℕ) (U₀ XM XM1 : Fin t → ℕ) (x : Fin t → ℕ) : Fin t → ℕ :=
  if isGoodSlotF s r R' U₀ XM XM1 x then
    if cont x s R' = XM then replaceBlock s R' XM1 x else replaceBlock s R' XM x
  else x

/-- Exact probability of a single `lem:F` slot being good on uniform `[0, 2^(2r + R'))^t`
is `2 / 2^{t(2r + R')}`. -/
private theorem goodSlotF_prob {t r R' : ℕ} (U₀ XM XM1 : Fin t → ℕ)
    (hU₀ : ∀ e, U₀ e < 2 ^ r) (hXM : ∀ e, XM e < 2 ^ R') (hXM1 : ∀ e, XM1 e < 2 ^ R')
    (hne : XM ≠ XM1) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ (2 * r + R'))),
        if isGoodSlotF (2 * r) r R' U₀ XM XM1 v then (1 : ℝ) else 0) /
      ((2 : ℝ) ^ (t * (2 * r + R'))) = 2 / (2 : ℝ) ^ (t * (2 * r + R')) := by
  let a3 : Fin 3 → ℕ := ![0, r, 2 * r]
  let w3 : Fin 3 → ℕ := ![r, r, R']
  have hord3 : ∀ u v : Fin 3, u < v → a3 u + w3 u ≤ a3 v := by
    intro u v huv; fin_cases u <;> fin_cases v <;> simp [a3, w3] at huv ⊢ <;> omega
  have hbd3 : ∀ u : Fin 3, ∀ _e : Fin t, a3 u + w3 u ≤ 2 * r + R' := by
    intro u _; fin_cases u <;> simp [a3, w3] <;> omega
  have hdecomp : ∀ v : Fin t → ℕ,
      (if isGoodSlotF (2 * r) r R' U₀ XM XM1 v then (1 : ℝ) else 0) =
      (∏ u : Fin 3, if cont v (a3 u) (w3 u) = (if u = 2 then XM else U₀) then (1 : ℝ) else 0) +
      (∏ u : Fin 3, if cont v (a3 u) (w3 u) = (if u = 2 then XM1 else U₀) then (1 : ℝ) else 0) := by
    intro v
    have hprod_eq : ∀ (T : Fin 3 → Fin t → ℕ),
        (∏ u : Fin 3, if cont v (a3 u) (w3 u) = T u then (1 : ℝ) else 0) =
        if ∀ u : Fin 3, cont v (a3 u) (w3 u) = T u then 1 else 0 := by
      intro T
      by_cases h : ∀ u : Fin 3, cont v (a3 u) (w3 u) = T u
      · simp [h]
      · simp only [h, ↓reduceIte]
        push Not at h; obtain ⟨u, hu⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])
    rw [hprod_eq, hprod_eq]
    unfold isGoodSlotF
    have h1 : (∀ u : Fin 3, cont v (a3 u) (w3 u) = if u = 2 then XM else U₀) ↔
        (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) R' = XM) := by
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0, h1, h2⟩ u; fin_cases u <;> assumption
    have h2 : (∀ u : Fin 3, cont v (a3 u) (w3 u) = if u = 2 then XM1 else U₀) ↔
        (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) R' = XM1) := by
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨h0, h1, h2⟩ u; fin_cases u <;> assumption
    have h2r : 2 * r - 2 * r = 0 := by omega
    have hr1 : 2 * r - r = r := by omega
    simp only [h2r, hr1, h1, h2]
    by_cases hA : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) R' = XM
    · have hnotB : ¬ (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) R' = XM1) :=
        fun hB => hne (hA.2.2.symm.trans hB.2.2)
      have hG : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ (cont v (2 * r) R' = XM ∨ cont v (2 * r) R' = XM1) :=
        ⟨hA.1, hA.2.1, Or.inl hA.2.2⟩
      have hG : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ (cont v (2 * r) R' = XM ∨ cont v (2 * r) R' = XM1) :=
        ⟨hA.1, hA.2.1, Or.inl hA.2.2⟩
      rw [decide_eq_true hG]; simp [hA.1, hA.2.1, hA.2.2, hne]
    · by_cases hB : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ cont v (2 * r) R' = XM1
      · have hG : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ (cont v (2 * r) R' = XM ∨ cont v (2 * r) R' = XM1) :=
          ⟨hB.1, hB.2.1, Or.inr hB.2.2⟩
        have hG : cont v 0 r = U₀ ∧ cont v r r = U₀ ∧ (cont v (2 * r) R' = XM ∨ cont v (2 * r) R' = XM1) :=
          ⟨hB.1, hB.2.1, Or.inr hB.2.2⟩
        rw [decide_eq_true hG]; simp [hB.1, hB.2.1, hB.2.2, hne.symm]
      · have hnotG : ¬ (cont v 0 r = U₀ ∧ cont v r r = U₀ ∧
            (cont v (2 * r) R' = XM ∨ cont v (2 * r) R' = XM1)) := by
          rintro ⟨c0, c1, c2 | c2⟩
          · exact hA ⟨c0, c1, c2⟩
          · exact hB ⟨c0, c1, c2⟩
        simp only [hA, hB, ↓reduceIte, add_zero]
        rw [decide_eq_false hnotG]; simp
  simp_rw [hdecomp, Finset.sum_add_distrib, add_div]
  have hden : (2 : ℝ) ^ (t * (2 * r + R')) = ∏ _e : Fin t, (2 : ℝ) ^ (2 * r + R') := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  simp_rw [hden]
  rw [prod_slot_avg_pi 3 (fun _ => 2 * r + R') a3 w3 hord3 hbd3
      (fun u v => if v = (if u = 2 then XM else U₀) then (1 : ℝ) else 0),
    prod_slot_avg_pi 3 (fun _ => 2 * r + R') a3 w3 hord3 hbd3
      (fun u v => if v = (if u = 2 then XM1 else U₀) then (1 : ℝ) else 0)]
  have hsingle : ∀ (w : ℕ) (T : Fin t → ℕ), (∀ e, T e < 2 ^ w) →
      (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w)),
        if v = T then (1 : ℝ) else 0) = 1 := by
    intro w T hT
    rw [Finset.sum_ite_eq']
    simp [Fintype.mem_piFinset.2 fun e => Finset.mem_range.2 (hT e)]
  have hP1 : (∏ u : Fin 3,
      (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w3 u)),
        if v = (if u = 2 then XM else U₀) then (1 : ℝ) else 0) / (2 : ℝ) ^ (t * w3 u)) =
      1 / (2 : ℝ) ^ (t * (2 * r + R')) := by
    rw [Fin.prod_univ_three]
    simp only [w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h02, h12, ↓reduceIte, hsingle r U₀ hU₀, hsingle R' XM hXM]
    rw [div_mul_div_comm, div_mul_div_comm, one_mul, one_mul, ← pow_add, ← pow_add]
    congr 2; ring
  have hP2 : (∏ u : Fin 3,
      (∑ v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w3 u)),
        if v = (if u = 2 then XM1 else U₀) then (1 : ℝ) else 0) / (2 : ℝ) ^ (t * w3 u)) =
      1 / (2 : ℝ) ^ (t * (2 * r + R')) := by
    rw [Fin.prod_univ_three]
    simp only [w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [h02, h12, ↓reduceIte, hsingle r U₀ hU₀, hsingle R' XM1 hXM1]
    rw [div_mul_div_comm, div_mul_div_comm, one_mul, one_mul, ← pow_add, ← pow_add]
    congr 2; ring
  rw [hP1, hP2, ← hden]; ring

/-- `isGoodSlotF s r R' U₀ XM XM1 x` depends only on `cont x (s - 2*r) (2*r + R')`. -/
private theorem isGoodSlotF_eq_cont {t s r R' : ℕ} (hs : 2 * r ≤ s) (U₀ XM XM1 x : Fin t → ℕ) :
    isGoodSlotF s r R' U₀ XM XM1 x =
      isGoodSlotF (2 * r) r R' U₀ XM XM1 (cont x (s - 2 * r) (2 * r + R')) := by
  have hsub : ∀ k w : ℕ, k + w ≤ 2 * r + R' →
      cont (cont x (s - 2 * r) (2 * r + R')) k w = cont x (s - 2 * r + k) w := by
    intro k w hk
    funext e; unfold cont
    have h1 : x e / 2 ^ (s - 2 * r) / 2 ^ k = x e / 2 ^ (s - 2 * r + k) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    set q := x e / 2 ^ (s - 2 * r)
    have hpow : 2 ^ (2 * r + R') = 2 ^ k * (2 ^ w * 2 ^ (2 * r + R' - (k + w))) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hq : q = q % 2 ^ (2 * r + R') + 2 ^ k * (2 ^ w * (2 ^ (2 * r + R' - (k + w)) * (q / 2 ^ (2 * r + R')))) := by
      have e1 := Nat.div_add_mod q (2 ^ (2 * r + R'))
      have e2 : 2 ^ (2 * r + R') * (q / 2 ^ (2 * r + R')) =
          2 ^ k * (2 ^ w * (2 ^ (2 * r + R' - (k + w)) * (q / 2 ^ (2 * r + R')))) := by rw [hpow]; ring
      omega
    rw [← h1]
    conv_rhs => rw [hq, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k), Nat.add_mul_mod_self_left]
  unfold isGoodSlotF
  have h0 : cont (cont x (s - 2 * r) (2 * r + R')) (2 * r - 2 * r) r = cont x (s - 2 * r) r := by
    rw [show 2 * r - 2 * r = 0 by omega, hsub 0 r (by omega), add_zero]
  have h1 : cont (cont x (s - 2 * r) (2 * r + R')) (2 * r - r) r = cont x (s - r) r := by
    rw [show 2 * r - r = r by omega, hsub r r (by omega), show s - 2 * r + r = s - r by omega]
  have h2 : cont (cont x (s - 2 * r) (2 * r + R')) (2 * r) R' = cont x s R' := by
    rw [hsub (2 * r) R' (by omega), show s - 2 * r + 2 * r = s by omega]
  simp only [h0, h1, h2]

/-- Digit-sum shift under `toggleF` on a good slot (wiring `forcing_real` + `toggles_real`). -/
private theorem toggleF_digit_sum {t C₀ W m r M R' L s : ℕ}
    (hW : 1 ≤ W) (c : Fin t → ℤ) (hC : ∀ e, |c e| ≤ C₀)
    (Y : Fin t → ℕ) (hY : ∀ e, Y e ≤ m + 1) (hcY : dotZ c Y ≠ 0)
    (Z : Fin t → ℤ) (hZ : 4 * W * |dotZZ c Z| < 2 ^ M)
    (hX0 : ∀ e, 0 ≤ 2 ^ M * (Y e : ℤ) + Z e)
    (hr : 4 * W * (C₀ + 2) ^ 2 * t * (m + 1) ≤ 2 ^ r)
    (hR : 2 ^ (M + 5) * (W * C₀ * t * (m + 1)) ≤ 2 ^ R')
    (β : ℤ) {b : ℤ} (hb : b = 0 ∨ b = 1) (hs : 2 * r ≤ s)
    (hβ : ∀ kk < 2 * r + R', eps2 β (s - 2 * r + kk) = b)
    (x : Fin t → ℕ)
    (hXM_lt : ∀ e, (2 ^ M * (Y e : ℤ) + Z e).toNat < 2 ^ R')
    (hXM1_lt : ∀ e, (2 ^ (M + 1) * (Y e : ℤ) + Z e).toNat < 2 ^ R')
    (hgood : isGoodSlotF s r R' (fun e => (C₀ + 2) * Y e)
      (fun e => (2 ^ M * (Y e : ℤ) + Z e).toNat)
      (fun e => (2 ^ (M + 1) * (Y e : ℤ) + Z e).toNat) x = true)
    (h0 : 0 ≤ (W : ℤ) * dotZ c x + β) (hL : (W : ℤ) * dotZ c x + β < 2 ^ L)
    (h0' : 0 ≤ (W : ℤ) * dotZ c (toggleF s r R' (fun e => (C₀ + 2) * Y e)
      (fun e => (2 ^ M * (Y e : ℤ) + Z e).toNat)
      (fun e => (2 ^ (M + 1) * (Y e : ℤ) + Z e).toNat) x) + β)
    (hL' : (W : ℤ) * dotZ c (toggleF s r R' (fun e => (C₀ + 2) * Y e)
      (fun e => (2 ^ M * (Y e : ℤ) + Z e).toNat)
      (fun e => (2 ^ (M + 1) * (Y e : ℤ) + Z e).toNat) x) + β < 2 ^ L) :
    let U₀ : Fin t → ℕ := fun e => (C₀ + 2) * Y e
    let XM : Fin t → ℕ := fun e => (2 ^ M * (Y e : ℤ) + Z e).toNat
    let XM1 : Fin t → ℕ := fun e => (2 ^ (M + 1) * (Y e : ℤ) + Z e).toNat
    (DigitSums.s ((W : ℤ) * dotZ c (toggleF s r R' U₀ XM XM1 x) + β).toNat : ℤ) -
      (DigitSums.s ((W : ℤ) * dotZ c x + β).toNat : ℤ) =
    if cont x s R' = XM then deltaT (dotZ c Y) (dotZZ c Z) else -deltaT (dotZ c Y) (dotZZ c Z) := by
  intro U₀ XM XM1
  set x' := toggleF s r R' U₀ XM XM1 x
  have hgd : cont x (s - 2 * r) r = U₀ ∧ cont x (s - r) r = U₀ ∧
      (cont x s R' = XM ∨ cont x s R' = XM1) := by
    simpa [isGoodSlotF] using hgood
  have hx'_cases : (cont x s R' = XM ∧ x' = replaceBlock s R' XM1 x) ∨
      (cont x s R' ≠ XM ∧ cont x s R' = XM1 ∧ x' = replaceBlock s R' XM x) := by
    by_cases hM : cont x s R' = XM
    · left; exact ⟨hM, by dsimp only [x', toggleF, U₀, XM, XM1] at hM ⊢; rw [hgood]; simp [hM]⟩
    · right; exact ⟨hM, hgd.2.2.resolve_left hM, by dsimp only [x', toggleF, U₀, XM, XM1] at hM ⊢; rw [hgood]; simp [hM]⟩
  have hlow : ∀ e, x' e % 2 ^ s = x e % 2 ^ s := by
    rcases hx'_cases with ⟨_, hx'⟩ | ⟨_, _, hx'⟩
    · rw [hx']; exact (replaceBlock_spec s R' XM1 x hXM1_lt).1
    · rw [hx']; exact (replaceBlock_spec s R' XM x hXM_lt).1
  have hhigh : ∀ e, x' e / 2 ^ (s + R') = x e / 2 ^ (s + R') := by
    rcases hx'_cases with ⟨_, hx'⟩ | ⟨_, _, hx'⟩
    · rw [hx']; exact (replaceBlock_spec s R' XM1 x hXM1_lt).2.2
    · rw [hx']; exact (replaceBlock_spec s R' XM x hXM_lt).2.2
  -- Carries and outputs agree below s
  have hbelow : ∀ i < s, fcarry W c x' β i = fcarry W c x β i ∧ fout W c x' β i = fout W c x β i := by
    have hflvl : ∀ i < s, flvl W c x' i = flvl W c x i := by
      intro i hi; unfold flvl
      refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
      congr 1
      have hbit : bit (x' e) i = bit (x e) i := by
        unfold bit
        have hpow : 2 ^ s = 2 ^ i * (2 * 2 ^ (s - (i + 1))) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hstep : ∀ y : ℕ, y / 2 ^ i % 2 = (y % 2 ^ s) / 2 ^ i % 2 := by
          intro y
          have hy : y = y % 2 ^ s + 2 ^ i * (2 * (2 ^ (s - (i + 1)) * (y / 2 ^ s))) := by
            have e1 := Nat.div_add_mod y (2 ^ s)
            have e2 : 2 ^ s * (y / 2 ^ s) = 2 ^ i * (2 * (2 ^ (s - (i + 1)) * (y / 2 ^ s))) := by rw [hpow]; ring
            omega
          conv_lhs => rw [hy, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ i), Nat.add_mul_mod_self_left]
        rw [hstep (x' e), hlow e, ← hstep (x e)]
      dsimp only; rw [hbit]
    have hc_eq : ∀ i ≤ s, fcarry W c x' β i = fcarry W c x β i := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        simp only [fcarry]
        rw [ih (by omega), hflvl i (by omega)]
    intro i hi
    refine ⟨hc_eq i (by omega), ?_⟩
    unfold fout; rw [hc_eq i (by omega), hflvl i (by omega)]
  have hc_s : fcarry W c x' β s = fcarry W c x β s := by
    have h1 : fcarry W c x β s - b = cstar c Y := by
      have hF := (forcing_real hW c hC Y hY hcY hr x β (s - 2 * r) hb
        (fun kk hkk => hβ kk (by omega))).1
        (fun e => congrFun hgd.1 e)
        (fun e => by
          have := congrFun hgd.2.1 e
          simpa [cont, show s - 2 * r + r = s - r by omega] using this)
      simpa [show s - 2 * r + 2 * r = s by omega] using hF
    have hZ1' : cont x' (s - 2 * r) r = U₀ := by
      rcases hx'_cases with ⟨_, hx'⟩ | ⟨_, _, hx'⟩
      · rw [hx', cont_replaceBlock_disjoint XM1 x hXM1_lt (Or.inl (by omega)), hgd.1]
      · rw [hx', cont_replaceBlock_disjoint XM x hXM_lt (Or.inl (by omega)), hgd.1]
    have hZ2' : cont x' (s - r) r = U₀ := by
      rcases hx'_cases with ⟨_, hx'⟩ | ⟨_, _, hx'⟩
      · rw [hx', cont_replaceBlock_disjoint XM1 x hXM1_lt (Or.inl (by omega)), hgd.2.1]
      · rw [hx', cont_replaceBlock_disjoint XM x hXM_lt (Or.inl (by omega)), hgd.2.1]
    have h2 : fcarry W c x' β s - b = cstar c Y := by
      have hF := (forcing_real hW c hC Y hY hcY hr x' β (s - 2 * r) hb
        (fun kk hkk => hβ kk (by omega))).1
        (fun e => congrFun hZ1' e)
        (fun e => by
          have := congrFun hZ2' e
          simpa [cont, show s - 2 * r + r = s - r by omega] using this)
      simpa [show s - 2 * r + 2 * r = s by omega] using hF
    omega
  have hc_s_val : fcarry W c x β s - b = (if 0 < dotZ c Y then 0 else -1) := by
    have hF := (forcing_real hW c hC Y hY hcY hr x β (s - 2 * r) hb
      (fun kk hkk => hβ kk (by omega))).1
      (fun e => congrFun hgd.1 e)
      (fun e => by
        have := congrFun hgd.2.1 e
        simpa [cont, show s - 2 * r + r = s - r by omega] using this)
    simpa [cstar, show s - 2 * r + 2 * r = s by omega] using hF
  have hβ_R : ∀ kk < R', eps2 β (s + kk) = b := by
    intro kk hkk
    have := hβ (2 * r + kk) (by omega)
    simpa [show s - 2 * r + (2 * r + kk) = s + kk by omega] using this
  -- Apply toggles_real on [s, s + R')
  have htoggle_res :
      fcarry W c x' β (s + R') = fcarry W c x β (s + R') ∧
      ∑ kk ∈ Finset.range R', fout W c x' β (s + kk) - ∑ kk ∈ Finset.range R', fout W c x β (s + kk) =
        if cont x s R' = XM then deltaT (dotZ c Y) (dotZZ c Z) else -deltaT (dotZ c Y) (dotZZ c Z) := by
    rcases hx'_cases with ⟨hM, hx'⟩ | ⟨hneM, hM1, hx'⟩
    · have htog := toggles_real hW c hC Y hY hcY Z hZ hX0 hR x x' β s hb hβ_R
        (fun e => congrFun hM e)
        (fun e => by rw [hx']; exact congrFun (replaceBlock_spec s R' XM1 x hXM1_lt).2.1 e)
        hc_s_val (by rw [hc_s]; exact hc_s_val)
      refine ⟨by omega, ?_⟩
      simp only [hM, ↓reduceIte]; exact htog.2.2
    · have htog := toggles_real hW c hC Y hY hcY Z hZ hX0 hR x' x β s hb hβ_R
        (fun e => by rw [hx']; exact congrFun (replaceBlock_spec s R' XM x hXM_lt).2.1 e)
        (fun e => congrFun hM1 e)
        (by rw [hc_s]; exact hc_s_val) hc_s_val
      refine ⟨by omega, ?_⟩
      simp only [hneM, ↓reduceIte]; linarith [htog.2.2]
  -- Carries and outputs agree above s + R'
  have habove : ∀ i, s + R' ≤ i → fcarry W c x' β i = fcarry W c x β i ∧ fout W c x' β i = fout W c x β i := by
    have hflvl : ∀ i, s + R' ≤ i → flvl W c x' i = flvl W c x i := by
      intro i hi; unfold flvl
      refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
      congr 1; unfold bit
      dsimp only
      have hpow : 2 ^ i = 2 ^ (s + R') * 2 ^ (i - (s + R')) := by rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhigh e]
    have hc_eq : ∀ d, fcarry W c x' β (s + R' + d) = fcarry W c x β (s + R' + d) := by
      intro d
      induction d with
      | zero => simpa using htoggle_res.1
      | succ d ih =>
        rw [show s + R' + (d + 1) = (s + R' + d) + 1 by omega]
        simp only [fcarry]
        rw [ih, hflvl (s + R' + d) (by omega)]
    intro i hi
    have hci : fcarry W c x' β i = fcarry W c x β i := by
      simpa [show s + R' + (i - (s + R')) = i by omega] using hc_eq (i - (s + R'))
    refine ⟨hci, ?_⟩
    unfold fout; rw [hci, hflvl i hi]
  -- Combine digit sums over [0, N) where N = max L (s + R')
  set N := max L (s + R')
  have hLN : (2 : ℤ) ^ L ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have hs1 := s_phi_eq W c x β h0 (lt_of_lt_of_le hL hLN)
  have hs2 := s_phi_eq W c x' β h0' (lt_of_lt_of_le hL' hLN)
  rw [hs1, hs2]
  have hsplit_N : ∀ f : ℕ → ℤ,
      ∑ i ∈ Finset.range N, f i =
        (∑ i ∈ Finset.range s, f i) +
        (∑ kk ∈ Finset.range R', f (s + kk)) +
        (∑ kk ∈ Finset.range (N - (s + R')), f (s + R' + kk)) := by
    intro f
    have hle1 : s + R' ≤ N := le_max_right _ _
    have h1 : N = (s + R') + (N - (s + R')) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_add]
  rw [hsplit_N (fout W c x' β), hsplit_N (fout W c x β)]
  have hlo_sum : ∑ i ∈ Finset.range s, fout W c x' β i = ∑ i ∈ Finset.range s, fout W c x β i :=
    Finset.sum_congr rfl fun i hi => (hbelow i (Finset.mem_range.1 hi)).2
  have hhi_sum : ∑ kk ∈ Finset.range (N - (s + R')), fout W c x' β (s + R' + kk) =
      ∑ kk ∈ Finset.range (N - (s + R')), fout W c x β (s + R' + kk) :=
    Finset.sum_congr rfl fun kk _ => (habove (s + R' + kk) (by omega)).2
  rw [hlo_sum, hhi_sum]
  linarith [htoggle_res.2]

set_option maxHeartbeats 900000 in
/-- **Paper: D6 §4.4, Lemma `lem:F` on a piece `P = bpiece lam n_p` (whole lemma)**:
for a system `c` satisfying (A1), `Y ∈ {1, …, m + 1}^t` with `c_j · Y ≠ 0`, moves `Z_0, …, Z_{2m-1}`
from `D6Phase1.lemma_gen` (`GenConcl c Y Z`), parameters `M, R', r` satisfying the toggle and
forcing bounds, `p₁ = 2 / 2^{t(2r + R')}`, `q = 2m`, `c_F = p₁ / (64 q m (2r + R'))`,
window `[i₀, i₀ + lenI) ⊆ [0, min_e lam e)` with `lenI ≥ L / 8`, and `L ≥ 16 q (2r + R')`,
for every `γ : Fin m → ℝ`:
`‖E_P e(γ · S)‖ ≤ exp(-c_F L ∑_j distInt(γ_j)²)`. -/
theorem lem_F_piece {t m W C₀ L r M R' i₀ lenI : ℕ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hW : 1 ≤ W) (hr : 1 ≤ r) (hR' : 1 ≤ R')
    (c : Fin m → Fin t → ℤ) (hc : ∀ j e, |c j e| ≤ C₀)
    (β : Fin m → ℤ)
    (lam n_p : Fin t → ℕ)
    (hwindow : ∀ e, i₀ + lenI ≤ lam e) (hlenI : L / 8 ≤ lenI)
    (b_H : Fin m → ℤ) (hb_H : ∀ j, b_H j = 0 ∨ b_H j = 1)
    (hH : ∀ j, ∀ i ∈ Finset.Ico i₀ (i₀ + lenI), eps2 (β j) i = b_H j)
    (hpos : ∀ x ∈ bpiece lam n_p, ∀ j, 0 ≤ (W : ℤ) * dotZ (c j) x + β j)
    (hhi : ∀ x ∈ bpiece lam n_p, ∀ j, (W : ℤ) * dotZ (c j) x + β j < 2 ^ L)
    (Y : Fin t → ℕ) (hY_pos : ∀ e, 1 ≤ Y e) (hY_le : ∀ e, Y e ≤ m + 1)
    (hcY : ∀ j, dotZ (c j) Y ≠ 0)
    (Z : ℕ → Fin t → ℤ) (hGen : GenConcl c Y Z)
    (hM_dot : ∀ i < 2 * m, ∀ j, 4 * W * |dotZZ (c j) (Z i)| < 2 ^ M)
    (hM_coord : ∀ i < 2 * m, ∀ e, |Z i e| < 2 ^ M)
    (hr_bound : 4 * W * (C₀ + 2) ^ 2 * t * (m + 1) ≤ 2 ^ r)
    (hR_bound : 2 ^ (M + 5) * (W * C₀ * t * (m + 1)) ≤ 2 ^ R')
    (hC₀ : 1 ≤ C₀)
    (hL_large : 16 * (2 * m) * (2 * r + R') ≤ L)
    (γ : Fin m → ℝ) :
    let q : ℕ := 2 * m
    let p₁ : ℝ := 2 / (2 : ℝ) ^ (t * (2 * r + R'))
    let c_F : ℝ := p₁ / (64 * (q : ℝ) * (m : ℝ) * ((2 * r + R' : ℕ) : ℝ))
    let S : (Fin t → ℕ) → Fin m → ℕ :=
      fun x j => DigitSums.s ((W : ℤ) * dotZ (c j) x + β j).toNat
    ‖(∑ x ∈ bpiece lam n_p, D6Section36.ee (∑ j : Fin m, γ j * (S x j : ℝ))) / ((bpiece lam n_p).card : ℝ)‖ ≤
      Real.exp (-c_F * (L : ℝ) * ∑ j : Fin m, (distInt (γ j)) ^ 2) := by
  intro q p₁ c_F S
  set w : ℕ := 2 * r + R' with hw_def
  set K : ℕ := lenI / w with hK_def
  have hw_pos : 1 ≤ w := by omega
  have hK_ge_2q : 2 * q ≤ K := by
    have h1 : 2 * q * w ≤ L / 8 := by
      have : 8 * (2 * q * w) ≤ L := by
        have heq : 8 * (2 * q * w) = 16 * (2 * m) * w := by simp only [q]; ring
        rw [heq]; exact hL_large
      omega
    have h2 : 2 * q * w ≤ lenI := h1.trans hlenI
    exact (Nat.le_div_iff_mul_le hw_pos).2 h2
  have hK_fit : K * w ≤ lenI := Nat.div_mul_le_self lenI w
  -- Forcing and toggle block vectors
  let U₀ : Fin t → ℕ := fun e => (C₀ + 2) * Y e
  have hU₀_lt : ∀ e, U₀ e < 2 ^ r := by
    intro e
    have h1 : (C₀ + 2) * Y e ≤ (C₀ + 2) * (m + 1) := Nat.mul_le_mul_left _ (hY_le e)
    have h2 : (C₀ + 2) * (m + 1) < 4 * W * (C₀ + 2) ^ 2 * t * (m + 1) := by
      have hcm : 2 ≤ (C₀ + 2) * (m + 1) := by nlinarith
      have hsq : (C₀ + 2) * (m + 1) ≤ (C₀ + 2) ^ 2 * (m + 1) := by
        have : C₀ + 2 ≤ (C₀ + 2) ^ 2 := by nlinarith
        exact Nat.mul_le_mul_right (m + 1) this
      have hwt : 1 ≤ W * t := by nlinarith
      have hmul : (C₀ + 2) ^ 2 * (m + 1) ≤ W * t * ((C₀ + 2) ^ 2 * (m + 1)) := Nat.le_mul_of_pos_left _ hwt
      have heq : 4 * W * (C₀ + 2) ^ 2 * t * (m + 1) = 4 * (W * t * ((C₀ + 2) ^ 2 * (m + 1))) := by ring
      omega
    have := hr_bound; dsimp only [U₀]; omega
  let XM : ℕ → Fin t → ℕ := fun i e => (2 ^ M * (Y e : ℤ) + Z i e).toNat
  let XM1 : ℕ → Fin t → ℕ := fun i e => (2 ^ (M + 1) * (Y e : ℤ) + Z i e).toNat
  have hX0 : ∀ i < q, ∀ e, 0 ≤ 2 ^ M * (Y e : ℤ) + Z i e := by
    intro i hi e
    have hZ := (abs_lt.1 (hM_coord i hi e)).1
    have hY1 : (1 : ℤ) ≤ (Y e : ℤ) := by exact_mod_cast hY_pos e
    have h2M : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
    nlinarith
  have hXM_lt : ∀ i < q, ∀ e, XM i e < 2 ^ R' := by
    intro i hi e
    have hZ := (abs_lt.1 (hM_coord i hi e)).2
    have hYe : (Y e : ℤ) ≤ (m + 1 : ℤ) := by exact_mod_cast hY_le e
    have hsum : 2 ^ M * (Y e : ℤ) + Z i e < (2 : ℤ) ^ R' := by
      have h1 : 2 ^ M * (Y e : ℤ) + Z i e < 2 ^ M * ((m + 1 : ℤ) + 1) := by
        have hYmul : (2 : ℤ) ^ M * (Y e : ℤ) ≤ (2 : ℤ) ^ M * ((m + 1 : ℤ)) :=
          mul_le_mul_of_nonneg_left hYe (by positivity)
        linarith
      have h2 : (2 : ℤ) ^ M * ((m + 1 : ℤ) + 1) ≤ (2 : ℤ) ^ (M + 5) * ((W : ℤ) * C₀ * t * (m + 1)) := by
        have hpow : (2 : ℤ) ^ (M + 5) = 32 * (2 : ℤ) ^ M := by rw [pow_add]; ring
        have hwt : (1 : ℤ) ≤ (W : ℤ) * C₀ * t := by
          have : 1 ≤ W * C₀ * t := by
            have : 1 ≤ W * C₀ := by nlinarith
            nlinarith
          exact_mod_cast this
        have h3 : ((m + 1 : ℤ) + 1) ≤ 32 * ((W : ℤ) * C₀ * t * (m + 1)) := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ M)
        rw [hpow]; linarith
      have hR'Z : (2 : ℤ) ^ (M + 5) * ((W : ℤ) * C₀ * t * (m + 1)) ≤ (2 : ℤ) ^ R' := by
        exact_mod_cast hR_bound
      linarith
    have hnn := hX0 i hi e
    dsimp only [XM]; exact (Int.toNat_lt hnn).2 (by exact_mod_cast hsum)
  have hXM1_lt : ∀ i < q, ∀ e, XM1 i e < 2 ^ R' := by
    intro i hi e
    have hZ := (abs_lt.1 (hM_coord i hi e)).2
    have hYe : (Y e : ℤ) ≤ (m + 1 : ℤ) := by exact_mod_cast hY_le e
    have hsum : 2 ^ (M + 1) * (Y e : ℤ) + Z i e < (2 : ℤ) ^ R' := by
      have hpow1 : (2 : ℤ) ^ (M + 1) = 2 * (2 : ℤ) ^ M := by rw [pow_succ]; ring
      have h1 : 2 ^ (M + 1) * (Y e : ℤ) + Z i e < 2 ^ M * (2 * (m + 1 : ℤ) + 1) := by
        have hYmul : (2 : ℤ) ^ M * (Y e : ℤ) ≤ (2 : ℤ) ^ M * ((m + 1 : ℤ)) :=
          mul_le_mul_of_nonneg_left hYe (by positivity)
        rw [hpow1]; linarith
      have h2 : (2 : ℤ) ^ M * (2 * (m + 1 : ℤ) + 1) ≤ (2 : ℤ) ^ (M + 5) * ((W : ℤ) * C₀ * t * (m + 1)) := by
        have hpow : (2 : ℤ) ^ (M + 5) = 32 * (2 : ℤ) ^ M := by rw [pow_add]; ring
        have hwt : (1 : ℤ) ≤ (W : ℤ) * C₀ * t := by
          have : 1 ≤ W * C₀ * t := by
            have : 1 ≤ W * C₀ := by nlinarith
            nlinarith
          exact_mod_cast this
        have h3 : (2 * (m + 1 : ℤ) + 1) ≤ 32 * ((W : ℤ) * C₀ * t * (m + 1)) := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ M)
        rw [hpow]; linarith
      have hR'Z : (2 : ℤ) ^ (M + 5) * ((W : ℤ) * C₀ * t * (m + 1)) ≤ (2 : ℤ) ^ R' := by
        exact_mod_cast hR_bound
      linarith
    have hnn : 0 ≤ 2 ^ (M + 1) * (Y e : ℤ) + Z i e := by
      have := hX0 i hi e
      have hpow1 : (2 : ℤ) ^ (M + 1) = 2 * (2 : ℤ) ^ M := by rw [pow_succ]; ring
      have hY0 : (0 : ℤ) ≤ (2 : ℤ) ^ M * (Y e : ℤ) := by positivity
      rw [hpow1]; linarith
    dsimp only [XM1]; exact (Int.toNat_lt hnn).2 (by exact_mod_cast hsum)
  have hXM_ne : ∀ i < q, XM i ≠ XM1 i := by
    intro i hi hEq
    have e0 : Fin t := ⟨0, by omega⟩
    have h1 := congrFun hEq e0
    dsimp only [XM, XM1] at h1
    have hnn1 := hX0 i hi e0
    have hpow1 : (2 : ℤ) ^ (M + 1) = 2 * (2 : ℤ) ^ M := by rw [pow_succ]; ring
    have hnn2 : 0 ≤ 2 ^ (M + 1) * (Y e0 : ℤ) + Z i e0 := by
      have hY0 : (0 : ℤ) ≤ (2 : ℤ) ^ M * (Y e0 : ℤ) := by positivity
      rw [hpow1]; linarith
    have hZ_eq : 2 ^ M * (Y e0 : ℤ) + Z i e0 = 2 ^ (M + 1) * (Y e0 : ℤ) + Z i e0 := by omega
    have hY0 : (1 : ℤ) ≤ (Y e0 : ℤ) := by exact_mod_cast hY_pos e0
    have h2M : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
    rw [hpow1] at hZ_eq; nlinarith
  -- Lay out K disjoint slots [base u, base u + w) inside [i₀, i₀ + lenI)
  let base : Fin K → ℕ := fun u => i₀ + u.1 * w
  let s_slot : Fin K → ℕ := fun u => base u + 2 * r
  let mv : Fin K → ℕ := fun u => u.1 % q
  have hmv_lt : ∀ u : Fin K, mv u < q := fun u => Nat.mod_lt _ (by omega)
  have hslot_ord : ∀ u v : Fin K, u < v → base u + w ≤ base v := by
    intro u v huv; simp only [base]; have : u.1 + 1 ≤ v.1 := huv; nlinarith
  have hslot_bd : ∀ u : Fin K, ∀ e : Fin t, base u + w ≤ lam e := by
    intro u e
    have hu : u.1 + 1 ≤ K := u.2
    have hle : base u + w ≤ i₀ + lenI := by simp only [base]; nlinarith
    exact hle.trans (hwindow e)
  -- Commuting involutions ι_u = toggleF on slot u
  let good : Fin K → (Fin t → ℕ) → Bool := fun u x =>
    isGoodSlotF (s_slot u) r R' U₀ (XM (mv u)) (XM1 (mv u)) x
  let ι : Fin K → (Fin t → ℕ) → (Fin t → ℕ) := fun u x =>
    toggleF (s_slot u) r R' U₀ (XM (mv u)) (XM1 (mv u)) x
  let φ : (Fin t → ℕ) → ℝ := fun x => ∑ j : Fin m, γ j * (S x j : ℝ)
  let δ : Fin K → ℝ := fun u =>
    ∑ j : Fin m, γ j * (deltaT (dotZ (c j) Y) (dotZZ (c j) (Z (mv u))) : ℝ)
  let Δ : Fin K → (Fin t → ℕ) → ℝ := fun u x =>
    if good u x then (if cont x (s_slot u) R' = XM (mv u) then δ u else -δ u) else 0
  have hgood_pres : ∀ u v x, good u (ι v x) = good u x := by
    intro u v x
    simp only [ι, toggleF]
    split_ifs with hgv hmv_eq
    · rcases eq_or_ne u v with rfl | huv
      · unfold good isGoodSlotF
        have h1 := cont_replaceBlock_disjoint (XM1 (mv u)) x (hXM1_lt _ (hmv_lt u)) (Or.inl (show s_slot u - 2 * r + r ≤ s_slot u by simp [s_slot]; omega))
        have h2 := cont_replaceBlock_disjoint (XM1 (mv u)) x (hXM1_lt _ (hmv_lt u)) (Or.inl (show s_slot u - r + r ≤ s_slot u by simp [s_slot]; omega))
        have h3 := (replaceBlock_spec (s_slot u) R' (XM1 (mv u)) x (hXM1_lt _ (hmv_lt u))).2.1
        have hgd : cont x (s_slot u - 2 * r) r = U₀ ∧ cont x (s_slot u - r) r = U₀ := by
          have := (by simpa [good, isGoodSlotF] using hgv : _ ∧ _ ∧ _); exact ⟨this.1, this.2.1⟩
        have hgv' : isGoodSlotF (s_slot u) r R' U₀ (XM (mv u)) (XM1 (mv u)) x = true := hgv
        unfold isGoodSlotF at hgv'
        rw [hgv', h1, h2, h3, hgd.1, hgd.2]; simp
      · unfold good isGoodSlotF
        have hdisj : (s_slot u + R' ≤ s_slot v) ∨ (s_slot v + R' ≤ s_slot u - 2 * r) := by
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · left; have := hslot_ord u v hlt; simp only [base, s_slot, w] at this ⊢; omega
          · right; have := hslot_ord v u hgt; simp only [base, s_slot, w] at this ⊢; omega
        have h1 := cont_replaceBlock_disjoint (s := s_slot v) (a := s_slot u - 2 * r) (w := r) (XM1 (mv v)) x (hXM1_lt _ (hmv_lt v)) (by rcases hdisj with h | h; exact Or.inl (by simp only [s_slot] at h ⊢; omega); exact Or.inr (by simp only [s_slot] at h ⊢; omega))
        have h2 := cont_replaceBlock_disjoint (s := s_slot v) (a := s_slot u - r) (w := r) (XM1 (mv v)) x (hXM1_lt _ (hmv_lt v)) (by rcases hdisj with h | h; exact Or.inl (by simp only [s_slot] at h ⊢; omega); exact Or.inr (by simp only [s_slot] at h ⊢; omega))
        have h3 := cont_replaceBlock_disjoint (a := s_slot u) (w := R') (XM1 (mv v)) x (hXM1_lt _ (hmv_lt v)) (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by simp only [s_slot] at h ⊢; omega))
        simp only [h1, h2, h3]
    · rcases eq_or_ne u v with rfl | huv
      · unfold good isGoodSlotF
        have h1 := cont_replaceBlock_disjoint (XM (mv u)) x (hXM_lt _ (hmv_lt u)) (Or.inl (show s_slot u - 2 * r + r ≤ s_slot u by simp [s_slot]; omega))
        have h2 := cont_replaceBlock_disjoint (XM (mv u)) x (hXM_lt _ (hmv_lt u)) (Or.inl (show s_slot u - r + r ≤ s_slot u by simp [s_slot]; omega))
        have h3 := (replaceBlock_spec (s_slot u) R' (XM (mv u)) x (hXM_lt _ (hmv_lt u))).2.1
        have hgd : cont x (s_slot u - 2 * r) r = U₀ ∧ cont x (s_slot u - r) r = U₀ := by
          have := (by simpa [good, isGoodSlotF] using hgv : _ ∧ _ ∧ _); exact ⟨this.1, this.2.1⟩
        have hgv' : isGoodSlotF (s_slot u) r R' U₀ (XM (mv u)) (XM1 (mv u)) x = true := hgv
        unfold isGoodSlotF at hgv'
        rw [hgv', h1, h2, h3, hgd.1, hgd.2]; simp
      · unfold good isGoodSlotF
        have hdisj : (s_slot u + R' ≤ s_slot v) ∨ (s_slot v + R' ≤ s_slot u - 2 * r) := by
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · left; have := hslot_ord u v hlt; simp only [base, s_slot, w] at this ⊢; omega
          · right; have := hslot_ord v u hgt; simp only [base, s_slot, w] at this ⊢; omega
        have h1 := cont_replaceBlock_disjoint (s := s_slot v) (a := s_slot u - 2 * r) (w := r) (XM (mv v)) x (hXM_lt _ (hmv_lt v)) (by rcases hdisj with h | h; exact Or.inl (by simp only [s_slot] at h ⊢; omega); exact Or.inr (by simp only [s_slot] at h ⊢; omega))
        have h2 := cont_replaceBlock_disjoint (s := s_slot v) (a := s_slot u - r) (w := r) (XM (mv v)) x (hXM_lt _ (hmv_lt v)) (by rcases hdisj with h | h; exact Or.inl (by simp only [s_slot] at h ⊢; omega); exact Or.inr (by simp only [s_slot] at h ⊢; omega))
        have h3 := cont_replaceBlock_disjoint (a := s_slot u) (w := R') (XM (mv v)) x (hXM_lt _ (hmv_lt v)) (by rcases hdisj with h | h; exact Or.inl (by omega); exact Or.inr (by simp only [s_slot] at h ⊢; omega))
        simp only [h1, h2, h3]
    · rfl
  have hinv : ∀ u x, ι u (ι u x) = x := by
    intro u x
    by_cases hgu : good u x = true
    · have hgu' : good u (ι u x) = true := by rw [hgood_pres, hgu]
      have hgd : cont x (s_slot u) R' = XM (mv u) ∨ cont x (s_slot u) R' = XM1 (mv u) :=
        (by simpa [good, isGoodSlotF] using hgu : _ ∧ _ ∧ _).2.2
      simp only [ι, toggleF, good] at hgu hgu' ⊢
      simp only [hgu, ↓reduceIte] at hgu' ⊢
      simp only [hgu', ↓reduceIte]
      by_cases hM : cont x (s_slot u) R' = XM (mv u)
      · simp only [hM, ↓reduceIte]
        have hspec := replaceBlock_spec (s_slot u) R' (XM1 (mv u)) x (hXM1_lt _ (hmv_lt u))
        have hne' : cont (replaceBlock (s_slot u) R' (XM1 (mv u)) x) (s_slot u) R' ≠ XM (mv u) := by
          rw [hspec.2.1]; exact (hXM_ne _ (hmv_lt u)).symm
        simp only [hne', ↓reduceIte]
        funext e
        have hrep : replaceBlock (s_slot u) R' (XM (mv u)) (replaceBlock (s_slot u) R' (XM1 (mv u)) x) e =
            replaceBlock (s_slot u) R' (XM (mv u)) x e := by
          change (replaceBlock (s_slot u) R' (XM1 (mv u)) x e % 2 ^ s_slot u +
            2 ^ s_slot u * (XM (mv u) e + 2 ^ R' * (replaceBlock (s_slot u) R' (XM1 (mv u)) x e / 2 ^ (s_slot u + R')))) = _
          rw [hspec.1 e, hspec.2.2 e]; rfl
        rw [hrep, ← hM]; exact congrFun (replaceBlock_self (s_slot u) R' x) e
      · have hM1 : cont x (s_slot u) R' = XM1 (mv u) := hgd.resolve_left hM
        simp only [hM, ↓reduceIte]
        have hspec := replaceBlock_spec (s_slot u) R' (XM (mv u)) x (hXM_lt _ (hmv_lt u))
        simp only [hspec.2.1, ↓reduceIte]
        funext e
        have hrep : replaceBlock (s_slot u) R' (XM1 (mv u)) (replaceBlock (s_slot u) R' (XM (mv u)) x) e =
            replaceBlock (s_slot u) R' (XM1 (mv u)) x e := by
          change (replaceBlock (s_slot u) R' (XM (mv u)) x e % 2 ^ s_slot u +
            2 ^ s_slot u * (XM1 (mv u) e + 2 ^ R' * (replaceBlock (s_slot u) R' (XM (mv u)) x e / 2 ^ (s_slot u + R')))) = _
          rw [hspec.1 e, hspec.2.2 e]; rfl
        rw [hrep, ← hM1]; exact congrFun (replaceBlock_self (s_slot u) R' x) e
    · have hgf : isGoodSlotF (s_slot u) r R' U₀ (XM (mv u)) (XM1 (mv u)) x = false := Bool.eq_false_iff.2 hgu
      simp only [ι, toggleF, hgf, Bool.false_eq_true, ↓reduceIte]
  have hcomm : ∀ u v x, ι u (ι v x) = ι v (ι u x) := by
    intro u v x
    by_cases huv : u = v
    · subst huv; rfl
    · have hguv : good u (ι v x) = good u x := hgood_pres u v x
      have hgvu : good v (ι u x) = good v x := hgood_pres v u x
      have hdisj : (s_slot u + R' ≤ s_slot v) ∨ (s_slot v + R' ≤ s_slot u) := by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · left; have := hslot_ord u v hlt; simp only [base, s_slot, w] at this ⊢; omega
        · right; have := hslot_ord v u hgt; simp only [base, s_slot, w] at this ⊢; omega
      have hcont_u : cont (ι v x) (s_slot u) R' = cont x (s_slot u) R' := by
        simp only [ι, toggleF]
        split_ifs
        · exact cont_replaceBlock_disjoint _ _ (hXM1_lt _ (hmv_lt v)) hdisj
        · exact cont_replaceBlock_disjoint _ _ (hXM_lt _ (hmv_lt v)) hdisj
        · rfl
      have hcont_v : cont (ι u x) (s_slot v) R' = cont x (s_slot v) R' := by
        simp only [ι, toggleF]
        split_ifs
        · exact cont_replaceBlock_disjoint _ _ (hXM1_lt _ (hmv_lt u)) hdisj.symm
        · exact cont_replaceBlock_disjoint _ _ (hXM_lt _ (hmv_lt u)) hdisj.symm
        · rfl
      simp only [ι, toggleF, good] at hguv hgvu hcont_u hcont_v ⊢
      rw [hguv, hgvu, hcont_u, hcont_v]
      split_ifs
      all_goals try rfl
      all_goals rcases hdisj with h | h
      all_goals try exact replaceBlock_comm_disjoint _ _ x (by first | exact hXM1_lt _ (hmv_lt _) | exact hXM_lt _ (hmv_lt _)) (by first | exact hXM1_lt _ (hmv_lt _) | exact hXM_lt _ (hmv_lt _)) h
      all_goals exact (replaceBlock_comm_disjoint _ _ x (by first | exact hXM1_lt _ (hmv_lt _) | exact hXM_lt _ (hmv_lt _)) (by first | exact hXM1_lt _ (hmv_lt _) | exact hXM_lt _ (hmv_lt _)) h).symm
  have hS : ∀ u, ∀ x ∈ bpiece lam n_p, ι u x ∈ bpiece lam n_p := by
    intro u x hx
    simp only [ι, toggleF]
    split_ifs
    · rw [mem_bpiece] at hx ⊢
      intro e
      have hbd : s_slot u + R' ≤ lam e := by
        have := hslot_bd u e; simp only [base, s_slot, w] at this ⊢; omega
      have hpow : 2 ^ lam e = 2 ^ (s_slot u + R') * 2 ^ (lam e - (s_slot u + R')) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul,
        (replaceBlock_spec (s_slot u) R' (XM1 (mv u)) x (hXM1_lt _ (hmv_lt u))).2.2 e,
        Nat.div_div_eq_div_mul, ← hpow]
      exact hx e
    · rw [mem_bpiece] at hx ⊢
      intro e
      have hbd : s_slot u + R' ≤ lam e := by
        have := hslot_bd u e; simp only [base, s_slot, w] at this ⊢; omega
      have hpow : 2 ^ lam e = 2 ^ (s_slot u + R') * 2 ^ (lam e - (s_slot u + R')) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul,
        (replaceBlock_spec (s_slot u) R' (XM (mv u)) x (hXM_lt _ (hmv_lt u))).2.2 e,
        Nat.div_div_eq_div_mul, ← hpow]
      exact hx e
    · exact hx
  -- Note: φ(ι u x) = φ x + Δ u x holds for x ∈ bpiece lam n_p!
  -- Restrict to the subtype {x // x ∈ bpiece lam n_p} or prove φ(ι u x) = φ x + Δ u x on a patched ι' that acts only on bpiece lam n_p.
  -- Even cleaner: restrict commuting_involution_bound to bpiece lam n_p by defining φ_P x = if x ∈ bpiece lam n_p then φ x else 0?
  -- Wait: hφ in commuting_involution_bound is ∀ u x, so let's define ι_P u x = if x ∈ bpiece lam n_p then ι u x else x and Δ_P u x = if x ∈ bpiece lam n_p then Δ u x else 0!
  let ι_P : Fin K → (Fin t → ℕ) → (Fin t → ℕ) := fun u x => if x ∈ bpiece lam n_p then ι u x else x
  let good_P : Fin K → (Fin t → ℕ) → Bool := fun u x => if x ∈ bpiece lam n_p then good u x else false
  let Δ_P : Fin K → (Fin t → ℕ) → ℝ := fun u x => if x ∈ bpiece lam n_p then Δ u x else 0
  have hφ_P : ∀ u x, φ (ι_P u x) = φ x + Δ_P u x := by
    intro u x
    by_cases hx : x ∈ bpiece lam n_p
    · simp only [ι_P, Δ_P, hx, ↓reduceIte]
      by_cases hgu : good u x = true
      · simp only [Δ, hgu, ↓reduceIte]
        have hβ_slot : ∀ j, ∀ kk < 2 * r + R', eps2 (β j) (s_slot u - 2 * r + kk) = b_H j := by
          intro j kk hkk
          apply hH j; rw [Finset.mem_Ico]
          have hu := u.2
          rw [show s_slot u - 2 * r = base u by simp [s_slot]]
          simp only [base]; constructor <;> nlinarith
        have hds : ∀ j : Fin m, (S (ι u x) j : ℝ) - (S x j : ℝ) =
            if cont x (s_slot u) R' = XM (mv u) then (deltaT (dotZ (c j) Y) (dotZZ (c j) (Z (mv u))) : ℝ)
            else -(deltaT (dotZ (c j) Y) (dotZZ (c j) (Z (mv u))) : ℝ) := by
          intro j
          have h1 := toggleF_digit_sum hW (c j) (hc j) Y hY_le (hcY j) (Z (mv u))
            (hM_dot _ (hmv_lt u) j) (hX0 _ (hmv_lt u)) hr_bound hR_bound (β j) (hb_H j)
            (by simp [s_slot]) (hβ_slot j) x (hXM_lt _ (hmv_lt u)) (hXM1_lt _ (hmv_lt u))
            hgu (hpos x hx j) (hhi x hx j) (hpos _ (hS u x hx) j) (hhi _ (hS u x hx) j)
          by_cases hM : cont x (s_slot u) R' = XM (mv u)
          · have h1' : (S (ι u x) j : ℤ) - (S x j : ℤ) = deltaT (dotZ (c j) Y) (dotZZ (c j) (Z (mv u))) := by
              simpa [S, ι, U₀, XM, XM1, hM] using h1
            simp only [hM, ↓reduceIte]; exact_mod_cast h1'
          · have h1' : (S (ι u x) j : ℤ) - (S x j : ℤ) = -deltaT (dotZ (c j) Y) (dotZZ (c j) (Z (mv u))) := by
              simpa [S, ι, U₀, XM, XM1, hM] using h1
            simp only [hM, ↓reduceIte]; exact_mod_cast h1'
        have hsub : φ (ι u x) - φ x =
            if cont x (s_slot u) R' = XM (mv u) then δ u else -δ u := by
          simp only [φ, δ]
          rw [← Finset.sum_sub_distrib]
          by_cases hM : cont x (s_slot u) R' = XM (mv u)
          · simp only [hM, ↓reduceIte]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj := hds j; simp only [hM, ↓reduceIte] at hj
            rw [← mul_sub, hj]
          · simp only [hM, ↓reduceIte, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj := hds j; simp only [hM, ↓reduceIte] at hj
            rw [← mul_sub, hj]; ring
        linarith
      · have hgf : good u x = false := Bool.eq_false_iff.2 hgu
        have hgf' : isGoodSlotF (s_slot u) r R' U₀ (XM (mv u)) (XM1 (mv u)) x = false := hgf
        simp only [ι, toggleF, Δ, hgf, hgf', Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [ι_P, Δ_P, hx, ↓reduceIte, add_zero]
  have hΔinv_P : ∀ u v x, u ≠ v → Δ_P u (ι_P v x) = Δ_P u x := by
    intro u v x huv
    by_cases hx : x ∈ bpiece lam n_p
    · have hxv : ι v x ∈ bpiece lam n_p := hS v x hx
      simp only [ι_P, Δ_P, hx, hxv, ↓reduceIte, Δ]
      rw [hgood_pres u v x]
      have hdisj : (s_slot u + R' ≤ s_slot v) ∨ (s_slot v + R' ≤ s_slot u) := by
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · left; have := hslot_ord u v hlt; simp only [base, s_slot, w] at this ⊢; omega
        · right; have := hslot_ord v u hgt; simp only [base, s_slot, w] at this ⊢; omega
      have hcont_u : cont (ι v x) (s_slot u) R' = cont x (s_slot u) R' := by
        simp only [ι, toggleF]
        split_ifs
        · exact cont_replaceBlock_disjoint _ _ (hXM1_lt _ (hmv_lt v)) hdisj
        · exact cont_replaceBlock_disjoint _ _ (hXM_lt _ (hmv_lt v)) hdisj
        · rfl
      rw [hcont_u]
    · simp only [ι_P, Δ_P, hx, ↓reduceIte]
  -- Step 1: Orbit averaging via commuting_involution_bound
  have horbit := commuting_involution_bound (bpiece lam n_p) ι_P φ good_P δ Δ_P
    (fun u x hx => by simp only [ι_P, hx, ↓reduceIte]; exact hS u x hx)
    (fun u x => by
      by_cases hx : x ∈ bpiece lam n_p
      · simp only [ι_P, hx, hS u x hx, ↓reduceIte]; exact hinv u x
      · simp only [ι_P, hx, ↓reduceIte])
    (fun u v x => by
      by_cases hx : x ∈ bpiece lam n_p
      · simp only [ι_P, hx, hS u x hx, hS v x hx, ↓reduceIte]; exact hcomm u v x
      · simp only [ι_P, hx, ↓reduceIte])
    hφ_P hΔinv_P
    (fun u x => by
      by_cases hx : x ∈ bpiece lam n_p
      · simp only [good_P, Δ_P, hx, ↓reduceIte, Δ]
        refine ⟨fun hgf => by simp [hgf], fun hgt => by simp only [hgt, ↓reduceIte]; split_ifs <;> simp⟩
      · simp only [good_P, Δ_P, hx, ↓reduceIte]; exact ⟨fun _ => trivial, fun h => absurd h Bool.false_ne_true⟩)
  -- Step 2: Factor the RHS average over the K disjoint slots via prod_slot_avg_bpiece
  have hP_pos : (0 : ℝ) < ((bpiece lam n_p).card : ℝ) := by
    have hcP : (bpiece lam n_p).card = ∏ e : Fin t, 2 ^ lam e := by
      unfold bpiece dyad; rw [Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun e _ => ?_; rw [Nat.card_Ico, mul_add, mul_one, Nat.add_sub_cancel_left]
    rw [hcP]; positivity
  have hstep2 : (∑ x ∈ bpiece lam n_p, ∏ u : Fin K, if good_P u x then |Real.cos (Real.pi * δ u)| else 1) /
      ((bpiece lam n_p).card : ℝ) =
      ∏ u : Fin K, (1 - p₁ * (1 - |Real.cos (Real.pi * δ u)|)) := by
    have hrew : (∑ x ∈ bpiece lam n_p, ∏ u : Fin K, if good_P u x then |Real.cos (Real.pi * δ u)| else 1) =
        ∑ x ∈ bpiece lam n_p, ∏ u : Fin K,
          if isGoodSlotF (2 * r) r R' U₀ (XM (mv u)) (XM1 (mv u)) (cont x (base u) w) then
            |Real.cos (Real.pi * δ u)| else 1 := by
      refine Finset.sum_congr rfl fun x hx => Finset.prod_congr rfl fun u _ => ?_
      simp only [good_P, hx, ↓reduceIte, good]
      have := isGoodSlotF_eq_cont (s := s_slot u) (r := r) (R' := R') (by simp [s_slot])
        U₀ (XM (mv u)) (XM1 (mv u)) x
      rw [show s_slot u - 2 * r = base u by simp [s_slot]] at this
      rw [this]
    rw [hrew, prod_slot_avg_bpiece lam n_p base (fun _ => w) hslot_ord hslot_bd
      (fun u v => if isGoodSlotF (2 * r) r R' U₀ (XM (mv u)) (XM1 (mv u)) v then |Real.cos (Real.pi * δ u)| else 1)]
    refine Finset.prod_congr rfl fun u _ => ?_
    have hterm : ∀ v : Fin t → ℕ,
        (if isGoodSlotF (2 * r) r R' U₀ (XM (mv u)) (XM1 (mv u)) v then |Real.cos (Real.pi * δ u)| else 1) =
        1 - (1 - |Real.cos (Real.pi * δ u)|) *
          (if isGoodSlotF (2 * r) r R' U₀ (XM (mv u)) (XM1 (mv u)) v then (1 : ℝ) else 0) := by
      intro v; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
    have htot : (∑ _v ∈ Fintype.piFinset (fun _ : Fin t => Finset.range (2 ^ w)), (1 : ℝ)) /
        (2 : ℝ) ^ (t * w) = 1 := by
      simp only [Finset.sum_const, Fintype.card_piFinset, Finset.card_range, nsmul_eq_mul, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rw [← pow_mul, mul_comm]
      exact div_self (by positivity)
    rw [htot, mul_div_assoc, goodSlotF_prob U₀ (XM (mv u)) (XM1 (mv u)) hU₀_lt
      (hXM_lt _ (hmv_lt u)) (hXM1_lt _ (hmv_lt u)) (hXM_ne _ (hmv_lt u))]
    simp only [p₁]; ring
  -- Step 3: Apply toggle_slot_contraction and toggle_gen_dist_lower
  have hstep3 : ∏ u : Fin K, (1 - p₁ * (1 - |Real.cos (Real.pi * δ u)|)) ≤
      Real.exp (-2 * p₁ * ∑ u : Fin K, (distInt (δ u)) ^ 2) := by
    have h1 : ∏ u : Fin K, (1 - p₁ * (1 - |Real.cos (Real.pi * δ u)|)) ≤
        ∏ u : Fin K, Real.exp (-2 * p₁ * (distInt (δ u)) ^ 2) := by
      refine prod_le_prod_real Finset.univ _ _ ?_ (fun u _ => toggle_slot_contraction (by positivity) (δ u))
      intro u _
      have hp1_le1 : p₁ ≤ 1 := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ (t * (2 * r + R')) := by
          have : 1 ≤ t * (2 * r + R') := by nlinarith
          exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (t * (2 * r + R')) from Nat.pow_le_pow_right (by norm_num) this)
        exact (div_le_one (by positivity)).2 this
      have hcos_le1 : |Real.cos (Real.pi * δ u)| ≤ 1 := abs_cos_le_one _
      have hcos_nn : 0 ≤ |Real.cos (Real.pi * δ u)| := abs_nonneg _
      nlinarith
    rw [← Real.exp_sum, ← Finset.mul_sum] at h1
    exact h1
  -- Step 4: Lower bound ∑ u, distInt(δ u)^2 using toggle_gen_dist_lower and cyclic assignment
  let δ_gen : Fin q → Fin m → ℤ := fun i j => deltaT (dotZ (c j) Y) (dotZZ (c j) (Z i.1))
  have htog : ∀ j : Fin m, ∃ i₁ i₂ : Fin q, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ k : Fin m, δ_gen i₂ k - δ_gen i₁ k = if k = j then s else 0 := by
    intro j
    obtain ⟨_, hstep, hhit⟩ := hGen
    obtain ⟨k, hk, hne⟩ := hhit j
    obtain ⟨j', hj'pm, hj'other⟩ := hstep k hk
    have hjj' : j' = j := by
      by_contra hne'
      exact hne (hj'other j (Ne.symm hne'))
    subst j'
    refine ⟨⟨k, hk⟩, ⟨(k + 1) % q, Nat.mod_lt _ (by omega)⟩,
      deltaT (dotZ (c j) Y) (dotZZ (c j) (Z ((k + 1) % q))) - deltaT (dotZ (c j) Y) (dotZZ (c j) (Z k)),
      hj'pm, fun k' => ?_⟩
    by_cases hk' : k' = j
    · subst k'; simp [δ_gen]
    · simp only [δ_gen, hk', ↓reduceIte, q]
      have := hj'other k' hk'
      omega
  obtain ⟨i₀, hi₀⟩ := toggle_gen_dist_lower (by omega : 0 < q) (by omega : 0 < m) δ_gen γ htog
  -- Count how many slots u : Fin K have mv u = i₀.1: at least K / q
  have hcnt : K / q ≤ (Finset.univ.filter (fun u : Fin K => mv u = i₀.1)).card := by
    set S_i := Finset.univ.filter (fun u : Fin K => mv u = i₀.1)
    let f : ℕ → Fin K := fun j => if hj : j * q + i₀.1 < K then ⟨j * q + i₀.1, hj⟩ else ⟨0, by omega⟩
    have hmaps : Set.MapsTo f (Finset.range (K / q) : Set ℕ) (S_i : Set (Fin K)) := by
      intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      have hlt : j * q + i₀.1 < K := by
        have h1 : (j + 1) * q ≤ (K / q) * q := Nat.mul_le_mul_right q hj
        have h2 : (K / q) * q ≤ K := Nat.div_mul_le_self K q
        have h3 := i₀.2
        nlinarith
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [f, hlt, ↓reduceDIte, mv]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₀.2]
    have hinj' : Set.InjOn f (Finset.range (K / q) : Set ℕ) := by
      intro a ha b hb hEq
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      have hlt_a : a * q + i₀.1 < K := by
        have := Nat.div_mul_le_self K q; have := i₀.2; nlinarith
      have hlt_b : b * q + i₀.1 < K := by
        have := Nat.div_mul_le_self K q; have := i₀.2; nlinarith
      simp only [f, hlt_a, hlt_b, ↓reduceDIte] at hEq
      have hval := congrArg Fin.val hEq
      dsimp at hval
      have : a * q = b * q := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) this
    have := Finset.card_le_card_of_injOn f hmaps hinj'
    simpa using this
  have hsum_ge : ((K / q : ℕ) : ℝ) * ((∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ))) ≤
      ∑ u : Fin K, (distInt (δ u)) ^ 2 := by
    have hsub_sum : ∑ u ∈ Finset.univ.filter (fun u : Fin K => mv u = i₀.1), (distInt (δ u)) ^ 2 ≤
        ∑ u : Fin K, (distInt (δ u)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hconst_le : ∀ u ∈ Finset.univ.filter (fun u : Fin K => mv u = i₀.1),
        (∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ)) ≤ (distInt (δ u)) ^ 2 := by
      intro u hu
      have hmu : mv u = i₀.1 := (Finset.mem_filter.1 hu).2
      have hδ_eq : δ u = ∑ j : Fin m, γ j * (δ_gen i₀ j : ℝ) := by
        simp only [δ, δ_gen, hmu]
      rw [hδ_eq]
      have hsq := pow_le_pow_left₀ (by positivity) hi₀ 2
      have h4m : (0 : ℝ) < 4 * (m : ℝ) := by positivity
      have hlhs : (Real.sqrt (∑ j : Fin m, (distInt (γ j)) ^ 2) / (2 * Real.sqrt (m : ℝ))) ^ 2 =
          (∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ)) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (by positivity)]
        ring
      rwa [hlhs] at hsq
    calc ((K / q : ℕ) : ℝ) * ((∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ)))
        ≤ ((Finset.univ.filter (fun u : Fin K => mv u = i₀.1)).card : ℝ) *
            ((∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
      _ = ∑ _u ∈ Finset.univ.filter (fun u : Fin K => mv u = i₀.1),
            ((∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin K => mv u = i₀.1), (distInt (δ u)) ^ 2 :=
          Finset.sum_le_sum hconst_le
      _ ≤ ∑ u : Fin K, (distInt (δ u)) ^ 2 := hsub_sum
  -- Compare 2 * p₁ * (K / q) / (4 * m) ≥ c_F * L = p₁ * L / (64 * q * m * w)
  have hKq_ge : (L : ℝ) / (32 * (q : ℝ) * (w : ℝ)) ≤ ((K / q : ℕ) : ℝ) := by
    have hnat : L ≤ 32 * q * w * (K / q) := by
      -- L / 8 ≤ lenI, K = lenI / w ≥ 2q, so w * K ≥ lenI - w ≥ L/8 - w, and q * (K / q) ≥ K - q ≥ K / 2
      have h1 : (K / q) * q + q > K := by
        have := Nat.div_add_mod K q; have := Nat.mod_lt K (by omega : 0 < q); nlinarith
      have h2 : K ≤ 2 * (K / q) * q := by
        have : q ≤ (K / q) * q := by
          have : 1 ≤ K / q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).2 (by omega)
          nlinarith
        nlinarith
      have h3 : lenI < (K + 1) * w := by
        have := Nat.div_add_mod lenI w; have := Nat.mod_lt lenI hw_pos; nlinarith
      have h4 : (K + 1) ≤ 2 * K := by omega
      have h5 : L ≤ 8 * (L / 8) + 7 := by omega
      -- Wait: L ≤ 8 * lenI + 7 < 8 * (2 * K) * w + 16 * q * w ≤ 32 * q * w * (K / q) + ...
      -- Tighter: since L ≥ 16 * q * w, L / 8 ≥ 2 * q * w, so K ≥ 2 * q ≥ 4, K + 1 ≤ 3/2 * K
      -- Even simpler: 32 * (K / q) * q * w = 16 * (2 * (K / q) * q) * w ≥ 16 * K * w.
      -- And 16 * K * w = 8 * K * w + 8 * K * w ≥ 8 * (lenI - w) + 16 * q * w ≥ 8 * lenI + 8 * w ≥ 8 * (L / 8) + 8 ≥ L!
      have h7 : lenI ≤ K * w + w := by
        have := Nat.div_add_mod lenI w; have := Nat.mod_lt lenI hw_pos; nlinarith
      have h8 : 8 * w ≤ 8 * K * w := by nlinarith
      have h9 : 8 * (L / 8) + 8 ≤ 16 * K * w := by
        have hlen8 : 8 * (L / 8) ≤ 8 * lenI := Nat.mul_le_mul_left 8 hlenI
        nlinarith
      have h10 : 16 * K * w ≤ 32 * q * w * (K / q) := by nlinarith
      omega
    have hR : (L : ℝ) ≤ 32 * (q : ℝ) * (w : ℝ) * ((K / q : ℕ) : ℝ) := by exact_mod_cast hnat
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * (q : ℝ) * (w : ℝ))).2 (by linarith)
  have hexp_le : -2 * p₁ * ∑ u : Fin K, (distInt (δ u)) ^ 2 ≤
      -c_F * (L : ℝ) * ∑ j : Fin m, (distInt (γ j)) ^ 2 := by
    have hD_nn : 0 ≤ ∑ j : Fin m, (distInt (γ j)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp1_nn : 0 ≤ p₁ := by positivity
    have h1 : c_F * (L : ℝ) * ∑ j : Fin m, (distInt (γ j)) ^ 2 ≤
        2 * p₁ * (((K / q : ℕ) : ℝ) * ((∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ)))) := by
      have heq : c_F * (L : ℝ) * ∑ j : Fin m, (distInt (γ j)) ^ 2 =
          2 * p₁ * (((L : ℝ) / (32 * (q : ℝ) * (w : ℝ))) *
            ((∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ)))) := by
        simp only [c_F, w]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKq_ge (by positivity)) (by positivity)
    have h2 : 2 * p₁ * (((K / q : ℕ) : ℝ) * ((∑ j : Fin m, (distInt (γ j)) ^ 2) / (4 * (m : ℝ)))) ≤
        2 * p₁ * ∑ u : Fin K, (distInt (δ u)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hP_pos.le]
  calc ‖∑ x ∈ bpiece lam n_p, D6Section36.ee (φ x)‖ / ((bpiece lam n_p).card : ℝ)
      ≤ (∑ x ∈ bpiece lam n_p, ∏ u : Fin K, if good_P u x then |Real.cos (Real.pi * δ u)| else 1) /
          ((bpiece lam n_p).card : ℝ) :=
        div_le_div_of_nonneg_right horbit hP_pos.le
    _ = ∏ u : Fin K, (1 - p₁ * (1 - |Real.cos (Real.pi * δ u)|)) := hstep2
    _ ≤ Real.exp (-2 * p₁ * ∑ u : Fin K, (distInt (δ u)) ^ 2) := hstep3
    _ ≤ Real.exp (-c_F * (L : ℝ) * ∑ j : Fin m, (distInt (γ j)) ^ 2) := Real.exp_le_exp.2 hexp_le

/-- **Paper: D6 §4.4, Lemma `lem:F`, parameter lower bound `c_F ≥ c(C₀, t, m) W^{-4t} / log W`**:
when `r, M, R'` are chosen minimally (within a factor of 2 of their defining lower bounds),
`2 r + R' ≤ 4 log₂ W + O_{C₀, t, m, C}(1)` so `p₁ ≥ c₁ W^{-4t}` and
`c_F = p₁ / (64 (2m) m (2r + R')) ≥ c(C₀, t, m, C) W^{-4t} / log W` for all `W ≥ 2`. -/
theorem lem_F_cF_lower (t m C₀ C : ℕ) (ht : 1 ≤ t) (hm : 1 ≤ m) (hC₀ : 1 ≤ C₀) :
    ∃ c_const : ℝ, 0 < c_const ∧
      ∀ (W r M R' : ℕ), 2 ≤ W →
        (2 : ℝ) ^ r ≤ 2 * (4 * (W : ℝ) * ((C₀ + 2 : ℕ) : ℝ) ^ 2 * (t : ℝ) * ((m + 1 : ℕ) : ℝ)) →
        (2 : ℝ) ^ M ≤ 2 * (4 * (W : ℝ) * (C₀ : ℝ) * (t : ℝ) * (C : ℝ) + (C : ℝ) + 1) →
        (2 : ℝ) ^ R' ≤ 2 * ((2 : ℝ) ^ (M + 5) * ((W : ℝ) * (C₀ : ℝ) * (t : ℝ) * ((m + 1 : ℕ) : ℝ))) →
        1 ≤ 2 * r + R' →
        let q : ℕ := 2 * m
        let p₁ : ℝ := 2 / (2 : ℝ) ^ (t * (2 * r + R'))
        let c_F : ℝ := p₁ / (64 * (q : ℝ) * (m : ℝ) * ((2 * r + R' : ℕ) : ℝ))
        c_const * (W : ℝ) ^ (-(4 * (t : ℤ))) / Real.log (W : ℝ) ≤ c_F := by
  let A_r : ℝ := 8 * ((C₀ + 2 : ℕ) : ℝ) ^ 2 * (t : ℝ) * ((m + 1 : ℕ) : ℝ)
  let A_M : ℝ := 2 * (4 * (C₀ : ℝ) * (t : ℝ) * (C : ℝ) + (C : ℝ) + 1)
  let A_R : ℝ := 64 * A_M * (C₀ : ℝ) * (t : ℝ) * ((m + 1 : ℕ) : ℝ)
  let B_pow : ℝ := A_r ^ 2 * A_R
  have hAr_pos : 0 < A_r := by positivity
  have hAM_pos : 0 < A_M := by positivity
  have hAR_pos : 0 < A_R := by positivity
  have hB_pos : 0 < B_pow := by positivity
  have hB_ge1 : 1 ≤ B_pow := by
    have h1 : 1 ≤ A_r := by
      have hC : (1 : ℝ) ≤ ((C₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ C₀ + 2)
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hmR : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hsq : 1 ≤ ((C₀ + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hct : 1 ≤ ((C₀ + 2 : ℕ) : ℝ) ^ 2 * (t : ℝ) := by nlinarith
      have hctm : 1 ≤ ((C₀ + 2 : ℕ) : ℝ) ^ 2 * (t : ℝ) * ((m + 1 : ℕ) : ℝ) := by nlinarith
      dsimp only [A_r]; linarith
    have h2 : 1 ≤ A_M := by
      dsimp only [A_M]; linarith [show (0 : ℝ) ≤ 4 * (C₀ : ℝ) * (t : ℝ) * (C : ℝ) + (C : ℝ) by positivity]
    have h3 : 1 ≤ A_R := by
      have hC₀R : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hmR : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      dsimp only [A_R]
      have hct : 1 ≤ (C₀ : ℝ) * (t : ℝ) := by nlinarith
      have hctm : 1 ≤ (C₀ : ℝ) * (t : ℝ) * ((m + 1 : ℕ) : ℝ) := by nlinarith
      nlinarith
    dsimp only [B_pow]
    have : 1 ≤ A_r ^ 2 := by nlinarith
    nlinarith
  let K_log : ℝ := (4 + Real.log B_pow / Real.log 2) / Real.log 2
  have hKlog_pos : 0 < K_log := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogB : 0 ≤ Real.log B_pow := Real.log_nonneg hB_ge1
    dsimp only [K_log]; positivity
  refine ⟨2 / (64 * (2 * (m : ℝ)) * (m : ℝ) * K_log * B_pow ^ t), by positivity, ?_⟩
  intro W r M R' hW hr_up hM_up hR_up hw_pos q p₁ c_F
  have hW_ge2 : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hW_pos : (0 : ℝ) < (W : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogW_ge : Real.log 2 ≤ Real.log (W : ℝ) := Real.log_le_log (by norm_num) hW_ge2
  have hlogW_pos : 0 < Real.log (W : ℝ) := lt_of_lt_of_le hlog2_pos hlogW_ge
  -- 1. Bound 2^(2r + R') ≤ B_pow * W^4
  have h2r_le : (2 : ℝ) ^ r ≤ A_r * (W : ℝ) := by
    have : 2 * (4 * (W : ℝ) * ((C₀ + 2 : ℕ) : ℝ) ^ 2 * (t : ℝ) * ((m + 1 : ℕ) : ℝ)) = A_r * (W : ℝ) := by
      dsimp only [A_r]; ring
    linarith
  have h2M_le : (2 : ℝ) ^ M ≤ A_M * (W : ℝ) := by
    have h1 : 2 * (4 * (W : ℝ) * (C₀ : ℝ) * (t : ℝ) * (C : ℝ) + (C : ℝ) + 1) ≤ A_M * (W : ℝ) := by
      dsimp only [A_M]
      have hnn : 0 ≤ (C : ℝ) + 1 := by positivity
      nlinarith
    exact hM_up.trans h1
  have h2R_le : (2 : ℝ) ^ R' ≤ A_R * (W : ℝ) ^ 2 := by
    have hpow5 : (2 : ℝ) ^ (M + 5) = 32 * (2 : ℝ) ^ M := by rw [pow_add]; ring
    rw [hpow5] at hR_up
    have h1 : 2 * (32 * (2 : ℝ) ^ M * ((W : ℝ) * (C₀ : ℝ) * (t : ℝ) * ((m + 1 : ℕ) : ℝ))) ≤
        2 * (32 * (A_M * (W : ℝ)) * ((W : ℝ) * (C₀ : ℝ) * (t : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
      gcongr
    have h2 : 2 * (32 * (A_M * (W : ℝ)) * ((W : ℝ) * (C₀ : ℝ) * (t : ℝ) * ((m + 1 : ℕ) : ℝ))) =
        A_R * (W : ℝ) ^ 2 := by dsimp only [A_R]; ring
    linarith
  have h2w_le : (2 : ℝ) ^ (2 * r + R') ≤ B_pow * (W : ℝ) ^ 4 := by
    have hpow : (2 : ℝ) ^ (2 * r + R') = ((2 : ℝ) ^ r) ^ 2 * (2 : ℝ) ^ R' := by
      rw [pow_add, mul_comm 2 r, pow_mul]
    rw [hpow]
    have hsq : ((2 : ℝ) ^ r) ^ 2 ≤ (A_r * (W : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2r_le 2
    calc ((2 : ℝ) ^ r) ^ 2 * (2 : ℝ) ^ R'
        ≤ (A_r * (W : ℝ)) ^ 2 * (A_R * (W : ℝ) ^ 2) :=
          mul_le_mul hsq h2R_le (by positivity) (by positivity)
      _ = B_pow * (W : ℝ) ^ 4 := by dsimp only [B_pow]; ring
  -- 2. Bound 2^(t * (2r + R')) ≤ B_pow^t * W^(4t)
  have h2tw_le : (2 : ℝ) ^ (t * (2 * r + R')) ≤ B_pow ^ t * (W : ℝ) ^ (4 * t) := by
    rw [mul_comm, pow_mul]
    calc ((2 : ℝ) ^ (2 * r + R')) ^ t
        ≤ (B_pow * (W : ℝ) ^ 4) ^ t := pow_le_pow_left₀ (by positivity) h2w_le t
      _ = B_pow ^ t * (W : ℝ) ^ (4 * t) := by rw [mul_pow, ← pow_mul]
  -- 3. Bound (2r + R' : ℝ) ≤ K_log * log W
  have hw_le : ((2 * r + R' : ℕ) : ℝ) ≤ K_log * Real.log (W : ℝ) := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * r + R')) h2w_le
    rw [Real.log_pow, Real.log_mul hB_pos.ne' (by positivity), Real.log_pow] at hlog
    have hdiv : ((2 * r + R' : ℕ) : ℝ) ≤ (Real.log B_pow + 4 * Real.log (W : ℝ)) / Real.log 2 := by
      push_cast at hlog ⊢
      rw [le_div_iff₀ hlog2_pos]; linarith
    have hB_le : Real.log B_pow ≤ (Real.log B_pow / Real.log 2) * Real.log (W : ℝ) := by
      have hlogB_nn : 0 ≤ Real.log B_pow := Real.log_nonneg hB_ge1
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogW_ge hlogB_nn
    have hnum : (Real.log B_pow + 4 * Real.log (W : ℝ)) / Real.log 2 ≤ K_log * Real.log (W : ℝ) := by
      dsimp only [K_log]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
    exact hdiv.trans hnum
  -- 4. Combine into c_F lower bound
  have hW_zpow : (W : ℝ) ^ (-(4 * (t : ℤ))) = ((W : ℝ) ^ (4 * t))⁻¹ := by
    rw [zpow_neg, ← zpow_natCast]; push_cast; rfl
  have hden_le : 64 * (q : ℝ) * (m : ℝ) * ((2 * r + R' : ℕ) : ℝ) * (2 : ℝ) ^ (t * (2 * r + R')) ≤
      64 * (2 * (m : ℝ)) * (m : ℝ) * (K_log * Real.log (W : ℝ)) * (B_pow ^ t * (W : ℝ) ^ (4 * t)) := by
    have hqR : (q : ℝ) = 2 * (m : ℝ) := by simp [q]
    rw [hqR]
    have h1 : ((2 * r + R' : ℕ) : ℝ) * (2 : ℝ) ^ (t * (2 * r + R')) ≤
        (K_log * Real.log (W : ℝ)) * (B_pow ^ t * (W : ℝ) ^ (4 * t)) :=
      mul_le_mul hw_le h2tw_le (by positivity) (by positivity)
    have hcoeff : (0 : ℝ) ≤ 64 * (2 * (m : ℝ)) * (m : ℝ) := by positivity
    calc 64 * (2 * (m : ℝ)) * (m : ℝ) * ((2 * r + R' : ℕ) : ℝ) * (2 : ℝ) ^ (t * (2 * r + R'))
        = (64 * (2 * (m : ℝ)) * (m : ℝ)) * (((2 * r + R' : ℕ) : ℝ) * (2 : ℝ) ^ (t * (2 * r + R'))) := by ring
      _ ≤ (64 * (2 * (m : ℝ)) * (m : ℝ)) * ((K_log * Real.log (W : ℝ)) * (B_pow ^ t * (W : ℝ) ^ (4 * t))) :=
          mul_le_mul_of_nonneg_left h1 hcoeff
      _ = 64 * (2 * (m : ℝ)) * (m : ℝ) * (K_log * Real.log (W : ℝ)) * (B_pow ^ t * (W : ℝ) ^ (4 * t)) := by ring
  have hcF_eq : c_F = 2 / (64 * (q : ℝ) * (m : ℝ) * ((2 * r + R' : ℕ) : ℝ) * (2 : ℝ) ^ (t * (2 * r + R'))) := by
    simp only [c_F, p₁]; rw [div_div]; congr 1; ring
  have hlhs_eq : 2 / (64 * (2 * (m : ℝ)) * (m : ℝ) * K_log * B_pow ^ t) *
      (W : ℝ) ^ (-(4 * (t : ℤ))) / Real.log (W : ℝ) =
      2 / (64 * (2 * (m : ℝ)) * (m : ℝ) * (K_log * Real.log (W : ℝ)) * (B_pow ^ t * (W : ℝ) ^ (4 * t))) := by
    rw [hW_zpow]; field_simp [hW_pos.ne', hlogW_pos.ne', hKlog_pos.ne', hB_pos.ne']
  rw [hcF_eq, hlhs_eq]
  have hw_posR : (0 : ℝ) < ((2 * r + R' : ℕ) : ℝ) := by exact_mod_cast hw_pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hq_posR : (0 : ℝ) < (q : ℝ) := by simp only [q]; positivity
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le

end DigitSums.D6PFWhole

#print axioms DigitSums.D6PFWhole.exists_v0
#print axioms DigitSums.D6PFWhole.prod_slot_avg_bpiece
#print axioms DigitSums.D6PFWhole.commuting_involution_bound
#print axioms DigitSums.D6PFWhole.lem_P_piece
#print axioms DigitSums.D6PFWhole.lem_P_box
#print axioms DigitSums.D6PFWhole.lem_P_boxCirc
#print axioms DigitSums.D6PFWhole.lem_F_piece
#print axioms DigitSums.D6PFWhole.lem_F_cF_lower
