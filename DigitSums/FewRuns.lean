import DigitSums.ParityCarries

/-!
# Paper III, Section 9: integers with few runs — Lemma `lem:parity` (and Lemma `lem:collars`)

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:fewruns`.

`lemma_parity_III` (Lemma `lem:parity`): for `n ≥ 2` with `L` binary digits, neither `2^k - 1`
with `k` odd nor a power of `4`, at least `2^{L-4}` odd `u` with `0 ≤ u ≤ n` have
`s(u) - s(n - u)` even (stated as `2^L ≤ 16 · #{…}`).

`lemma_collars` (Lemma `lem:collars`): with runs, collars `K_i` (the first `min(T, ℓ_i)`
positions of the run `R_i`), `W = ⋃ K_i` (`InW`) and `𝒞` (`InC`: on the collar of every run longer
than `T` the bits of `u` are not all equal to the digit of the run), every position below `L`
outside `W` is stuck for `u ∈ 𝒞`, and the carries `c_0, …, c_L` — so the stuck positions and
`c_L` — depend only on the bits of `u` at `W`. A run is described by its start `k` (`IsRunStart`:
`k = 0` or the digit changes at `k`) and the positions after it with the same digit.

`card_not_InC_le` (eq:fr-Cc): at most `r 2^{L-T}` of the `u < 2^L` lie outside `𝒞`.

The proof of `lem:parity` follows the paper. The chain of carries is the one of Paper IIa,
Lemma 1 (`Classification.lean`); `s(u) - s(n - u)` is even exactly when the number of stuck
positions is (`even_D_iff`, from Lemma 1 (b)). If `n` is one run (`n = 2^L - 1`, `L` even) or
`n = 2^{L-1}` (`L` even) the stuck positions are computed directly. Otherwise, with `a` the
length of the lowest run, the paper's involution, which changes only the bits `a` and `a + 1` of
`u`, flips the parity of the number of stuck positions (`parity_core`). One difference: the paper
shows that at least half of its set `E` has `c_L = 0`; here the involution is applied to the
`u ∈ E` whose part above position `a + 1` is below `⌊n / 2^{a+2}⌋` (all of them `≤ n`; when
`a + 2 = L`, all of `E`), which gives the same count `2^{L-3}`. The proof of `lem:collars` is a
position-by-position induction (a free position lies in `W`) instead of the paper's induction
over runs.
-/

namespace DigitSums

open Finset

/-! ### Bits of `r + 2^k q` -/

theorem bit_add_mul_lt {k r q j : ℕ} (hj : j < k) : bit (r + 2 ^ k * q) j = bit r j := by
  rw [← bit_mod_two_pow hj, Nat.add_mul_mod_self_left, bit_mod_two_pow hj]

theorem bit_add_mul_ge {k r q j : ℕ} (hr : r < 2 ^ k) (hj : k ≤ j) :
    bit (r + 2 ^ k * q) j = bit q (j - k) := by
  unfold bit
  have e : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hr, zero_add]

theorem bit_zero_eq (q : ℕ) : bit q 0 = q % 2 := by simp [bit]

/-! ### The chain along the lowest run, and the parity of `s(u) - s(n - u)` -/

/-- For odd `u`, if the digits of `n` below `a` all equal `b₁`, then `c_j = 1 - b₁` for
`1 ≤ j ≤ a`. -/
theorem carry_first_run {n u a b₁ : ℕ} (hb : b₁ ≤ 1) (hu : bit u 0 = 1)
    (hrun : ∀ j < a, bit n j = b₁) : ∀ j, 1 ≤ j → j ≤ a → carry n u j = 1 - b₁ := by
  intro j hj1 hja
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h0 := hrun 0 (by omega)
      simp only [carry, h0]
      rcases (by omega : b₁ = 0 ∨ b₁ = 1) with rfl | rfl
      · simp [hu]
      · simp
    · have ih := ih (by omega) (by omega)
      have hb' := hrun j (by omega)
      simp only [carry]
      rw [ih, hb', ite_eq_right (by omega)]

/-- Carries agree from position `k` on if they agree at `k` and the bits from `k` on agree. -/
theorem carry_congr_above {M x x' k : ℕ} (hk : carry M x k = carry M x' k)
    (hb : ∀ j, k ≤ j → bit x j = bit x' j) : ∀ j, k ≤ j → carry M x j = carry M x' j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hk
  | succ j hj ih =>
    simp only [carry]
    rw [ih, hb j hj]

theorem even_sum_two_mul_sub_one (S : Finset ℕ) (f : ℕ → ℕ) :
    Even (∑ j ∈ S, (2 * (f j : ℤ) - 1)) ↔ Even S.card := by
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, Int.even_sub]
  simp

/-- `s(u) - s(n - u)` is even exactly when the number of stuck positions below `L` is
(Lemma 1 (b), `eq:fr-D` of Paper III). -/
theorem even_D_iff {n u L : ℕ} (hn : n < 2 ^ L) (hu : u ≤ n) :
    Even ((s u : ℤ) - s (n - u)) ↔
      Even ((range L).filter (fun j => carry n u j ≠ bit n j)).card := by
  rw [chain_b (by omega) hn hu]
  exact even_sum_two_mul_sub_one _ _

/-- Two sets that differ exactly at `x` have cardinalities of different parity. -/
theorem card_parity_flip {A B : Finset ℕ} {x : ℕ} (hAB : ∀ j, j ≠ x → (j ∈ A ↔ j ∈ B))
    (hx : x ∈ A ↔ x ∉ B) : Even A.card ↔ ¬ Even B.card := by
  have he : A.erase x = B.erase x := by
    ext j; simp only [mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hAB j h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hAB j h1).2 h2⟩
  by_cases hA : x ∈ A
  · have hB : x ∉ B := hx.1 hA
    have h1 := card_erase_add_one hA
    have h2 : B.erase x = B := erase_eq_of_notMem hB
    rw [← h1, he, h2, Nat.even_add_one]
  · have hB : x ∈ B := by by_contra h; exact hA (hx.2 h)
    have h1 := card_erase_add_one hB
    have h2 : A.erase x = A := erase_eq_of_notMem hA
    rw [← h1, ← he, h2, Nat.even_add_one, not_not]

/-- An involution that flips a property splits a finite set in halves. -/
theorem two_mul_card_filter_of_involution {α : Type*} (S : Finset α)
    (σ : α → α) (P : α → Prop) [DecidablePred P] (hσS : ∀ x ∈ S, σ x ∈ S)
    (hσσ : ∀ x ∈ S, σ (σ x) = x) (hP : ∀ x ∈ S, P (σ x) ↔ ¬ P x) :
    2 * (S.filter P).card = S.card := by
  have h1 : (S.filter P).card = (S.filter (fun x => ¬ P x)).card := by
    apply card_nbij' σ σ
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hσS x hx.1, fun h => ((hP x hx.1).1 h) hx.2⟩
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
      refine ⟨hσS x hx.1, ?_⟩
      have := (hP x hx.1).2 hx.2
      exact this
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      exact hσσ x hx.1
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      exact hσσ x hx.1
  have h2 := card_filter_add_card_filter_not (s := S) P
  omega

/-! ### The core count -/

/-- The next carry after position `a + 1`, when `c_{a+1} = t mod 2`, the digit `u_{a+1}` is
`⌊t/2⌋` and the digit of `n` at `a + 1` is `m`. -/
def nextc (m t : ℕ) : ℕ := if t % 2 = m then t / 2 else t % 2

/-- The odd `u = (2i + 1) + 2^a (t + 4h)` with `i < 2^{a-1}`: the carries at `a + 1` and
`a + 2`, and the bits of `u`. -/
theorem carry_shape {n a b₁ i t h : ℕ} (ha1 : 1 ≤ a) (hb₁ : b₁ ≤ 1)
    (hrun : ∀ j < a, bit n j = b₁) (hba : bit n a = 1 - b₁) (hi : i < 2 ^ (a - 1)) (ht : t < 4) :
    carry n ((2 * i + 1) + 2 ^ a * (t + 4 * h)) a = 1 - b₁ ∧
    carry n ((2 * i + 1) + 2 ^ a * (t + 4 * h)) (a + 1) = t % 2 ∧
    carry n ((2 * i + 1) + 2 ^ a * (t + 4 * h)) (a + 2) = nextc (bit n (a + 1)) t := by
  set u := (2 * i + 1) + 2 ^ a * (t + 4 * h)
  have hlo : 2 * i + 1 < 2 ^ a := by
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hu0 : bit u 0 = 1 := by
    rw [bit_add_mul_lt (by omega), bit_zero_eq]; omega
  have hua : bit u a = t % 2 := by
    rw [bit_add_mul_ge hlo le_rfl, Nat.sub_self, bit_zero_eq]; omega
  have hua1 : bit u (a + 1) = t / 2 := by
    rw [bit_add_mul_ge hlo (by omega), show a + 1 - a = 1 by omega]
    unfold bit; omega
  have hca := carry_first_run hb₁ hu0 hrun a ha1 le_rfl
  have hca1 : carry n u (a + 1) = t % 2 := by
    simp only [carry]; rw [hca, hba, ite_eq_left rfl, hua]
  refine ⟨hca, hca1, ?_⟩
  have e : carry n u (a + 2) = if carry n u (a + 1) = bit n (a + 1) then bit u (a + 1)
      else carry n u (a + 1) := rfl
  rw [e, hca1, hua1]
  rfl

theorem bit_shape_high {a i t h j : ℕ} (hlo : 2 * i + 1 < 2 ^ a) (ht : t < 4) (hj : a + 2 ≤ j) :
    bit ((2 * i + 1) + 2 ^ a * (t + 4 * h)) j = bit h (j - a - 2) := by
  rw [bit_add_mul_ge hlo (by omega), show (4 : ℕ) = 2 ^ 2 by norm_num,
    bit_add_mul_ge (by omega) (by omega)]

/-- **The core of Lemma `lem:parity`**: with `a ≥ 1` the length of the lowest run of `n`
(digit `b₁`), `a + 2 ≤ L`, `m` the digit of `n` at `a + 1`, a set `T` of values of the bits
`(u_a, u_{a+1})` with an involution `τ` that flips the status of position `a + 1` and keeps
`c_{a+2}`, and `N` values of the high part for which `u ≤ n`: at least `2^{a-1} |T| N / 2` odd
`u ≤ n` have `s(u) - s(n - u)` even. -/
theorem parity_core {n L a b₁ : ℕ} (hnL : n < 2 ^ L) (ha1 : 1 ≤ a) (haL : a + 2 ≤ L)
    (hb₁ : b₁ ≤ 1) (hrun : ∀ j < a, bit n j = b₁) (hba : bit n a = 1 - b₁)
    (Tv : Finset ℕ) (τ : ℕ → ℕ) (hT4 : ∀ t ∈ Tv, t < 4) (hτT : ∀ t ∈ Tv, τ t ∈ Tv)
    (hττ : ∀ t ∈ Tv, τ (τ t) = t)
    (hflip : ∀ t ∈ Tv, (t % 2 = bit n (a + 1) ↔ ¬ (τ t % 2 = bit n (a + 1))))
    (hnext : ∀ t ∈ Tv, nextc (bit n (a + 1)) t = nextc (bit n (a + 1)) (τ t))
    (N : ℕ) (hle : ∀ i < 2 ^ (a - 1), ∀ t ∈ Tv, ∀ h < N, (2 * i + 1) + 2 ^ a * (t + 4 * h) ≤ n) :
    2 ^ (a - 1) * (Tv.card * N) ≤
      2 * ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))).card := by
  classical
  set Dom := (range (2 ^ (a - 1))) ×ˢ (Tv ×ˢ range N)
  set g : ℕ × ℕ × ℕ → ℕ := fun x => (2 * x.1 + 1) + 2 ^ a * (x.2.1 + 4 * x.2.2)
  set σ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x => (x.1, τ x.2.1, x.2.2)
  set P : ℕ × ℕ × ℕ → Prop := fun x => Even ((s (g x) : ℤ) - s (n - g x))
  have hlo : ∀ i < 2 ^ (a - 1), 2 * i + 1 < 2 ^ a := by
    intro i hi
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hmemD : ∀ x ∈ Dom, x.1 < 2 ^ (a - 1) ∧ x.2.1 ∈ Tv ∧ x.2.2 < N := by
    intro x hx; simp only [Dom, mem_product, mem_range] at hx; exact hx
  -- the set of stuck positions changes exactly at `a + 1`
  have hflipP : ∀ x ∈ Dom, P (σ x) ↔ ¬ P x := by
    intro x hx
    obtain ⟨hi, ht, hh⟩ := hmemD x hx
    have ht4 := hT4 _ ht
    have hτt := hτT _ ht
    have hτ4 := hT4 _ hτt
    set u := g x
    set u' := g (σ x)
    have hu : u ≤ n := hle _ hi _ ht _ hh
    have hu' : u' ≤ n := hle _ hi _ hτt _ hh
    obtain ⟨hca, hca1, hca2⟩ := carry_shape (h := x.2.2) ha1 hb₁ hrun hba hi ht4
    obtain ⟨hca', hca1', hca2'⟩ := carry_shape (h := x.2.2) ha1 hb₁ hrun hba hi hτ4
    -- carries at and below `a`
    have hlowbits : ∀ j < a, bit u' j = bit u j := by
      intro j hj
      simp only [u, u', g, σ]
      rw [bit_add_mul_lt hj, bit_add_mul_lt hj]
    have hlow := carry_congr_of_free_bits (M := n) (x := u) (x' := u') (L := a)
      (fun j hj _ => hlowbits j hj)
    -- carries from `a + 2` on
    have hhigh : ∀ j, a + 2 ≤ j → carry n u j = carry n u' j := by
      apply carry_congr_above
      · simp only [u, u', g, σ]; rw [hca2, hca2', hnext _ ht]
      · intro j hj
        simp only [u, u', g, σ]
        rw [bit_shape_high (hlo _ hi) ht4 hj, bit_shape_high (hlo _ hi) hτ4 hj]
    have hP := even_D_iff (L := L) hnL hu
    have hP' := even_D_iff (L := L) hnL hu'
    simp only [P]
    rw [hP', hP]
    apply card_parity_flip (x := a + 1)
    · intro j hj
      simp only [mem_filter, mem_range]
      rcases lt_trichotomy j a with hja | rfl | hja
      · rw [hlow j hja.le]
      · simp only [u', u, g, σ] at hca hca' ⊢
        rw [hca, hca', hba]
      · have : a + 2 ≤ j := by omega
        rw [hhigh j this]
    · simp only [mem_filter, mem_range]
      simp only [u', u, g, σ] at hca1 hca1' ⊢
      rw [hca1, hca1']
      have hf := hflip _ ht
      have hL1 : a + 1 < L := by omega
      simp only [hL1, true_and, ne_eq, not_not]
      exact hf.symm
  have hσD : ∀ x ∈ Dom, σ x ∈ Dom := by
    intro x hx
    obtain ⟨hi, ht, hh⟩ := hmemD x hx
    simp only [Dom, σ, mem_product, mem_range]
    exact ⟨hi, hτT _ ht, hh⟩
  have hσσ : ∀ x ∈ Dom, σ (σ x) = x := by
    intro x hx
    obtain ⟨-, ht, -⟩ := hmemD x hx
    simp only [σ, hττ _ ht]
  have hhalf := two_mul_card_filter_of_involution Dom σ P hσD hσσ hflipP
  -- the even ones inject into the target
  have hinj : (Dom.filter P).card ≤
      ((range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))).card := by
    apply card_le_card_of_injOn g
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx ⊢
      obtain ⟨hi, ht, hh⟩ := hmemD x hx.1
      have hu : g x ≤ n := hle _ hi _ ht _ hh
      have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
      have hodd : g x = 2 * (x.1 + 2 ^ (a - 1) * (x.2.1 + 4 * x.2.2)) + 1 := by
        simp only [g]; rw [h2a]; ring
      refine ⟨mem_range.2 (by omega), by omega, hx.2⟩
    · intro x hx y hy hxy
      simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
      obtain ⟨hi, ht, hh⟩ := hmemD x hx.1
      obtain ⟨hi', ht', hh'⟩ := hmemD y hy.1
      have hx4 := hT4 _ ht
      have hy4 := hT4 _ ht'
      simp only [g] at hxy
      have hm := congrArg (· % 2 ^ a) hxy
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlo _ hi),
        Nat.mod_eq_of_lt (hlo _ hi')] at hm
      have hd := congrArg (· / 2 ^ a) hxy
      simp only [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ a),
        Nat.div_eq_of_lt (hlo _ hi), Nat.div_eq_of_lt (hlo _ hi'), zero_add] at hd
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only at hm hd hx4 hy4 ⊢
      ext <;> simp only <;> omega
  have hcardD : Dom.card = 2 ^ (a - 1) * (Tv.card * N) := by
    simp only [Dom, card_product, card_range]
  omega

/-! ### Lemma `lem:parity` -/

/-- The target set: odd `u ≤ n` with `s(u) - s(n - u)` even. -/
def parTarget (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))

/-- If every odd `u < 2^k` is in the target, it has at least `2^{k-1}` elements. -/
theorem card_odd_le {n k : ℕ} (hk : 1 ≤ k)
    (hP : ∀ u, u < 2 ^ k → u % 2 = 1 → u ≤ n ∧ Even ((s u : ℤ) - s (n - u))) :
    2 ^ (k - 1) ≤ (parTarget n).card := by
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  calc 2 ^ (k - 1) = (range (2 ^ (k - 1))).card := by simp
    _ ≤ (parTarget n).card := by
      apply card_le_card_of_injOn (fun i => 2 * i + 1)
      · intro i hi
        simp only [coe_range, Set.mem_Iio] at hi
        have h := hP (2 * i + 1) (by omega) (by omega)
        simp only [parTarget, coe_filter, mem_range, Set.mem_ofPred_eq]
        exact ⟨by omega, by omega, h.2⟩
      · intro i _ j _ h; simp only at h; omega

/-- The application of `parity_core`, for both sizes of `L - a`. -/
theorem parity_apply {n L a b₁ : ℕ} (hnL : n < 2 ^ L) (hlow : 2 ^ (L - 1) ≤ n) (ha1 : 1 ≤ a)
    (haL : a + 2 ≤ L) (hb₁ : b₁ ≤ 1) (hrun : ∀ j < a, bit n j = b₁) (hba : bit n a = 1 - b₁)
    (Tv : Finset ℕ) (τ : ℕ → ℕ) (hT2 : Tv.card = 2) (hT4 : ∀ t ∈ Tv, t < 4)
    (hτT : ∀ t ∈ Tv, τ t ∈ Tv) (hττ : ∀ t ∈ Tv, τ (τ t) = t)
    (hflip : ∀ t ∈ Tv, (t % 2 = bit n (a + 1) ↔ ¬ (τ t % 2 = bit n (a + 1))))
    (hnext : ∀ t ∈ Tv, nextc (bit n (a + 1)) t = nextc (bit n (a + 1)) (τ t))
    (hedge : a + 2 = L → ∀ t ∈ Tv, nextc (bit n (a + 1)) t = 0) :
    2 ^ L ≤ 16 * (parTarget n).card := by
  have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
  have hlo : ∀ i < 2 ^ (a - 1), 2 * i + 1 < 2 ^ a := fun i hi => by omega
  rcases (by omega : a + 3 ≤ L ∨ a + 2 = L) with h3 | h2
  · set N := n / 2 ^ (a + 2)
    have hN : 2 ^ (L - a - 3) ≤ N := by
      apply (Nat.le_div_iff_mul_le (by positivity)).2
      rw [← pow_add, show L - a - 3 + (a + 2) = L - 1 by omega]; exact hlow
    have hle : ∀ i < 2 ^ (a - 1), ∀ t ∈ Tv, ∀ h < N, (2 * i + 1) + 2 ^ a * (t + 4 * h) ≤ n := by
      intro i hi t ht h hh
      have hiA := hlo i hi
      have ht3 : t ≤ 3 := by have := hT4 t ht; omega
      have hNn : 2 ^ (a + 2) * N ≤ n := Nat.mul_div_le n (2 ^ (a + 2))
      have h4 : 2 ^ (a + 2) = 4 * 2 ^ a := by rw [pow_add]; ring
      rw [h4] at hNn
      have hA : 2 ^ a * t ≤ 2 ^ a * 3 := Nat.mul_le_mul_left _ ht3
      have hB : 4 * 2 ^ a * (h + 1) ≤ 4 * 2 ^ a * N := Nat.mul_le_mul_left _ (by omega)
      have e : 2 ^ a * (t + 4 * h) = 2 ^ a * t + 4 * 2 ^ a * h := by ring
      have e2 : 4 * 2 ^ a * (h + 1) = 4 * 2 ^ a * h + 4 * 2 ^ a := by ring
      omega
    have hc := parity_core hnL ha1 haL hb₁ hrun hba Tv τ hT4 hτT hττ hflip hnext N hle
    change _ ≤ 2 * (parTarget n).card at hc
    rw [hT2] at hc
    have hpow : 2 ^ L = 16 * (2 ^ (a - 1) * 2 ^ (L - a - 3)) := by
      rw [← pow_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    have : 2 ^ (a - 1) * 2 ^ (L - a - 3) ≤ 2 ^ (a - 1) * N := Nat.mul_le_mul_left _ hN
    rw [hpow]
    have e : 2 ^ (a - 1) * (2 * N) = 2 * (2 ^ (a - 1) * N) := by ring
    omega
  · have hle : ∀ i < 2 ^ (a - 1), ∀ t ∈ Tv, ∀ h < 1, (2 * i + 1) + 2 ^ a * (t + 4 * h) ≤ n := by
      intro i hi t ht h hh
      have h0 : h = 0 := by omega
      subst h0
      have ht4 := hT4 t ht
      obtain ⟨-, -, hc2⟩ := carry_shape (h := 0) ha1 hb₁ hrun hba hi ht4
      rw [hedge h2 t ht, h2] at hc2
      have hlt : (2 * i + 1) + 2 ^ a * (t + 4 * 0) < 2 ^ L := by
        rw [← h2, pow_add]
        have hiA := hlo i hi
        have hA : 2 ^ a * t ≤ 2 ^ a * 3 := Nat.mul_le_mul_left _ (by omega)
        simp only [mul_zero, add_zero]
        omega
      exact (chain_a_le_iff hlt hnL).2 hc2
    have hc := parity_core hnL ha1 haL hb₁ hrun hba Tv τ hT4 hτT hττ hflip hnext 1 hle
    change _ ≤ 2 * (parTarget n).card at hc
    rw [hT2, mul_one] at hc
    have hpow : 2 ^ L ≤ 16 * 2 ^ (a - 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **Lemma `lem:parity`** (Paper III, Section 9): let `n ≥ 2` have `L` binary digits, and
suppose that `n` is neither `2^k - 1` with `k` odd nor a power of `4`. Then at least `2^{L-4}`
odd `u` with `0 ≤ u ≤ n` have `s(u) - s(n - u)` even. -/
theorem lemma_parity_III {n : ℕ} (hn : 2 ≤ n) (hmer : ¬ ∃ k, Odd k ∧ n = 2 ^ k - 1)
    (hpow : ¬ ∃ j, n = 4 ^ j) :
    2 ^ n.size ≤ 16 * ((range (n + 1)).filter
      (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - s (n - u)))).card := by
  classical
  change 2 ^ n.size ≤ 16 * (parTarget n).card
  set L := n.size with hLdef
  have hnL : n < 2 ^ L := Nat.lt_size_self n
  have hL2 : 2 ≤ L := Nat.lt_size.2 (by simpa using hn)
  have htop : bit n (L - 1) = 1 := bit_size_sub_one (by omega)
  have hlow : 2 ^ (L - 1) ≤ n := Nat.lt_size.1 (by omega)
  set b₁ := bit n 0 with hb₁def
  have hb₁ : b₁ ≤ 1 := bit_le_one n 0
  by_cases hex : ∃ j, j < L ∧ bit n j ≠ b₁
  · set a := Nat.find hex with hadef
    have ha := Nat.find_spec hex
    rw [← hadef] at ha
    have hrun : ∀ j < a, bit n j = b₁ := by
      intro j hj
      have := Nat.find_min hex hj
      push Not at this
      exact this (by omega)
    have ha1 : 1 ≤ a := by
      by_contra h
      have : a = 0 := by omega
      rw [this] at ha
      exact ha.2 rfl
    have hba : bit n a = 1 - b₁ := by have := bit_le_one n a; have := ha.2; omega
    rcases (by omega : a + 1 = L ∨ a + 2 ≤ L) with haL | haL
    · -- `n = 2^{L-1}` with `L` even
      have hb0 : b₁ = 0 := by
        have : bit n a = 1 := by rw [show a = L - 1 by omega]; exact htop
        omega
      have hn_eq : n = 2 ^ (L - 1) := by
        have e := mod_two_pow_eq_sum n L
        rw [Nat.mod_eq_of_lt hnL, show L = (L - 1) + 1 by omega, sum_range_succ] at e
        rw [e]
        have : ∑ j ∈ range (L - 1), bit n j * 2 ^ j = 0 :=
          sum_eq_zero (fun j hj => by rw [hrun j (by simp at hj; omega), hb0]; simp)
        rw [this, show bit n (L - 1) = 1 from htop]; simp
      have hLe : Even L := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        obtain ⟨j, hj⟩ := hodd
        exact hpow ⟨j, by rw [hn_eq, hj, show 2 * j + 1 - 1 = 2 * j by omega, pow_mul]; norm_num⟩
      have hc := card_odd_le (n := n) (k := L - 1) (by omega) (fun u hu hodd => by
        have hu0 : bit u 0 = 1 := by rw [bit_zero_eq]; exact hodd
        have hun : u ≤ n := by omega
        refine ⟨hun, (even_D_iff hnL hun).2 ?_⟩
        have hcar := carry_first_run (n := n) (u := u) hb₁ hu0 hrun
        have hset : (range L).filter (fun j => carry n u j ≠ bit n j) = Ico 1 (L - 1) := by
          ext j
          simp only [mem_filter, mem_range, mem_Ico]
          constructor
          · rintro ⟨hjL, hj⟩
            refine ⟨?_, ?_⟩
            · by_contra h0
              have : j = 0 := by omega
              subst this
              apply hj; rw [carry_zero, hrun 0 (by omega), hb0]
            · by_contra hj'
              have : j = L - 1 := by omega
              apply hj; rw [hcar j (by omega) (by omega), this, htop, hb0]
          · rintro ⟨h1, h2⟩
            refine ⟨by omega, ?_⟩
            rw [hcar j h1 (by omega), hrun j (by omega), hb0]; omega
        rw [hset, Nat.card_Ico]
        obtain ⟨k, hk⟩ := hLe
        exact ⟨k - 1, by omega⟩)
      have : 2 ^ L = 4 * 2 ^ (L - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      have h' : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
        rw [← pow_succ']; congr 1; omega
      rw [show L - 1 - 1 = L - 2 by omega] at hc
      omega
    · by_cases hm : bit n (a + 1) = 1 - b₁
      · -- `ℓ₂ ≥ 2`: swap the bits `a` and `a + 1`
        apply parity_apply hnL hlow ha1 haL hb₁ hrun hba {1, 2} (fun t => 3 - t) (by decide)
        · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rw [hm]; rcases ht with rfl | rfl <;> omega
        · intro t ht; simp only [mem_insert, mem_singleton] at ht
          rw [hm]; unfold nextc; rcases ht with rfl | rfl <;> split_ifs <;> omega
        · intro hL t ht
          have hm1 : bit n (a + 1) = 1 := by rw [show a + 1 = L - 1 by omega]; exact htop
          simp only [mem_insert, mem_singleton] at ht
          rw [hm1]; unfold nextc; rcases ht with rfl | rfl <;> simp
      · -- `ℓ₂ = 1`, `r ≥ 3`: change the bit `a`
        have hm' : bit n (a + 1) = b₁ := by have := bit_le_one n (a + 1); omega
        rcases (by omega : b₁ = 0 ∨ b₁ = 1) with h0 | h1
        · apply parity_apply hnL hlow ha1 haL hb₁ hrun hba {2, 3} (fun t => 5 - t) (by decide)
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h0]; rcases ht with rfl | rfl <;> omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h0]; unfold nextc; rcases ht with rfl | rfl <;> simp
          · intro hL t ht
            have hm1 : bit n (a + 1) = 1 := by rw [show a + 1 = L - 1 by omega]; exact htop
            omega
        · apply parity_apply hnL hlow ha1 haL hb₁ hrun hba {0, 1} (fun t => 1 - t) (by decide)
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht; omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h1]; rcases ht with rfl | rfl <;> omega
          · intro t ht; simp only [mem_insert, mem_singleton] at ht
            rw [hm', h1]; unfold nextc; rcases ht with rfl | rfl <;> simp
          · intro hL t ht
            simp only [mem_insert, mem_singleton] at ht
            rw [hm', h1]; unfold nextc; rcases ht with rfl | rfl <;> simp
  · -- one run: `n = 2^L - 1` with `L` even
    push Not at hex
    have hb1 : b₁ = 1 := by rw [← hex (L - 1) (by omega)]; exact htop
    have hones : ∀ j < L, bit n j = 1 := fun j hj => by rw [hex j hj, hb1]
    have hn1 := eq_two_pow_sub_one_of_ones hnL hones
    have hLe : Even L := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      exact hmer ⟨L, hodd, by omega⟩
    have hc := card_odd_le (n := n) (k := L) (by omega) (fun u hu hodd => by
      have hu0 : bit u 0 = 1 := by rw [bit_zero_eq]; exact hodd
      have hun : u ≤ n := by omega
      refine ⟨hun, (even_D_iff hnL hun).2 ?_⟩
      have hcar := carry_first_run (n := n) (u := u) (a := L) hb₁ hu0 (fun j hj => hex j hj)
      have hset : (range L).filter (fun j => carry n u j ≠ bit n j) = range L := by
        apply filter_true_of_mem
        intro j hj
        simp only [mem_range] at hj
        rw [hones j hj]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp
        · rw [hcar j hj0 hj.le, hb1]; omega
      rw [hset, card_range]; exact hLe)
    have : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega

/-! ### Lemma `lem:collars` -/

/-- `k` starts a run of the binary digits of `n`. -/
def IsRunStart (n k : ℕ) : Prop := k = 0 ∨ bit n k ≠ bit n (k - 1)

/-- `j` lies in the collar of its run: within the first `T` positions of the run that contains
it (for `j < L`, this is `j ∈ W = K₁ ∪ … ∪ K_r`; above the digits of `n` it describes the run of
leading zeros, and it is only used for `j < L`). -/
def InW (n T j : ℕ) : Prop :=
  ∃ k, IsRunStart n k ∧ k ≤ j ∧ j < k + T ∧ ∀ i, k ≤ i → i ≤ j → bit n i = bit n k

/-- `u ∈ 𝒞`: for every run of length `> T` (inside the `L` digits), the bits of `u` on its
collar are not all equal to the digit of the run. -/
def InC (n L T u : ℕ) : Prop :=
  ∀ k, IsRunStart n k → k + T < L → (∀ i, k ≤ i → i ≤ k + T → bit n i = bit n k) →
    ∃ i, k ≤ i ∧ i < k + T ∧ bit u i ≠ bit n k

/-- Along positions of `n` with one digit `d`, the carry differs from `d` at `j` exactly when it
did at `k` or some bit of `u` in `[k, j)` differs from `d`. -/
theorem carry_ne_of_run {n u k j d : ℕ} (hkj : k ≤ j)
    (hrun : ∀ i, k ≤ i → i < j → bit n i = d) :
    carry n u j ≠ d ↔ carry n u k ≠ d ∨ ∃ i, k ≤ i ∧ i < j ∧ bit u i ≠ d := by
  induction j, hkj using Nat.le_induction with
  | base =>
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨i, h1, h2, -⟩)
      · exact h
      · omega
  | succ j hkj ih =>
    have ih := ih (fun i h1 h2 => hrun i h1 (by omega))
    have hbj := hrun j hkj (by omega)
    have hstep : carry n u (j + 1) = if carry n u j = bit n j then bit u j else carry n u j := rfl
    rw [hstep, hbj]
    have hc := carry_le_one n u j
    have hb := bit_le_one u j
    by_cases hcj : carry n u j = d
    · rw [ite_eq_left hcj]
      have hnot : ¬ (carry n u k ≠ d ∨ ∃ i, k ≤ i ∧ i < j ∧ bit u i ≠ d) := fun h =>
        (ih.2 h) hcj
      constructor
      · intro h; exact Or.inr ⟨j, hkj, by omega, h⟩
      · rintro (h | ⟨i, h1, h2, h3⟩)
        · exact absurd (Or.inl h) hnot
        · rcases (by omega : i < j ∨ i = j) with hij | rfl
          · exact absurd (Or.inr ⟨i, h1, hij, h3⟩) hnot
          · exact h3
    · rw [ite_eq_right hcj]
      have := ih.1 hcj
      constructor
      · intro _
        rcases this with h | ⟨i, h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, h1, by omega, h3⟩
      · intro _; exact hcj

/-- The start of the run containing `j`, and the digits from it to `j`. -/
theorem exists_run_start (n j : ℕ) :
    ∃ k, IsRunStart n k ∧ k ≤ j ∧ ∀ i, k ≤ i → i ≤ j → bit n i = bit n k := by
  classical
  set k := Nat.findGreatest (fun k => IsRunStart n k) j with hkdef
  have hk : IsRunStart n k := Nat.findGreatest_spec (P := fun k => IsRunStart n k)
    (Nat.zero_le j) (Or.inl rfl)
  have hkj : k ≤ j := Nat.findGreatest_le j
  refine ⟨k, hk, hkj, ?_⟩
  intro i hki hij
  induction i, hki using Nat.le_induction with
  | base => rfl
  | succ i hki ih =>
    have hnot : ¬ IsRunStart n (i + 1) :=
      Nat.findGreatest_is_greatest (P := fun k => IsRunStart n k) (by omega) hij
    unfold IsRunStart at hnot
    push Not at hnot
    rw [show i + 1 - 1 = i by omega] at hnot
    rw [hnot.2, ih (by omega)]

/-- **Lemma `lem:collars`** (Paper III, Section 9): let `T ≥ 0` (the paper: `T ≥ 1`) and
`u ∈ 𝒞`. Then every position `j < L` outside `W` is stuck; and for every `u'` whose bits agree
with those of `u` at the positions of `W`, the carries `c_0, …, c_L` (so the set of stuck
positions below `L` and the carry `c_L`) are those of `u`. The paper's case is `L = L(n)`; for
`L > L(n)` the same holds with leading zeros. -/
theorem lemma_collars {n L T u : ℕ} (hC : InC n L T u) :
    (∀ j < L, ¬ InW n T j → carry n u j ≠ bit n j) ∧
    (∀ u', (∀ j < L, InW n T j → bit u' j = bit u j) → ∀ j ≤ L, carry n u' j = carry n u j) := by
  have part1 : ∀ j < L, ¬ InW n T j → carry n u j ≠ bit n j := by
    intro j hjL hW
    obtain ⟨k, hk, hkj, hdig⟩ := exists_run_start n j
    have hkT : k + T ≤ j := by
      by_contra h
      exact hW ⟨k, hk, hkj, by omega, hdig⟩
    obtain ⟨i, hi1, hi2, hi3⟩ := hC k hk (by omega) (fun i h1 h2 => hdig i h1 (by omega))
    rw [hdig j hkj le_rfl]
    exact (carry_ne_of_run hkj (fun i h1 h2 => hdig i h1 (by omega))).2
      (Or.inr ⟨i, hi1, by omega, hi3⟩)
  refine ⟨part1, ?_⟩
  intro u' hagree j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    have e1 : carry n u (j + 1) = if carry n u j = bit n j then bit u j else carry n u j := rfl
    have e2 : carry n u' (j + 1) = if carry n u' j = bit n j then bit u' j else carry n u' j := rfl
    rw [e1, e2, ih]
    by_cases hfree : carry n u j = bit n j
    · have hWj : InW n T j := by
        by_contra hW; exact part1 j (by omega) hW hfree
      rw [ite_eq_left hfree, ite_eq_left hfree, hagree j (by omega) hWj]
    · rw [ite_eq_right hfree, ite_eq_right hfree]

/-! ### The count (eq:fr-Cc) -/

theorem bit_div_two_pow (u k i : ℕ) : bit (u / 2 ^ k) i = bit u (k + i) := by
  unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- At most `2^{L-T}` of the `u < 2^L` have prescribed bits at the `T` positions `k, …, k+T-1`
(`k + T ≤ L`). -/
theorem card_prescribed_bits_le {L T k : ℕ} (hkT : k + T ≤ L) (d : ℕ → ℕ) :
    ((Finset.range (2 ^ L)).filter (fun u => ∀ i, k ≤ i → i < k + T → bit u i = d i)).card ≤
      2 ^ (L - T) := by
  classical
  have hcard : ((Finset.range (2 ^ k)) ×ˢ (Finset.range (2 ^ (L - k - T)))).card = 2 ^ (L - T) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, ← pow_add]; congr 1; omega
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun u => (u % 2 ^ k, u / 2 ^ (k + T)))
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hu
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc u < 2 ^ L := hu.1
      _ = 2 ^ (L - k - T + (k + T)) := by congr 1; omega
  · intro u hu v hv huv
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hu hv
    simp only [Prod.mk.injEq] at huv
    obtain ⟨h1, h2⟩ := huv
    -- the middle parts agree, bit by bit
    have hmid : (u / 2 ^ k) % 2 ^ T = (v / 2 ^ k) % 2 ^ T := by
      rw [mod_two_pow_eq_sum, mod_two_pow_eq_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [bit_div_two_pow, bit_div_two_pow, hu.2 (k + i) (by omega) (by omega),
        hv.2 (k + i) (by omega) (by omega)]
    have eu : u = u % 2 ^ k + 2 ^ k * ((u / 2 ^ k) % 2 ^ T + 2 ^ T * (u / 2 ^ (k + T))) := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]
    have ev : v = v % 2 ^ k + 2 ^ k * ((v / 2 ^ k) % 2 ^ T + 2 ^ T * (v / 2 ^ (k + T))) := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.mod_add_div, Nat.mod_add_div]
    rw [eu, ev, h1, h2, hmid]

open Classical in
/-- **(eq:fr-Cc)** (Paper III, Section 9.1): at most `r 2^{L-T}` of the `u < 2^L` lie outside
`𝒞`, where `r` is the number of runs of the `L` digits of `n` (counted by their starts). -/
theorem card_not_InC_le (n L T : ℕ) :
    ((Finset.range (2 ^ L)).filter (fun u => ¬ InC n L T u)).card ≤
      ((Finset.range L).filter (fun k => IsRunStart n k)).card * 2 ^ (L - T) := by
  set R := (Finset.range L).filter (fun k => IsRunStart n k ∧ k + T < L)
  have hsub : (Finset.range (2 ^ L)).filter (fun u => ¬ InC n L T u) ⊆
      R.biUnion (fun k => (Finset.range (2 ^ L)).filter
        (fun u => ∀ i, k ≤ i → i < k + T → bit u i = bit n k)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨huL, hC⟩ := hu
    unfold InC at hC
    push Not at hC
    obtain ⟨k, hk, hkT, -, hbits⟩ := hC
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, R]
    exact ⟨k, ⟨by omega, hk, hkT⟩, huL, fun i h1 h2 => hbits i h1 h2⟩
  calc ((Finset.range (2 ^ L)).filter (fun u => ¬ InC n L T u)).card
      ≤ (R.biUnion (fun k => (Finset.range (2 ^ L)).filter
          (fun u => ∀ i, k ≤ i → i < k + T → bit u i = bit n k))).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ R, ((Finset.range (2 ^ L)).filter
          (fun u => ∀ i, k ≤ i → i < k + T → bit u i = bit n k)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ R, 2 ^ (L - T) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [R, Finset.mem_filter, Finset.mem_range] at hk
        exact card_prescribed_bits_le (by omega) (fun _ => bit n k)
    _ = R.card * 2 ^ (L - T) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((Finset.range L).filter (fun k => IsRunStart n k)).card * 2 ^ (L - T) := by
        apply Nat.mul_le_mul_right
        apply Finset.card_le_card
        intro k hk
        simp only [R, Finset.mem_filter] at hk ⊢
        exact ⟨hk.1, hk.2.1⟩

end DigitSums

#print axioms DigitSums.card_not_InC_le
