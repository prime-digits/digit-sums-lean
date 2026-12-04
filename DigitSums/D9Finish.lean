import DigitSums.D9Complete

/-!
# D9: Theorem `thm:closed` for odd `g` and for `M_2`, and further statements (work package W7b)

Paper: `papers/D9-carries/carries_every_base.tex`.

Imports (not edited): `DigitSums.D9Balance`, `DigitSums.D9Structure` (namespace `DigitSums.D9`),
`DigitSums.D9Complete` (namespace `DigitSums.D9Complete`).

* `thm:closed`(b) for odd `g`: `closed_b_locAdm_odd`, `closed_b_odd3`, `closed_b_odd1`.
* `thm:closed`(c) (model `M_2`): `closed_c_locAdm`, `closed_c_even`, `closed_c_odd3`,
  `closed_c_odd1`.
* `prop:dichotomy`: `dichotomy` (with the count `RP_sem`, `RP_card` of pairs with a fixed carry
  sequence and a fixed digit-sum difference).
-/

namespace DigitSums
namespace D9Finish

open DigitSums.D9 DigitSums.D9Complete

/-! ## The models with `r = 1`, `X` the units and `R` the classes prime to `g - 1` -/

/-- The units: the elements of `{1, …, g-1}` prime to `g`. -/
def Xu (g : ℕ) : Set ℕ := {u | 1 ≤ u ∧ u < g ∧ Nat.Coprime u g}

/-- The classes prime to `g - 1` (integers tested by their residue mod `g - 1`). -/
def Rc (g : ℕ) : Set ℤ := {z | Int.gcd z ((g : ℤ) - 1) = 1}

/-- Data with `r = 1`, `X` the units, `R` the classes prime to `g-1`, and a given `Y`. -/
def MY (g : ℕ) (Y : Set ℕ) : AdmData := ⟨1, Xu g, Y, Rc g⟩

theorem M1_eq (g : ℕ) : M1 g = MY g {v | v < g} := rfl

/-- The model `M_2` (`def:data`): it differs from `M_1` only in that `Y` is the set of units as
well. -/
def M2 (g : ℕ) : AdmData := MY g (Xu g)

theorem pow_r_MY (g : ℕ) (Y : Set ℕ) : g ^ (MY g Y).r = g := by simp [MY]

/-! ## Local admissibility for these models -/

theorem locAdm_MY {g : ℕ} (hg : 2 ≤ g) (Y : Set ℕ) (n : ℕ) :
    LocAdm g (MY g Y) n ↔ (∃ u ∈ Xu g, ∃ v ∈ Y, v < g ∧ (u + v) % g = n % g) ∧
      (∃ S, (2 * S) % (g - 1) = n % (g - 1) ∧ Nat.Coprime S (g - 1)) := by
  have hco := coprime_g_pred hg
  have hg1 := pow_r_MY g Y
  constructor
  · rintro ⟨a, b, hab, ha, hb, hmod, hR⟩
    rw [hg1] at hab ha hb
    have hab' : Nat.ModEq (g * (g - 1)) (a + b) n := hab
    refine ⟨⟨a % g, ha, b % g, hb, Nat.mod_lt _ (by omega), ?_⟩, ⟨a, ?_, ?_⟩⟩
    · rw [← Nat.add_mod]; exact Nat.ModEq.of_mul_right (g - 1) hab'
    · have h1 : Nat.ModEq (g - 1) (a + b) n := Nat.ModEq.of_mul_left g hab'
      have h2 : Nat.ModEq (g - 1) (2 * a) (a + b) := by
        rw [two_mul]; exact Nat.ModEq.add_left a hmod
      exact h2.trans h1
    · have hR' : Int.gcd ((a : ℤ) % ((g : ℤ) - 1)) ((g : ℤ) - 1) = 1 := hR
      rwa [gcd_int_nat hg] at hR'
  · rintro ⟨⟨u, hu, v, hv, hvg, huv⟩, ⟨S, hS, hcop⟩⟩
    obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hco u S
    obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hco v S
    refine ⟨a, b, ?_, ?_, ?_, ha2.trans hb2.symm, ?_⟩
    · rw [hg1]
      apply (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      constructor
      · exact (Nat.ModEq.add ha1 hb1).trans huv
      · have h1 : Nat.ModEq (g - 1) (a + b) (S + S) := Nat.ModEq.add ha2 hb2
        rw [← two_mul] at h1
        exact h1.trans hS
    · rw [hg1]; show a % g ∈ Xu g
      have : a % g = u := by rw [ha1]; exact Nat.mod_eq_of_lt hu.2.1
      rw [this]; exact hu
    · rw [hg1]; show b % g ∈ Y
      have : b % g = v := by rw [hb1]; exact Nat.mod_eq_of_lt hvg
      rw [this]; exact hv
    · show Int.gcd ((a : ℤ) % ((g : ℤ) - 1)) ((g : ℤ) - 1) = 1
      rw [gcd_int_nat hg, ha2.gcd_eq]; exact hcop

theorem coprime_two_iff (x : ℕ) : Nat.Coprime x 2 ↔ x % 2 = 1 := by
  rw [Nat.coprime_comm, Nat.coprime_two_left, Nat.odd_iff]

/-- The `g - 1` part of local admissibility, `g` even. -/
theorem sCond_even {g : ℕ} (hg : 2 ≤ g) (heven : g % 2 = 0) (n : ℕ) :
    (∃ S, (2 * S) % (g - 1) = n % (g - 1) ∧ Nat.Coprime S (g - 1)) ↔ Nat.Coprime n (g - 1) := by
  have hodd : Nat.Coprime 2 (g - 1) := Nat.coprime_two_left.mpr ⟨g / 2 - 1, by omega⟩
  constructor
  · rintro ⟨S, hS, hcop⟩
    have : Nat.gcd n (g - 1) = Nat.gcd (2 * S) (g - 1) := (show Nat.ModEq (g - 1) (2 * S) n
      from hS).gcd_eq.symm
    rw [Nat.Coprime, this]
    exact Nat.coprime_mul_iff_left.mpr ⟨hodd, hcop⟩
  · intro hn
    refine ⟨n * (g / 2), ?_, ?_⟩
    · have h2 : 2 * (n * (g / 2)) = n * g := by rw [mul_comm, mul_assoc]; congr 1; omega
      rw [h2]
      have h3 : Nat.ModEq (g - 1) g 1 := Nat.modEq_sub (by omega)
      have := h3.mul_left n; rwa [mul_one] at this
    · exact Nat.coprime_mul_iff_left.mpr ⟨hn,
        Nat.Coprime.coprime_dvd_left ⟨2, by omega⟩ (coprime_g_pred hg)⟩

/-- The `g - 1` part of local admissibility, `g` odd, `H = (g-1)/2`. -/
theorem sCond_odd {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1) (n : ℕ) :
    (∃ S, (2 * S) % (g - 1) = n % (g - 1) ∧ Nat.Coprime S (g - 1)) ↔
      n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2) := by
  set H := (g - 1) / 2 with hHdef
  have hH : g - 1 = 2 * H := by omega
  rw [hH]
  constructor
  · rintro ⟨S, hS, hcop⟩
    have hn2 : n % 2 = 0 := by
      have := congrArg (· % 2) hS
      simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 H)] at this
      omega
    refine ⟨hn2, ?_⟩
    have hm : n = 2 * (n / 2) := by omega
    have h1 : Nat.ModEq (2 * H) (2 * S) (2 * (n / 2)) := by
      show _ = _; rw [← hm]; exact hS
    have h2 : Nat.ModEq H S (n / 2) := Nat.ModEq.mul_left_cancel' (by norm_num) h1
    rw [Nat.Coprime, ← h2.gcd_eq]
    exact Nat.Coprime.coprime_dvd_right (dvd_mul_left H 2) hcop
  · rintro ⟨hn2, hcop⟩
    have hm : n = 2 * (n / 2) := by omega
    rcases Nat.mod_two_eq_zero_or_one (n / 2) with he | ho
    · -- `n/2` even, so `H` is odd and `S = n/2 + H` is odd
      have hHo : H % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one H with h | h
        · exfalso
          have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_of_mod_eq_zero h)
          rw [hcop] at this; omega
        · exact h
      refine ⟨n / 2 + H, ?_, ?_⟩
      · rw [mul_add, ← hm, Nat.add_mod_right]
      · rw [Nat.coprime_mul_iff_right]
        exact ⟨(coprime_two_iff _).2 (by omega), Nat.coprime_add_self_left.2 hcop⟩
    · refine ⟨n / 2, by rw [← hm], ?_⟩
      rw [Nat.coprime_mul_iff_right]
      exact ⟨(coprime_two_iff _).2 ho, hcop⟩

/-! ## Sums of two units modulo `g` (the Chinese remainder step of `thm:closed`(c)) -/

theorem mul_odd {x y : ℕ} (h : (x * y) % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  rw [Nat.mul_mod] at h
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp_all

/-- A residue `ν` modulo `m ≥ 1` is a sum of two units modulo `m` if `m` is odd or `ν` is even.
(Proof of `thm:closed`(c): by the Chinese remainder theorem it suffices to treat prime powers.) -/
theorem sum_two_units : ∀ m : ℕ, 1 ≤ m → ∀ ν, (m % 2 = 1 ∨ ν % 2 = 0) →
    ∃ a b, Nat.Coprime a m ∧ Nat.Coprime b m ∧ (a + b) % m = ν % m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; omega
  | one => intro _ ν _; exact ⟨1, 1, Nat.coprime_one_left _, Nat.coprime_one_left _, by simp [Nat.mod_one]⟩
  | prime_pow p k hp hk =>
    intro _ ν hν
    have hp2 := hp.two_le
    have hpk : p ≤ p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    have hmod : ∀ a, a ≤ p ^ k → (a + (ν + p ^ k - a)) % p ^ k = ν % p ^ k := by
      intro a ha
      rw [show a + (ν + p ^ k - a) = ν + p ^ k * 1 by omega, Nat.add_mul_mod_self_left]
    by_cases hp2' : p = 2
    · subst hp2'
      have hev : (2 ^ k) % 2 = 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ]; simp
      have hν2 : ν % 2 = 0 := by rcases hν with h | h <;> omega
      refine ⟨1, ν + 2 ^ k - 1, Nat.coprime_one_left _, ?_, hmod 1 (by omega)⟩
      apply Nat.Coprime.pow_right
      rw [coprime_two_iff]; omega
    · have hp3 : 3 ≤ p := by omega
      have hcp : ∀ b, ¬ p ∣ b → Nat.Coprime b (p ^ k) := fun b hb =>
        Nat.Coprime.pow_right _ ((hp.coprime_iff_not_dvd.2 hb).symm)
      by_cases h1 : p ∣ ν + p ^ k - 1
      · refine ⟨2, ν + p ^ k - 2, hcp 2 ?_, hcp _ ?_, hmod 2 (by omega)⟩
        · intro h; have := Nat.le_of_dvd (by norm_num) h; omega
        · intro h
          have h3 : p ∣ (ν + p ^ k - 1) - (ν + p ^ k - 2) := Nat.dvd_sub h1 h
          rw [show ν + p ^ k - 1 - (ν + p ^ k - 2) = 1 by omega] at h3
          exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
      · exact ⟨1, ν + p ^ k - 1, Nat.coprime_one_left _, hcp _ h1, hmod 1 (by omega)⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ ν hν
    have hνa : a % 2 = 1 ∨ ν % 2 = 0 := by
      rcases hν with h | h
      · exact Or.inl (mul_odd h).1
      · exact Or.inr h
    have hνb : b % 2 = 1 ∨ ν % 2 = 0 := by
      rcases hν with h | h
      · exact Or.inl (mul_odd h).2
      · exact Or.inr h
    obtain ⟨a1, b1, ha1, hb1, hs1⟩ := iha (by omega) ν hνa
    obtain ⟨a2, b2, ha2, hb2, hs2⟩ := ihb (by omega) ν hνb
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hab a1 a2
    obtain ⟨y, hy1, hy2⟩ := Nat.chineseRemainder hab b1 b2
    refine ⟨x, y, ?_, ?_, ?_⟩
    · exact Nat.Coprime.mul_right (by rw [Nat.Coprime, hx1.gcd_eq]; exact ha1)
        (by rw [Nat.Coprime, hx2.gcd_eq]; exact ha2)
    · exact Nat.Coprime.mul_right (by rw [Nat.Coprime, hy1.gcd_eq]; exact hb1)
        (by rw [Nat.Coprime, hy2.gcd_eq]; exact hb2)
    · apply (Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      exact ⟨(Nat.ModEq.add hx1 hy1).trans hs1, (Nat.ModEq.add hx2 hy2).trans hs2⟩

theorem coprime_mod {a g : ℕ} (h : Nat.Coprime a g) : Nat.Coprime (a % g) g := by
  rw [Nat.Coprime, ← Nat.gcd_rec g a, Nat.gcd_comm]; exact h

/-- The units part of local admissibility for `M_2`. -/
theorem units_cond {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    (∃ u ∈ Xu g, ∃ v ∈ Xu g, v < g ∧ (u + v) % g = n % g) ↔ (g % 2 = 1 ∨ n % 2 = 0) := by
  constructor
  · rintro ⟨u, ⟨-, -, hu⟩, v, ⟨-, -, hv⟩, -, huv⟩
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · right
      have h2 : 2 ∣ g := Nat.dvd_of_mod_eq_zero h
      have hu2 : u % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one u with h' | h'
        · have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h') h2; rw [hu] at this; omega
        · exact h'
      have hv2 : v % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one v with h' | h'
        · have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h') h2; rw [hv] at this; omega
        · exact h'
      have := congrArg (· % 2) huv
      simp only [Nat.mod_mod_of_dvd _ h2] at this
      omega
    · left; exact h
  · intro h
    obtain ⟨a, b, ha, hb, hab⟩ := sum_two_units g (by omega) n h
    have hpos : ∀ x, Nat.Coprime (x % g) g → 1 ≤ x % g := by
      intro x hx
      by_contra h0
      rw [show x % g = 0 by omega, Nat.Coprime, Nat.gcd_zero_left] at hx; omega
    refine ⟨a % g, ⟨hpos a (coprime_mod ha), Nat.mod_lt _ (by omega), coprime_mod ha⟩,
      b % g, ⟨hpos b (coprime_mod hb), Nat.mod_lt _ (by omega), coprime_mod hb⟩,
      Nat.mod_lt _ (by omega), ?_⟩
    rw [← Nat.add_mod]; exact hab

/-! ## `Π(u,v,e)` and rule-solvability for these models -/

theorem lowPair_M1_of_MY {g : ℕ} {Y : Set ℕ} {n u v e : ℕ} (hl : LowPair g (MY g Y) n u v e) :
    LowPair g (M1 g) n u v e := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := hl
  exact ⟨h1, show v < g by simpa [MY] using h4, h3, h4, h5, h6, h7⟩

/-- The rule for even `g` and `gcd(n, g-1) = 1` (any `Y`): `n` is rule-solvable iff (a low pair
with `e = 0` exists and (`h` is not special or `s(h) + n_0` is even)) or (a low pair with `e = 1`
exists and (`h-1` is not special or `s(h-1) + n_0` is even)). -/
theorem rs_MY_even {g : ℕ} (hg : 2 ≤ g) (heven : g % 2 = 0) (Y : Set ℕ) {n : ℕ}
    (hn : Nat.Coprime n (g - 1)) :
    RuleSolvable g (MY g Y) n ↔
      ((∃ u v, LowPair g (MY g Y) n u v 0) ∧
        (¬ Special g (n / g) ∨ (sg g (n / g) + n % g) % 2 = 0)) ∨
      ((∃ u v, LowPair g (MY g Y) n u v 1) ∧
        (¬ Special g (n / g - 1) ∨ (sg g (n / g - 1) + n % g) % 2 = 0)) := by
  have hg1 := pow_r_MY g Y
  have hP : ∀ {u v e π : ℕ}, LowPair g (MY g Y) n u v e → π ≤ 1 →
      (PiCond g (MY g Y) n u v e π ↔ (sg g (n / g - e) + n % g + π) % 2 = 0) :=
    fun hl hπ => piCond_M1_even hg heven hn (lowPair_M1_of_MY hl) hπ
  constructor
  · rintro ⟨u, v, e, hl, -, hor⟩
    have he := hl.2.2.2.2.1
    rw [hg1] at hor
    have hor' : ¬ Special g (n / g - e) ∨ (sg g (n / g - e) + n % g) % 2 = 0 := by
      rcases hor with h | h
      · exact Or.inl h
      · right; simpa using (hP hl (Nat.zero_le 1)).1 h
    rcases e_cases he with rfl | rfl
    · left; exact ⟨⟨u, v, hl⟩, by simpa using hor'⟩
    · right; exact ⟨⟨u, v, hl⟩, hor'⟩
  · rintro (⟨⟨u, v, hl⟩, h2⟩ | ⟨⟨u, v, hl⟩, h2⟩)
    · refine ⟨u, v, 0, hl, ⟨(sg g (n / g) + n % g) % 2, by omega,
        (hP hl (by omega)).2 (by simp; omega)⟩, ?_⟩
      rw [hg1]
      rcases h2 with h | h
      · left; simpa using h
      · right; exact (hP hl (by omega)).2 (by simp; omega)
    · refine ⟨u, v, 1, hl, ⟨(sg g (n / g - 1) + n % g) % 2, by omega,
        (hP hl (by omega)).2 (by omega)⟩, ?_⟩
      rw [hg1]
      rcases h2 with h | h
      · left; exact h
      · right; exact (hP hl (by omega)).2 (by omega)

/-- For odd `g` and a low pair `(u,v,e)`, put `N_π = n_0 + e g + s(h-e) + (g-1) π`
(so `N_π = 2 s(x)` up to multiples of `2(g-1)`).  Then `N_π ≡ n (mod 2)`, and for even `n`,
`N_π / 2 ≡ n / 2 (mod H)`, `H = (g-1)/2`. -/
theorem N_facts {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1) {Y : Set ℕ} {n u v e : ℕ}
    (hl : LowPair g (MY g Y) n u v e) (π : ℕ) :
    (n % g + e * g + sg g (n / g - e) + (g - 1) * π) % 2 = n % 2 ∧
    (n % 2 = 0 → Nat.ModEq ((g - 1) / 2)
      ((n % g + e * g + sg g (n / g - e) + (g - 1) * π) / 2) (n / 2)) := by
  obtain ⟨-, -, -, -, -, heh, -⟩ := hl
  rw [pow_r_MY] at heh
  set M := n / g - e with hM
  set H := (g - 1) / 2 with hHdef
  have hH : g = 2 * H + 1 := by omega
  have hgm1 : (g - 1) * π = 2 * (H * π) := by rw [show g - 1 = 2 * H by omega]; ring
  rw [hgm1]
  have hnN : n = n % g + g * (M + e) := by
    have := Nat.mod_add_div n g; rw [hM, Nat.sub_add_cancel heh]; omega
  have hsM := sg_mod_two_of_odd hg hodd M
  have hexp1 : g * (M + e) = 2 * (H * M) + M + 2 * (H * e) + e := by rw [hH]; ring
  have hexp2 : e * g = 2 * (H * e) + e := by rw [hH]; ring
  refine ⟨by omega, fun hn2 => ?_⟩
  obtain ⟨t, ht⟩ := dvd_sub_sg (by omega : 2 ≤ g) M
  apply (Nat.modEq_iff_dvd).mpr
  set N := n % g + e * g + sg g M + 2 * (H * π) with hN
  have hN2 : N % 2 = 0 := by omega
  refine ⟨(M : ℤ) + t - π, ?_⟩
  have h1 : (2 : ℤ) * ((N / 2 : ℕ) : ℤ) = N := by
    have : 2 * (N / 2) = N := by omega
    exact_mod_cast this
  have h2 : (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = n := by
    have : 2 * (n / 2) = n := by omega
    exact_mod_cast this
  have hNZ : (N : ℤ) = (n % g : ℕ) + e * g + sg g M + 2 * (H * π) := by rw [hN]; push_cast; ring
  have hnZ : (n : ℤ) = (n % g : ℕ) + g * (M + e) := by exact_mod_cast hnN
  have hgZ : (g : ℤ) = 2 * H + 1 := by exact_mod_cast hH
  have key : (2 : ℤ) * (((n / 2 : ℕ) : ℤ) - ((N / 2 : ℕ) : ℤ) - (H : ℤ) * ((M : ℤ) + t - π)) = 0 := by
    rw [hgZ] at ht hnZ hNZ
    linear_combination h2 - h1 + hnZ - hNZ + ht
  have := (mul_eq_zero.mp key).resolve_left (by norm_num)
  linear_combination this

/-- **Key computation for odd `g`.**  For a low pair `(u,v,e)` and `π ≤ 1`:
`π ∈ Π(u,v,e)` iff `n` is even, `gcd(n/2, H) = 1` and `N_π / 2` is odd. -/
theorem piCond_MY_odd {g : ℕ} (hg : 3 ≤ g) (hodd : g % 2 = 1) {Y : Set ℕ} {n u v e π : ℕ}
    (hl : LowPair g (MY g Y) n u v e) :
    PiCond g (MY g Y) n u v e π ↔ n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2) ∧
      ((n % g + e * g + sg g (n / g - e) + (g - 1) * π) / 2) % 2 = 1 := by
  obtain ⟨hNp, hNm⟩ := N_facts hg hodd hl π
  obtain ⟨-, -, hu, hv, he, heh, huv⟩ := hl
  have hg1 := pow_r_MY g Y
  rw [hg1] at hu hv heh huv
  have hsu : sg g u = u := sg_lt (by omega) hu
  have hsv : sg g v = v := sg_lt (by omega) hv
  unfold PiCond
  simp only [MY, Rc, Set.mem_ofPred_eq, pow_one] at hNp hNm ⊢
  rw [hsu, hsv]
  set M := n / g - e with hM
  set H := (g - 1) / 2 with hHdef
  have hH : g - 1 = 2 * H := by omega
  set N := n % g + e * g + sg g M + (g - 1) * π with hN
  have hqZ : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := q_cast (by omega)
  have huvZ : (u : ℤ) + v = (n % g : ℕ) + e * g := by exact_mod_cast huv
  have hT : (sg g M : ℤ) + ((g : ℤ) - 1) * π - ((u : ℤ) - v) = (N : ℤ) - 2 * u := by
    rw [hqZ, hN]; push_cast at huvZ ⊢; linear_combination huvZ
  rw [hT]
  have hS : (u : ℤ) + ((N : ℤ) - 2 * u) / 2 = ((N / 2 : ℕ) : ℤ) := by push_cast; omega
  rw [hS, gcd_int_nat (by omega), hH]
  have hev : ((N : ℤ) - 2 * u) % 2 = 0 ↔ N % 2 = 0 := by omega
  rw [hev]
  show N % 2 = 0 ∧ Nat.Coprime (N / 2) (2 * H) ↔ _
  rw [Nat.coprime_mul_iff_right, coprime_two_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hn2 : n % 2 = 0 := by omega
    refine ⟨hn2, ?_, h2⟩
    rw [Nat.Coprime, ← (hNm hn2).gcd_eq]; exact h3
  · rintro ⟨hn2, h2, h3⟩
    refine ⟨by omega, h3, ?_⟩
    rw [Nat.Coprime, (hNm hn2).gcd_eq]; exact h2

/-- The rule for `g ≡ 3 (mod 4)` (so `H = (g-1)/2` is odd), for even `n` with
`gcd(n/2, H) = 1` (any `Y`): every low pair has exactly one admissible parity, and `n` is
rule-solvable iff (a low pair with `e = 0` exists and (`h` not special or `(n_0 + s(h))/2` odd))
or (a low pair with `e = 1` exists and (`h - 1` not special or `(n_0 + g + s(h-1))/2` odd)). -/
theorem rs_MY_odd3 {g : ℕ} (hg : 3 ≤ g) (h3 : g % 4 = 3) (Y : Set ℕ) {n : ℕ}
    (hn2 : n % 2 = 0) (hcop : Nat.Coprime (n / 2) ((g - 1) / 2)) :
    RuleSolvable g (MY g Y) n ↔
      ((∃ u v, LowPair g (MY g Y) n u v 0) ∧
        (¬ Special g (n / g) ∨ ((n % g + sg g (n / g)) / 2) % 2 = 1)) ∨
      ((∃ u v, LowPair g (MY g Y) n u v 1) ∧
        (¬ Special g (n / g - 1) ∨ ((n % g + g + sg g (n / g - 1)) / 2) % 2 = 1)) := by
  have hodd : g % 2 = 1 := by omega
  have hg1 := pow_r_MY g Y
  have hex : ∀ {u v e}, LowPair g (MY g Y) n u v e → ∃ π ≤ 1, PiCond g (MY g Y) n u v e π := by
    intro u v e hl
    have hN := (N_facts hg hodd hl 0).1
    simp only [mul_zero, add_zero] at hN
    rcases Nat.mod_two_eq_zero_or_one ((n % g + e * g + sg g (n / g - e)) / 2) with h | h
    · refine ⟨1, le_rfl, (piCond_MY_odd hg hodd hl).2 ⟨hn2, hcop, ?_⟩⟩
      simp only [mul_one]; omega
    · refine ⟨0, Nat.zero_le _, (piCond_MY_odd hg hodd hl).2 ⟨hn2, hcop, ?_⟩⟩
      simpa using h
  constructor
  · rintro ⟨u, v, e, hl, -, hor⟩
    have he := hl.2.2.2.2.1
    rw [hg1] at hor
    have hor' : ¬ Special g (n / g - e) ∨ ((n % g + e * g + sg g (n / g - e)) / 2) % 2 = 1 := by
      rcases hor with h | h
      · exact Or.inl h
      · right; have := ((piCond_MY_odd hg hodd hl).1 h).2.2; simpa using this
    rcases e_cases he with rfl | rfl
    · left; exact ⟨⟨u, v, hl⟩, by simpa using hor'⟩
    · right; exact ⟨⟨u, v, hl⟩, by simpa using hor'⟩
  · rintro (⟨⟨u, v, hl⟩, h2⟩ | ⟨⟨u, v, hl⟩, h2⟩)
    · refine ⟨u, v, 0, hl, hex hl, ?_⟩
      rw [hg1]
      rcases h2 with h | h
      · left; simpa using h
      · right; exact (piCond_MY_odd hg hodd hl).2 ⟨hn2, hcop, by simpa using h⟩
    · refine ⟨u, v, 1, hl, hex hl, ?_⟩
      rw [hg1]
      rcases h2 with h | h
      · left; exact h
      · right; exact (piCond_MY_odd hg hodd hl).2 ⟨hn2, hcop, by simpa using h⟩

/-- The rule for `g ≡ 1 (mod 4)` (`H` even), for even `n` with `gcd(n/2, H) = 1` (any `Y`):
`Π(u,v,e) = {0,1}` for every low pair, so `n` is rule-solvable iff it has a low pair. -/
theorem rs_MY_odd1 {g : ℕ} (hg : 3 ≤ g) (h1 : g % 4 = 1) (Y : Set ℕ) {n : ℕ}
    (hn2 : n % 2 = 0) (hcop : Nat.Coprime (n / 2) ((g - 1) / 2)) :
    RuleSolvable g (MY g Y) n ↔ ∃ u v e, LowPair g (MY g Y) n u v e := by
  have hodd : g % 2 = 1 := by omega
  constructor
  · rintro ⟨u, v, e, hl, -⟩; exact ⟨u, v, e, hl⟩
  · rintro ⟨u, v, e, hl⟩
    have hP0 : PiCond g (MY g Y) n u v e 0 := by
      refine (piCond_MY_odd hg hodd hl).2 ⟨hn2, hcop, ?_⟩
      have hm := (N_facts hg hodd hl 0).2 hn2
      have h2H : 2 ∣ (g - 1) / 2 := ⟨(g - 1) / 4, by omega⟩
      have hm2 : _ % 2 = _ % 2 := hm.of_dvd h2H
      have hno : (n / 2) % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (n / 2) with h | h
        · exfalso
          have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) h2H
          rw [hcop] at this; omega
        · exact h
      omega
    exact ⟨u, v, e, hl, ⟨0, Nat.zero_le _, hP0⟩, Or.inr hP0⟩

/-! ## Low pairs for `M_1` -/

theorem lp0_mk {g : ℕ} (hg : 2 ≤ g) {n : ℕ} (hn0 : 1 ≤ n % g) :
    LowPair g (MY g {v | v < g}) n 1 (n % g - 1) 0 := by
  have hg1 := pow_r_MY g {v | v < g}
  have hn0' : n % g < g := Nat.mod_lt _ (by omega)
  refine ⟨⟨le_rfl, by omega, Nat.coprime_one_left _⟩, ?_, ?_, ?_, by omega, Nat.zero_le _, ?_⟩
  · show n % g - 1 < g; omega
  all_goals rw [hg1]; omega

theorem lp1_mk {g : ℕ} (hg : 2 ≤ g) {n : ℕ} (hn0 : n % g ≤ g - 2) (hh : 1 ≤ n / g) :
    LowPair g (MY g {v | v < g}) n (g - 1) (n % g + 1) 1 := by
  have hg1 := pow_r_MY g {v | v < g}
  have hn0' : n % g < g := Nat.mod_lt _ (by omega)
  refine ⟨⟨by omega, by omega, (coprime_g_pred hg).symm⟩, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
  · show n % g + 1 < g; omega
  all_goals rw [hg1]; omega

theorem no_lp0 {g : ℕ} {Y : Set ℕ} {n u v : ℕ} (hn0 : n % g = 0) :
    ¬ LowPair g (MY g Y) n u v 0 := by
  rintro ⟨⟨hu1, -, -⟩, -, -, -, -, -, huv⟩
  rw [pow_r_MY] at huv; omega

theorem no_lp1 {g : ℕ} {Y : Set ℕ} {n u v : ℕ} (hn0 : n % g = g - 1) :
    ¬ LowPair g (MY g Y) n u v 1 := by
  rintro ⟨-, -, hu, hv, -, -, huv⟩
  rw [pow_r_MY] at hu hv huv; omega

theorem kH_par {g : ℕ} (h3 : g % 4 = 3) (k : ℕ) :
    k * (g - 1) = 2 * (k * ((g - 1) / 2)) ∧ (k * ((g - 1) / 2)) % 2 = k % 2 := by
  constructor
  · have : g - 1 = 2 * ((g - 1) / 2) := by omega
    conv_lhs => rw [this]
    ring
  · rw [Nat.mul_mod, show ((g - 1) / 2) % 2 = 1 by omega, mul_one, Nat.mod_mod]

/-! ## Theorem `thm:closed`(b) for odd `g` -/

/-- `thm:closed`(b), local admissibility for odd `g`: `n` is locally admissible for `M_1` iff
`n` is even and `gcd(n/2, (g-1)/2) = 1`. -/
theorem closed_b_locAdm_odd (g : ℕ) (hg : 3 ≤ g) (hodd : g % 2 = 1) (n : ℕ) :
    LocAdm g (M1 g) n ↔ n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2) := by
  rw [M1_eq, locAdm_MY (by omega), sCond_odd hg hodd]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨1, ⟨le_rfl, by omega, Nat.coprime_one_left _⟩, (n + g - 1) % g,
      Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩, h⟩
    rw [Nat.add_mod_mod, show 1 + (n + g - 1) = n + g * 1 by omega, Nat.add_mul_mod_self_left]

theorem sol_lt_g {g : ℕ} (hg : 2 ≤ g) (A : AdmData) {d : ℕ} (hd : d < g) {x y : ℕ}
    (h : (x, y) ∈ Sol g A d) : x = y ∧ x + y = d ∧ (sg g x : ℤ) % ((g : ℤ) - 1) ∈ A.R := by
  obtain ⟨hxy, hs, -, -, hR⟩ := h
  simp only at hxy hs hR
  rw [sg_lt hg (show x < g by omega), sg_lt hg (show y < g by omega)] at hs
  exact ⟨hs, hxy, hR⟩

/-- **Theorem `thm:closed`(b), `g ≡ 3 (mod 4)`.**

Paper: D9 §2, Theorem \ref{thm:closed}(b) (label thm:closed), the case `g ≡ 3 (mod 4)`.  For the
model `M_1`: (1) `n` is locally admissible iff `n` is even and `gcd(n/2, (g-1)/2) = 1`;
(2) a locally admissible `n = d g^K` or `n = (d+1) g^K - 1` with `1 ≤ d ≤ g-1`, `K ≥ 0`, `d` even
and `K ≡ d/2 (mod 2)` has `Sol(n) = ∅`; (3) every other locally admissible `n ≥ g^8` has
`Sol(n) ≠ ∅` (stated as: `n ≥ g^8`, locally admissible, `Sol(n) = ∅` implies one of the forms). -/
theorem closed_b_odd3 (g : ℕ) (hg : 3 ≤ g) (h3 : g % 4 = 3) :
    (∀ n, LocAdm g (M1 g) n ↔ n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2)) ∧
    (∀ n d K, 1 ≤ d → d ≤ g - 1 → d % 2 = 0 → K % 2 = (d / 2) % 2 →
      (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1) → LocAdm g (M1 g) n → Sol g (M1 g) n = ∅) ∧
    (∀ n, g ^ 8 ≤ n → LocAdm g (M1 g) n → Sol g (M1 g) n = ∅ →
      ∃ d K, 1 ≤ d ∧ d ≤ g - 1 ∧ d % 2 = 0 ∧ K % 2 = (d / 2) % 2 ∧
        (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1)) := by
  have hodd : g % 2 = 1 := by omega
  have hg2 : 2 ≤ g := by omega
  have hH : ((g - 1) / 2) % 2 = 1 := by omega
  refine ⟨closed_b_locAdm_odd g hg hodd, ?_, ?_⟩
  · intro n d K hd1 hd hde hK hform hla
    obtain ⟨hn2, hcop⟩ := (closed_b_locAdm_odd g hg hodd n).1 hla
    rcases K with _ | K
    · -- `n = d < g`: `x = y = d/2` is even, hence not prime to `g - 1`
      have hnd : n = d := by rcases hform with rfl | rfl <;> simp
      subst hnd
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      obtain ⟨hxy', hsum, hR⟩ := sol_lt_g hg2 (M1 g) (by omega) hxy
      have hR' : Int.gcd ((sg g x : ℤ) % ((g : ℤ) - 1)) ((g : ℤ) - 1) = 1 := hR
      rw [gcd_int_nat hg2, sg_lt hg2 (by omega)] at hR'
      have h2x : 2 ∣ x := ⟨x / 2, by omega⟩
      have := Nat.dvd_gcd h2x (show 2 ∣ g - 1 from ⟨(g - 1) / 2, by omega⟩)
      rw [hR'] at this; omega
    apply structure_i g hg2 (M1 g) n
    rw [M1_eq, rs_MY_odd3 hg h3 _ hn2 hcop]
    obtain ⟨hKe, hKp⟩ := kH_par h3 K
    rcases hform with rfl | rfl
    · have hn0 : d * g ^ (K + 1) % g = 0 := by rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
      have hh : d * g ^ (K + 1) / g = d * g ^ K := by
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
      rw [hn0, hh]
      rintro (⟨⟨u, v, hl⟩, -⟩ | ⟨-, h3'⟩)
      · exact no_lp0 hn0 hl
      · have hdd : d * g ^ K - 1 = (d - 1 + 1) * g ^ K - 1 := by rw [Nat.sub_add_cancel hd1]
        rw [hdd] at h3'
        rcases h3' with h | h
        · exact h (Or.inr ⟨d - 1, K, by omega, by omega, rfl⟩)
        · rw [sg_special hg2 (by omega) (by omega)] at h
          omega
    · have hdec := special_decomp g d K hg2
      have hn0 : ((d + 1) * g ^ (K + 1) - 1) % g = g - 1 := by
        rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hh : ((d + 1) * g ^ (K + 1) - 1) / g = (d + 1) * g ^ K - 1 := by
        rw [hdec, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hn0, hh]
      rintro (⟨-, h2⟩ | ⟨⟨u, v, hl⟩, -⟩)
      · rcases h2 with h | h
        · exact h (Or.inr ⟨d, K, hd1, hd, rfl⟩)
        · rw [sg_special hg2 hd1 hd K] at h
          omega
      · exact no_lp1 hn0 hl
  · intro n hn8 hla hsol
    obtain ⟨hn2, hcop⟩ := (closed_b_locAdm_odd g hg hodd n).1 hla
    have hrs : ¬ RuleSolvable g (M1 g) n := fun h => by
      have := structure_ii g hg2 (M1 g) n (by simpa [M1] using hn8) h
      rw [hsol] at this; exact Set.not_nonempty_empty this
    rw [M1_eq, rs_MY_odd3 hg h3 _ hn2 hcop] at hrs
    have hh : g ≤ n / g := by
      have := h_ge_of_ge (r := 1) hg2 (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn8)
      simpa using this
    have hn0 : n % g < g := Nat.mod_lt _ (by omega)
    have hndec : n = n % g + g * (n / g) := (Nat.mod_add_div n g).symm
    push Not at hrs
    obtain ⟨hA, hB⟩ := hrs
    rcases Nat.lt_or_ge (n % g) 1 with h0 | h0
    · -- `n_0 = 0`: `h - 1` special
      have hl := lp1_mk hg2 (show n % g ≤ g - 2 by omega) (by omega)
      obtain ⟨hs, hpar⟩ := hB ⟨_, _, hl⟩
      have hN := (N_facts hg hodd hl 0).1
      simp only [mul_zero, add_zero, one_mul] at hN
      rcases structure_iii_cover hg2 hh with ⟨-, a⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
      · exact absurd hs a
      · rw [h9] at hs; exact absurd hs (fam9_facts hg2 hd1 hd k).2.2.2.1
      · obtain ⟨-, s1, -, -, -⟩ := fam0_facts hg2 hd1 hd k
        rw [h0', s1] at hpar hN
        obtain ⟨hKe, hKp⟩ := kH_par h3 (k + 1)
        refine ⟨d, k + 2, hd1, hd, by omega, by omega, Or.inl ?_⟩
        rw [hndec, h0', show n % g = 0 by omega]; ring
    · rcases Nat.lt_or_ge (n % g) (g - 1) with h1 | h1
      · exact absurd ⟨(hA ⟨_, _, lp0_mk hg2 h0⟩).1,
          (hB ⟨_, _, lp1_mk hg2 (show n % g ≤ g - 2 by omega) (by omega)⟩).1⟩
          (not_both_special hg2 hh)
      · -- `n_0 = g - 1`: `h` special
        have hl := lp0_mk hg2 h0
        obtain ⟨hs, hpar⟩ := hA ⟨_, _, hl⟩
        have hN := (N_facts hg hodd hl 0).1
        simp only [mul_zero, add_zero, zero_mul, Nat.sub_zero] at hN
        rcases structure_iii_cover hg2 hh with ⟨a, -⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
        · exact absurd hs a
        · rw [h9, (fam9_facts hg2 hd1 hd k).1] at hpar hN
          obtain ⟨hKe, hKp⟩ := kH_par h3 (k + 1)
          refine ⟨d, k + 2, hd1, hd, by omega, by omega, Or.inr ?_⟩
          rw [hndec, h9, show n % g = g - 1 by omega, special_decomp g d (k + 1) hg2]
        · rw [h0'] at hs; exact absurd hs (fam0_facts hg2 hd1 hd k).2.2.1

/-- **Theorem `thm:closed`(b), `g ≡ 1 (mod 4)`.**

Paper: D9 §2, Theorem \ref{thm:closed}(b) (label thm:closed), the case `g ≡ 1 (mod 4)`.  For the
model `M_1`: (1) `n` is locally admissible iff `n` is even and `gcd(n/2, (g-1)/2) = 1`; (2) "there
is no such form": every locally admissible `n ≥ g^8` has `Sol(n) ≠ ∅`. -/
theorem closed_b_odd1 (g : ℕ) (hg : 3 ≤ g) (h1 : g % 4 = 1) :
    (∀ n, LocAdm g (M1 g) n ↔ n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2)) ∧
    (∀ n, g ^ 8 ≤ n → LocAdm g (M1 g) n → (Sol g (M1 g) n).Nonempty) := by
  have hodd : g % 2 = 1 := by omega
  have hg2 : 2 ≤ g := by omega
  refine ⟨closed_b_locAdm_odd g hg hodd, fun n hn8 hla => ?_⟩
  obtain ⟨hn2, hcop⟩ := (closed_b_locAdm_odd g hg hodd n).1 hla
  apply structure_ii g hg2 (M1 g) n (by simpa [M1] using hn8)
  have hh : g ≤ n / g := by
    have := h_ge_of_ge (r := 1) hg2 (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn8)
    simpa using this
  rw [M1_eq, rs_MY_odd1 hg h1 _ hn2 hcop]
  rcases Nat.lt_or_ge (n % g) 1 with h0 | h0
  · exact ⟨_, _, _, lp1_mk hg2 (show n % g ≤ g - 2 by omega) (by omega)⟩
  · exact ⟨_, _, _, lp0_mk hg2 h0⟩

/-! ## Theorem `thm:closed`(c): the model `M_2` -/

/-- `A_0(n_0)`: `n_0` is a sum of two units. -/
def A0 (g n0 : ℕ) : Prop := ∃ u ∈ Xu g, ∃ v ∈ Xu g, u + v = n0

/-- `A_1(n_0)`: `n_0 + g` is a sum of two units. -/
def A1 (g n0 : ℕ) : Prop := ∃ u ∈ Xu g, ∃ v ∈ Xu g, u + v = n0 + g

theorem m1_units_part {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    ∃ u ∈ Xu g, ∃ v ∈ {v | v < g}, v < g ∧ (u + v) % g = n % g := by
  refine ⟨1, ⟨le_rfl, by omega, Nat.coprime_one_left _⟩, (n + g - 1) % g,
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod_mod, show 1 + (n + g - 1) = n + g * 1 by omega, Nat.add_mul_mod_self_left]

/-- `thm:closed`(c), first sentence: `n` is locally admissible for `M_2` iff it is locally
admissible for `M_1` and, when `g` is even, `n` is even.  (The proof uses that a residue is a sum
of two units mod `g` iff `g` is odd or the residue is even, `units_cond`, proved through the
Chinese remainder theorem as in the paper.) -/
theorem closed_c_locAdm (g : ℕ) (hg : 2 ≤ g) (n : ℕ) :
    LocAdm g (M2 g) n ↔ LocAdm g (M1 g) n ∧ (g % 2 = 0 → n % 2 = 0) := by
  rw [M2, M1_eq, locAdm_MY hg, locAdm_MY hg, units_cond hg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨m1_units_part hg n, h2⟩, fun hge => ?_⟩
    rcases h1 with h | h
    · omega
    · exact h
  · rintro ⟨⟨-, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    rcases Nat.mod_two_eq_zero_or_one g with h | h
    · exact Or.inr (h3 h)
    · exact Or.inl h

theorem A0_of_lp {g : ℕ} {n u v : ℕ} (hl : LowPair g (MY g (Xu g)) n u v 0) : A0 g (n % g) := by
  obtain ⟨hu, hv, -, -, -, -, huv⟩ := hl
  rw [pow_r_MY] at huv
  exact ⟨u, hu, v, hv, by omega⟩

theorem A1_of_lp {g : ℕ} {n u v : ℕ} (hl : LowPair g (MY g (Xu g)) n u v 1) : A1 g (n % g) := by
  obtain ⟨hu, hv, -, -, -, -, huv⟩ := hl
  rw [pow_r_MY] at huv
  exact ⟨u, hu, v, hv, by omega⟩

theorem lp_of_A0 {g : ℕ} {n : ℕ} (h : A0 g (n % g)) : ∃ u v, LowPair g (MY g (Xu g)) n u v 0 := by
  obtain ⟨u, hu, v, hv, huv⟩ := h
  have hg1 := pow_r_MY g (Xu g)
  refine ⟨u, v, hu, hv, ?_, ?_, by omega, Nat.zero_le _, ?_⟩
  all_goals rw [hg1]
  · exact hu.2.1
  · exact hv.2.1
  · omega

theorem lp_of_A1 {g : ℕ} {n : ℕ} (h : A1 g (n % g)) (hh : 1 ≤ n / g) :
    ∃ u v, LowPair g (MY g (Xu g)) n u v 1 := by
  obtain ⟨u, hu, v, hv, huv⟩ := h
  have hg1 := pow_r_MY g (Xu g)
  refine ⟨u, v, hu, hv, ?_, ?_, le_rfl, ?_, ?_⟩
  all_goals rw [hg1]
  · exact hu.2.1
  · exact hv.2.1
  · exact hh
  · omega

theorem A_of_locAdm {g : ℕ} (hg : 2 ≤ g) {n : ℕ} (h : LocAdm g (M2 g) n) :
    A0 g (n % g) ∨ A1 g (n % g) := by
  rw [M2, locAdm_MY hg] at h
  obtain ⟨⟨u, hu, v, hv, -, huv⟩, -⟩ := h
  have hn0 : n % g < g := Nat.mod_lt _ (by omega)
  have hu' := hu.2.1
  have hv' := hv.2.1
  rcases Nat.lt_or_ge (u + v) g with hlt | hge
  · left; rw [Nat.mod_eq_of_lt hlt] at huv; exact ⟨u, hu, v, hv, huv⟩
  · right
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at huv
    exact ⟨u, hu, v, hv, by omega⟩

theorem fam9_dm {g : ℕ} (hg : 2 ≤ g) {d k l : ℕ} (hl : l < g) :
    fam9 g 1 d k l % g = l ∧ fam9 g 1 d k l / g = (d + 1) * g ^ k - 1 := by
  have := div_mod_fam (r := 1) (H := (d + 1) * g ^ k - 1) hg (by simpa using hl)
  simp only [pow_one] at this
  simp only [fam9, pow_one]
  exact ⟨this.2, this.1⟩

theorem fam0_dm {g : ℕ} (hg : 2 ≤ g) {d k l : ℕ} (hl : l < g) :
    fam0 g 1 d k l % g = l ∧ fam0 g 1 d k l / g = d * g ^ k := by
  have := div_mod_fam (r := 1) (H := d * g ^ k) hg (by simpa using hl)
  simp only [pow_one] at this
  simp only [fam0, pow_one]
  exact ⟨this.2, this.1⟩

theorem oddmul_par {g : ℕ} (heven : g % 2 = 0) (hg : 2 ≤ g) (k : ℕ) :
    (k * (g - 1)) % 2 = k % 2 := by
  rw [Nat.mul_mod, show (g - 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]

/-- **Theorem `thm:closed`(c), `g` even.**

Paper: D9 §2, Theorem \ref{thm:closed}(c) (label thm:closed), the case `g` even.  For the model
`M_2`, with `[d (g-1)^k n_0] = fam9 g 1 d k n_0` and `[d 0^k n_0] = fam0 g 1 d k n_0`
(`1 ≤ d ≤ g-1`, `k ≥ 1`, `n_0 < g`): (1) a locally admissible `[d (g-1)^k n_0]` with `A_0(n_0)`,
not `A_1(n_0)` and `d + k` odd has `Sol = ∅`; (2) a locally admissible `[d 0^k n_0]` with
`A_1(n_0)`, not `A_0(n_0)` and `d + k` even has `Sol = ∅`; (3) every other locally admissible
`n ≥ g^8` has `Sol(n) ≠ ∅` (stated as: `Sol(n) = ∅` forces one of the two shapes with its
conditions).  These `n` are automatically `≥ g^2`. -/
theorem closed_c_even (g : ℕ) (hg : 2 ≤ g) (heven : g % 2 = 0) :
    (∀ d k l, 1 ≤ d → d ≤ g - 1 → 1 ≤ k → l < g → LocAdm g (M2 g) (fam9 g 1 d k l) →
      A0 g l → ¬ A1 g l → (d + k) % 2 = 1 → Sol g (M2 g) (fam9 g 1 d k l) = ∅) ∧
    (∀ d k l, 1 ≤ d → d ≤ g - 1 → 1 ≤ k → l < g → LocAdm g (M2 g) (fam0 g 1 d k l) →
      A1 g l → ¬ A0 g l → (d + k) % 2 = 0 → Sol g (M2 g) (fam0 g 1 d k l) = ∅) ∧
    (∀ n, g ^ 8 ≤ n → LocAdm g (M2 g) n → Sol g (M2 g) n = ∅ →
      ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ 1 ≤ k ∧
        ((n = fam9 g 1 d k (n % g) ∧ A0 g (n % g) ∧ ¬ A1 g (n % g) ∧ (d + k) % 2 = 1) ∨
         (n = fam0 g 1 d k (n % g) ∧ A1 g (n % g) ∧ ¬ A0 g (n % g) ∧ (d + k) % 2 = 0))) := by
  have hcopn : ∀ n, LocAdm g (M2 g) n → Nat.Coprime n (g - 1) ∧ n % 2 = 0 := fun n h =>
    ⟨(closed_b_locAdm_even g hg heven n).1 ((closed_c_locAdm g hg n).1 h).1,
      ((closed_c_locAdm g hg n).1 h).2 heven⟩
  have hl2 : ∀ n, n % 2 = 0 → (n % g) % 2 = 0 := fun n hn => by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)]; exact hn
  refine ⟨?_, ?_, ?_⟩
  · intro d k l hd1 hd hk hl hla hA0 hA1 hpar
    obtain ⟨hn, hn2⟩ := hcopn _ hla
    obtain ⟨hmod, hdiv⟩ := fam9_dm (d := d) (k := k) hg hl
    have hl0 := hl2 _ hn2; rw [hmod] at hl0
    apply structure_i g hg (M2 g)
    unfold M2
    rw [rs_MY_even hg heven _ hn, hmod, hdiv]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨s1, -, sp, -, -⟩ := fam9_facts hg hd1 hd k'
    have := oddmul_par heven hg (k' + 1)
    rintro (⟨-, h | h⟩ | ⟨⟨u, v, hlp⟩, -⟩)
    · exact h sp
    · rw [s1] at h; omega
    · have := A1_of_lp hlp; rw [hmod] at this; exact hA1 this
  · intro d k l hd1 hd hk hl hla hA1 hA0 hpar
    obtain ⟨hn, hn2⟩ := hcopn _ hla
    obtain ⟨hmod, hdiv⟩ := fam0_dm (d := d) (k := k) hg hl
    have hl0 := hl2 _ hn2; rw [hmod] at hl0
    apply structure_i g hg (M2 g)
    unfold M2
    rw [rs_MY_even hg heven _ hn, hmod, hdiv]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, s1, -, sp, -⟩ := fam0_facts hg hd1 hd k'
    have := oddmul_par heven hg (k' + 1)
    rintro (⟨⟨u, v, hlp⟩, -⟩ | ⟨-, h | h⟩)
    · have := A0_of_lp hlp; rw [hmod] at this; exact hA0 this
    · exact h sp
    · rw [s1] at h; omega
  · intro n hn8 hla hsol
    obtain ⟨hn, hn2⟩ := hcopn _ hla
    have hl0 := hl2 _ hn2
    have hrs : ¬ RuleSolvable g (M2 g) n := fun h => by
      have := structure_ii g hg (M2 g) n (by simpa [M2, MY] using hn8) h
      rw [hsol] at this; exact Set.not_nonempty_empty this
    unfold M2 at hrs
    rw [rs_MY_even hg heven _ hn] at hrs
    have hh : g ≤ n / g := by
      have := h_ge_of_ge (r := 1) hg (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn8)
      simpa using this
    have hn0 : n % g < g := Nat.mod_lt _ (by omega)
    have hndec : n = n % g + g * (n / g) := (Nat.mod_add_div n g).symm
    push Not at hrs
    obtain ⟨hA, hB⟩ := hrs
    rcases A_of_locAdm hg hla with hA0 | hA1
    · by_cases hA1 : A1 g (n % g)
      · exact absurd ⟨(hA (lp_of_A0 hA0)).1, (hB (lp_of_A1 hA1 (by omega))).1⟩
          (not_both_special hg hh)
      · obtain ⟨hs, hpar⟩ := hA (lp_of_A0 hA0)
        rcases structure_iii_cover hg hh with ⟨a, -⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
        · exact absurd hs a
        · rw [h9, (fam9_facts hg hd1 hd k).1] at hpar
          have := oddmul_par heven hg (k + 1)
          refine ⟨d, k + 1, hd1, hd, by omega, Or.inl ⟨?_, hA0, hA1, by omega⟩⟩
          rw [hndec, h9]; simp [fam9]
        · rw [h0'] at hs; exact absurd hs (fam0_facts hg hd1 hd k).2.2.1
    · by_cases hA0 : A0 g (n % g)
      · exact absurd ⟨(hA (lp_of_A0 hA0)).1, (hB (lp_of_A1 hA1 (by omega))).1⟩
          (not_both_special hg hh)
      · obtain ⟨hs, hpar⟩ := hB (lp_of_A1 hA1 (by omega))
        rcases structure_iii_cover hg hh with ⟨-, a⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
        · exact absurd hs a
        · rw [h9] at hs; exact absurd hs (fam9_facts hg hd1 hd k).2.2.2.1
        · obtain ⟨-, s1, -, -, -⟩ := fam0_facts hg hd1 hd k
          rw [h0', s1] at hpar
          have := oddmul_par heven hg (k + 1)
          refine ⟨d, k + 1, hd1, hd, by omega, Or.inr ⟨?_, hA1, hA0, by omega⟩⟩
          rw [hndec, h0']; simp [fam0]

/-- **Theorem `thm:closed`(c), `g ≡ 3 (mod 4)`.**

Paper: D9 §2, Theorem \ref{thm:closed}(c) (label thm:closed), the case `g ≡ 3 (mod 4)`.  As for
even `g`, with the conditions on `d + k` replaced by: `(n_0 + d)/2 + k` even for
`[d (g-1)^k n_0]`, and `(n_0 + g + d - 1)/2 + k` even for `[d 0^k n_0]`; and every other locally
admissible `n ≥ g^8` has `Sol(n) ≠ ∅`. -/
theorem closed_c_odd3 (g : ℕ) (hg : 3 ≤ g) (h3 : g % 4 = 3) :
    (∀ d k l, 1 ≤ d → d ≤ g - 1 → 1 ≤ k → l < g → LocAdm g (M2 g) (fam9 g 1 d k l) →
      A0 g l → ¬ A1 g l → ((l + d) / 2 + k) % 2 = 0 → Sol g (M2 g) (fam9 g 1 d k l) = ∅) ∧
    (∀ d k l, 1 ≤ d → d ≤ g - 1 → 1 ≤ k → l < g → LocAdm g (M2 g) (fam0 g 1 d k l) →
      A1 g l → ¬ A0 g l → ((l + g + d - 1) / 2 + k) % 2 = 0 →
      Sol g (M2 g) (fam0 g 1 d k l) = ∅) ∧
    (∀ n, g ^ 8 ≤ n → LocAdm g (M2 g) n → Sol g (M2 g) n = ∅ →
      ∃ d k, 1 ≤ d ∧ d ≤ g - 1 ∧ 1 ≤ k ∧
        ((n = fam9 g 1 d k (n % g) ∧ A0 g (n % g) ∧ ¬ A1 g (n % g) ∧
            ((n % g + d) / 2 + k) % 2 = 0) ∨
         (n = fam0 g 1 d k (n % g) ∧ A1 g (n % g) ∧ ¬ A0 g (n % g) ∧
            ((n % g + g + d - 1) / 2 + k) % 2 = 0))) := by
  have hodd : g % 2 = 1 := by omega
  have hg2 : 2 ≤ g := by omega
  have hloc : ∀ n, LocAdm g (M2 g) n → n % 2 = 0 ∧ Nat.Coprime (n / 2) ((g - 1) / 2) :=
    fun n h => (closed_b_locAdm_odd g hg hodd n).1 ((closed_c_locAdm g hg2 n).1 h).1
  refine ⟨?_, ?_, ?_⟩
  · intro d k l hd1 hd hk hl hla hA0 hA1 hpar
    obtain ⟨hn2, hcop⟩ := hloc _ hla
    obtain ⟨hmod, hdiv⟩ := fam9_dm (d := d) (k := k) hg2 hl
    apply structure_i g hg2 (M2 g)
    unfold M2
    rw [rs_MY_odd3 hg h3 _ hn2 hcop, hmod, hdiv]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨s1, -, sp, -, -⟩ := fam9_facts hg2 hd1 hd k'
    obtain ⟨hKe, hKp⟩ := kH_par h3 (k' + 1)
    rintro (⟨⟨u, v, hlp⟩, h | h⟩ | ⟨⟨u, v, hlp⟩, -⟩)
    · exact h sp
    · have hN := (N_facts hg hodd hlp 0).1
      simp only [mul_zero, add_zero, zero_mul, Nat.sub_zero] at hN
      rw [hmod, hdiv, s1] at hN
      rw [s1] at h
      omega
    · have := A1_of_lp hlp; rw [hmod] at this; exact hA1 this
  · intro d k l hd1 hd hk hl hla hA1 hA0 hpar
    obtain ⟨hn2, hcop⟩ := hloc _ hla
    obtain ⟨hmod, hdiv⟩ := fam0_dm (d := d) (k := k) hg2 hl
    apply structure_i g hg2 (M2 g)
    unfold M2
    rw [rs_MY_odd3 hg h3 _ hn2 hcop, hmod, hdiv]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨-, s1, -, sp, -⟩ := fam0_facts hg2 hd1 hd k'
    obtain ⟨hKe, hKp⟩ := kH_par h3 (k' + 1)
    rintro (⟨⟨u, v, hlp⟩, -⟩ | ⟨⟨u, v, hlp⟩, h | h⟩)
    · have := A0_of_lp hlp; rw [hmod] at this; exact hA0 this
    · exact h sp
    · have hN := (N_facts hg hodd hlp 0).1
      simp only [mul_zero, add_zero, one_mul] at hN
      rw [hmod, hdiv, s1] at hN
      rw [s1] at h
      omega
  · intro n hn8 hla hsol
    obtain ⟨hn2, hcop⟩ := hloc _ hla
    have hrs : ¬ RuleSolvable g (M2 g) n := fun h => by
      have := structure_ii g hg2 (M2 g) n (by simpa [M2, MY] using hn8) h
      rw [hsol] at this; exact Set.not_nonempty_empty this
    unfold M2 at hrs
    rw [rs_MY_odd3 hg h3 _ hn2 hcop] at hrs
    have hh : g ≤ n / g := by
      have := h_ge_of_ge (r := 1) hg2 (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn8)
      simpa using this
    have hn0 : n % g < g := Nat.mod_lt _ (by omega)
    have hndec : n = n % g + g * (n / g) := (Nat.mod_add_div n g).symm
    push Not at hrs
    obtain ⟨hA, hB⟩ := hrs
    rcases A_of_locAdm hg2 hla with hA0 | hA1
    · by_cases hA1 : A1 g (n % g)
      · exact absurd ⟨(hA (lp_of_A0 hA0)).1, (hB (lp_of_A1 hA1 (by omega))).1⟩
          (not_both_special hg2 hh)
      · obtain ⟨u, v, hlp⟩ := lp_of_A0 hA0
        obtain ⟨hs, hpar⟩ := hA ⟨u, v, hlp⟩
        have hN := (N_facts hg hodd hlp 0).1
        simp only [mul_zero, add_zero, zero_mul, Nat.sub_zero] at hN
        rcases structure_iii_cover hg2 hh with ⟨a, -⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
        · exact absurd hs a
        · rw [h9, (fam9_facts hg2 hd1 hd k).1] at hpar hN
          obtain ⟨hKe, hKp⟩ := kH_par h3 (k + 1)
          refine ⟨d, k + 1, hd1, hd, by omega, Or.inl ⟨?_, hA0, hA1, by omega⟩⟩
          rw [hndec, h9]; simp [fam9]
        · rw [h0'] at hs; exact absurd hs (fam0_facts hg2 hd1 hd k).2.2.1
    · by_cases hA0 : A0 g (n % g)
      · exact absurd ⟨(hA (lp_of_A0 hA0)).1, (hB (lp_of_A1 hA1 (by omega))).1⟩
          (not_both_special hg2 hh)
      · obtain ⟨u, v, hlp⟩ := lp_of_A1 hA1 (by omega)
        obtain ⟨hs, hpar⟩ := hB ⟨u, v, hlp⟩
        have hN := (N_facts hg hodd hlp 0).1
        simp only [mul_zero, add_zero, one_mul] at hN
        rcases structure_iii_cover hg2 hh with ⟨-, a⟩ | ⟨d, k, hd1, hd, h9 | h0'⟩
        · exact absurd hs a
        · rw [h9] at hs; exact absurd hs (fam9_facts hg2 hd1 hd k).2.2.2.1
        · obtain ⟨-, s1, -, -, -⟩ := fam0_facts hg2 hd1 hd k
          rw [h0', s1] at hpar hN
          obtain ⟨hKe, hKp⟩ := kH_par h3 (k + 1)
          refine ⟨d, k + 1, hd1, hd, by omega, Or.inr ⟨?_, hA1, hA0, by omega⟩⟩
          rw [hndec, h0']; simp [fam0]

/-- **Theorem `thm:closed`(c), `g ≡ 1 (mod 4)`.**

Paper: D9 §2, Theorem \ref{thm:closed}(c) (label thm:closed), the case `g ≡ 1 (mod 4)`: "there
are no such `n`", and every locally admissible `n ≥ g^8` has `Sol(n) ≠ ∅` for `M_2`. -/
theorem closed_c_odd1 (g : ℕ) (hg : 3 ≤ g) (h1 : g % 4 = 1) :
    ∀ n, g ^ 8 ≤ n → LocAdm g (M2 g) n → (Sol g (M2 g) n).Nonempty := by
  have hodd : g % 2 = 1 := by omega
  have hg2 : 2 ≤ g := by omega
  intro n hn8 hla
  obtain ⟨hn2, hcop⟩ := (closed_b_locAdm_odd g hg hodd n).1 ((closed_c_locAdm g hg2 n).1 hla).1
  apply structure_ii g hg2 (M2 g) n (by simpa [M2, MY] using hn8)
  have hh : g ≤ n / g := by
    have := h_ge_of_ge (r := 1) hg2 (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn8)
    simpa using this
  unfold M2
  rw [rs_MY_odd1 hg h1 _ hn2 hcop]
  rcases A_of_locAdm hg2 hla with hA | hA
  · obtain ⟨u, v, hl⟩ := lp_of_A0 hA; exact ⟨u, v, 0, hl⟩
  · obtain ⟨u, v, hl⟩ := lp_of_A1 hA (by omega); exact ⟨u, v, 1, hl⟩

/-! ## Proposition `prop:dichotomy`: counting the pairs with a fixed carry sequence -/

/-- `t_i = m_i + g ε_{i+1} - ε_i` (in `ℕ`; valid sequences make it non-negative). -/
def tN (g m e e' : ℕ) : ℕ := m + g * e' - e

/-- The least digit `x_i` with `x_i + y_i = t_i`, `0 ≤ x_i, y_i ≤ g-1`. -/
def loN (g t : ℕ) : ℕ := t - (g - 1)

/-- `w_i = min(t_i, 2g-2-t_i)`. -/
def wN (g t : ℕ) : ℕ := min t (2 * g - 2 - t)

/-- The pairs `(x, y)` with `x + y + ε_0 = ofDigits ds`, carry sequence `ε`, written as
`x_i = lo_i + j_i` with `0 ≤ j_i ≤ w_i`, and `∑ j_i = J` (the bijection with tuples `(j_i)` in the
proof of `prop:dichotomy`). -/
def RP (g : ℕ) : List ℕ → List ℕ → ℕ → Finset (ℕ × ℕ)
  | [], _, J => if J = 0 then {(0, 0)} else ∅
  | m :: ds, e :: e' :: es, J =>
      (Finset.range (wN g (tN g m e e') + 1)).biUnion fun j =>
        if j ≤ J then (RP g ds (e' :: es) (J - j)).image
          (fun p => (loN g (tN g m e e') + j + g * p.1,
                     tN g m e e' - loN g (tN g m e e') - j + g * p.2)) else ∅
  | _ :: _, _, _ => ∅

/-- `ϖ(ε) = ∑ w_i` (in `ℕ`). -/
def WN (g : ℕ) : List ℕ → List ℕ → ℕ
  | m :: ds, e :: e' :: es => wN g (tN g m e e') + WN g ds (e' :: es)
  | _, _ => 0

theorem valid_nil {g c : ℕ} {es : List ℕ} (hv : validAux g [] (c :: es)) : c = 0 ∧ es = [] := by
  rcases es with _ | ⟨e, es⟩
  · exact ⟨hv, rfl⟩
  · simp [validAux] at hv

theorem t_facts {g m c e : ℕ} (hg : 2 ≤ g) (hm : m < g) (hc : c ≤ 1) (he : e ≤ 1)
    (h1 : ¬(c = 0 ∧ e = 1 ∧ m = g - 1)) (h2 : ¬(c = 1 ∧ e = 0 ∧ m = 0)) :
    c ≤ m + g * e ∧ tN g m c e ≤ 2 * g - 2 ∧
    loN g (tN g m c e) + wN g (tN g m c e) ≤ g - 1 ∧
    loN g (tN g m c e) + wN g (tN g m c e) ≤ tN g m c e ∧
    tN g m c e - loN g (tN g m c e) ≤ g - 1 ∧
    2 * loN g (tN g m c e) + wN g (tN g m c e) = tN g m c e ∧ wN g (tN g m c e) ≤ g - 1 := by
  unfold tN loN wN
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h | h <;> subst h <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h' | h' <;> subst h' <;> omega

theorem WN_eq {g : ℕ} (hg : 2 ≤ g) : ∀ (ds : List ℕ) (c : ℕ) (es : List ℕ),
    validAux g ds (c :: es) → (∀ m ∈ ds, m < g) →
    (WN g ds (c :: es) : ℤ) = ((tList g ds (c :: es)).map (wOf g)).sum := by
  intro ds
  induction ds with
  | nil => intro c es hv _; obtain ⟨rfl, rfl⟩ := valid_nil hv; simp [WN, tList]
  | cons m ds ih =>
    intro c es hv hdig
    rcases es with _ | ⟨e, es⟩
    · simp [validAux] at hv
    obtain ⟨hc, he, h1, h2, hv'⟩ := hv
    have hm := hdig m (List.mem_cons_self ..)
    obtain ⟨hle, ht, -⟩ := t_facts hg hm hc he h1 h2
    simp only [WN, tList, List.map_cons, List.sum_cons]
    rw [← ih e es hv' (fun x hx => hdig x (List.mem_cons_of_mem _ hx))]
    have htZ : ((tN g m c e : ℕ) : ℤ) = (m : ℤ) - c + g * e := by
      simp only [tN]; push_cast [Nat.cast_sub hle]; ring
    rw [← htZ]
    have hw : (wN g (tN g m c e) : ℤ) = wOf g (tN g m c e : ℤ) := by
      generalize tN g m c e = t at ht ⊢
      unfold wN wOf; omega
    push_cast; rw [hw]

theorem RP_sem {g : ℕ} (hg : 2 ≤ g) : ∀ (ds : List ℕ) (c : ℕ) (es : List ℕ) (J : ℕ)
    (p : ℕ × ℕ), validAux g ds (c :: es) → (∀ m ∈ ds, m < g) → p ∈ RP g ds (c :: es) J →
    p.1 + p.2 + c = Nat.ofDigits g ds ∧
    (sg g p.1 : ℤ) + sg g p.2 = (tList g ds (c :: es)).sum ∧
    (sg g p.1 : ℤ) - sg g p.2 = 2 * (J : ℤ) - WN g ds (c :: es) := by
  intro ds
  induction ds with
  | nil =>
    intro c es J p hv _ hp
    obtain ⟨rfl, rfl⟩ := valid_nil hv
    simp only [RP] at hp
    split_ifs at hp with hJ
    · rw [Finset.mem_singleton] at hp; subst hp hJ; simp [WN, tList, sg_zero]
    · simp at hp
  | cons m ds ih =>
    intro c es J p hv hdig hp
    rcases es with _ | ⟨e, es⟩
    · simp [validAux] at hv
    obtain ⟨hc, he, h1, h2, hv'⟩ := hv
    have hm := hdig m (List.mem_cons_self ..)
    have hdig' : ∀ x ∈ ds, x < g := fun x hx => hdig x (List.mem_cons_of_mem _ hx)
    obtain ⟨hle, ht, hlw, hlt, htl, h2lw, hw⟩ := t_facts hg hm hc he h1 h2
    simp only [RP, Finset.mem_biUnion, Finset.mem_range] at hp
    obtain ⟨j, hj, hp⟩ := hp
    split_ifs at hp with hjJ
    · rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨i1, i2, i3⟩ := ih e es (J - j) q hv' hdig' hq
      set t := tN g m c e
      set lo := loN g t
      have hx0 : lo + j < g := by omega
      have hy0 : t - lo - j < g := by omega
      simp only
      rw [sg_step hg hx0, sg_step hg hy0, Nat.ofDigits_cons]
      simp only [WN, tList, List.sum_cons]
      have htZ : (t : ℤ) = (m : ℤ) - c + g * e := by
        simp only [t, tN]; push_cast [Nat.cast_sub hle]; ring
      refine ⟨?_, ?_, ?_⟩
      · have : t + c = m + g * e := by simp only [t, tN]; omega
        have e1 : lo + j + g * q.1 + (t - lo - j + g * q.2) + c = (t + c) + g * (q.1 + q.2) := by
          rw [mul_add]; omega
        rw [e1, this, ← i1]; ring
      · have hc1 : ((t - lo - j : ℕ) : ℤ) = t - lo - j := by omega
        rw [← htZ]; push_cast; rw [hc1]; linear_combination i2
      · have hc1 : ((t - lo - j : ℕ) : ℤ) = t - lo - j := by omega
        have hc2 : ((J - j : ℕ) : ℤ) = J - j := by omega
        rw [hc2] at i3
        push_cast; rw [hc1]
        have : (2 * lo + wN g t : ℤ) = t := by exact_mod_cast h2lw
        linear_combination i3 + this
    · simp at hp

theorem pow_div_mono {G a b : ℕ} (h : a ≤ b) : 2 ^ (a / G) ≤ 2 ^ (b / G) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right h)

/-- The greedy count of `prop:dichotomy`: for `J ≤ ϖ(ε)`, at least `2^{⌊min(J, ϖ-J)/(g-1)⌋}`
pairs with carry sequence `ε` have `∑ j_i = J`. -/
theorem RP_card {g : ℕ} (hg : 2 ≤ g) : ∀ (ds : List ℕ) (c : ℕ) (es : List ℕ),
    validAux g ds (c :: es) → (∀ m ∈ ds, m < g) → ∀ J, J ≤ WN g ds (c :: es) →
    2 ^ (min J (WN g ds (c :: es) - J) / (g - 1)) ≤ (RP g ds (c :: es) J).card := by
  have hG : 0 < g - 1 := by omega
  intro ds
  induction ds with
  | nil =>
    intro c es hv _ J hJ
    obtain ⟨rfl, rfl⟩ := valid_nil hv
    simp only [WN] at hJ
    have : J = 0 := by omega
    subst this
    simp [RP, WN]
  | cons m ds ih =>
    intro c es hv hdig J hJ
    rcases es with _ | ⟨e, es⟩
    · simp [validAux] at hv
    obtain ⟨hc, he, h1, h2, hv'⟩ := hv
    have hm := hdig m (List.mem_cons_self ..)
    have hdig' : ∀ x ∈ ds, x < g := fun x hx => hdig x (List.mem_cons_of_mem _ hx)
    obtain ⟨hle, ht, hlw, hlt, htl, h2lw, hw⟩ := t_facts hg hm hc he h1 h2
    have ih' := ih e es hv' hdig'
    simp only [WN] at hJ ⊢
    set t := tN g m c e with htdef
    set lo := loN g t with hlodef
    set w := wN g t with hwdef
    set R := WN g ds (e :: es)
    set f : ℕ → ℕ × ℕ → ℕ × ℕ := fun j p => (lo + j + g * p.1, t - lo - j + g * p.2) with hf
    have hsub : ∀ j, j ≤ w → j ≤ J →
        (RP g ds (e :: es) (J - j)).image (f j) ⊆ RP g (m :: ds) (c :: e :: es) J := by
      intro j hjw hjJ x hx
      simp only [RP, Finset.mem_biUnion, Finset.mem_range]
      refine ⟨j, ?_, ?_⟩
      · rw [← htdef]; omega
      · simp only [hjJ, ↓reduceIte]; exact hx
    have hinj : ∀ j, Function.Injective (f j) := by
      intro j p q hpq
      simp only [hf, Prod.mk.injEq] at hpq
      have e1 : g * p.1 = g * q.1 := by omega
      have e2 : g * p.2 = g * q.2 := by omega
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left (show 0 < g by omega) e1)
        (Nat.eq_of_mul_eq_mul_left (show 0 < g by omega) e2)
    have hcard : ∀ j, j ≤ w → j ≤ J →
        (RP g ds (e :: es) (J - j)).card ≤ (RP g (m :: ds) (c :: e :: es) J).card := by
      intro j hjw hjJ
      rw [← Finset.card_image_of_injective _ (hinj j)]
      exact Finset.card_le_card (hsub j hjw hjJ)
    by_cases hA : 1 ≤ w ∧ w ≤ min J (w + R - J)
    · -- two disjoint pieces, `j = 0` and `j = w`
      have hdisj : Disjoint ((RP g ds (e :: es) (J - 0)).image (f 0))
          ((RP g ds (e :: es) (J - w)).image (f w)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨p, -, rfl⟩ := hx1
        obtain ⟨q, -, hq⟩ := hx2
        simp only [hf, Prod.mk.injEq] at hq
        have := congrArg (· % g) hq.1
        simp only [Nat.add_mul_mod_self_left] at this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      have hU := Finset.card_le_card (Finset.union_subset (hsub 0 (by omega) (by omega))
        (hsub w le_rfl (by omega)))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (hinj 0),
        Finset.card_image_of_injective _ (hinj w)] at hU
      have i0 := ih' (J - 0) (by omega)
      have iw := ih' (J - w) (by omega)
      set mm := min J (w + R - J)
      have b0 : 2 ^ ((mm - w) / (g - 1)) ≤ 2 ^ (min (J - 0) (R - (J - 0)) / (g - 1)) :=
        pow_div_mono (by omega)
      have bw : 2 ^ ((mm - w) / (g - 1)) ≤ 2 ^ (min (J - w) (R - (J - w)) / (g - 1)) :=
        pow_div_mono (by omega)
      have hstep : mm / (g - 1) ≤ (mm - w) / (g - 1) + 1 := by
        rw [← Nat.add_div_right _ hG]; exact Nat.div_le_div_right (by omega)
      calc 2 ^ (mm / (g - 1)) ≤ 2 ^ ((mm - w) / (g - 1) + 1) :=
            Nat.pow_le_pow_right (by norm_num) hstep
        _ = 2 ^ ((mm - w) / (g - 1)) + 2 ^ ((mm - w) / (g - 1)) := by ring
        _ ≤ _ := by omega
    · rcases Nat.eq_zero_or_pos w with hw0 | hw0
      · have := ih' J (by omega)
        have h2 := hcard 0 (by omega) (by omega)
        rw [Nat.sub_zero] at h2
        calc 2 ^ (min J (w + R - J) / (g - 1)) = 2 ^ (min J (R - J) / (g - 1)) := by
              rw [hw0, zero_add]
          _ ≤ _ := le_trans this h2
      · have hlt' : min J (w + R - J) < g - 1 := by omega
        rw [Nat.div_eq_of_lt hlt', pow_zero]
        have h2 := hcard (J - min J R) (by omega) (by omega)
        have := ih' (J - (J - min J R)) (by omega)
        exact le_trans (Nat.one_le_two_pow) (le_trans this h2)

/-- **Proposition `prop:dichotomy`.**

Paper: D9 §2, Proposition \ref{prop:dichotomy} (label prop:dichotomy).  For all admissibility
data and every `n ≥ g^{5r+5}`: if `Sol(n) ≠ ∅`, then `Sol(n)` contains a finite set `S` with
`2^{k-12} ≤ |S|^8`, where `k = k(h-1) = ⌊log_g(h-1)⌋`, `h = ⌊n/g^r⌋`.  For `k ≥ 12` this is the
paper's `|Sol(n)| ≥ 2^{(k-12)/8}` raised to the 8th power (`Sol(n)` is finite, as `x + y = n`);
for `k < 12` it says `|S| ≥ 1`.  Not formalized: the closing estimates
`k ≥ log_g n - r - 2` and `|Sol(n)| ≥ c(g,r) n^{log 2/(8 log g)}`. -/
theorem dichotomy (g : ℕ) (hg : 2 ≤ g) (A : AdmData) (n : ℕ) (hn : g ^ (5 * A.r + 5) ≤ n)
    (hsol : (Sol g A n).Nonempty) :
    ∃ S : Finset (ℕ × ℕ), (↑S : Set (ℕ × ℕ)) ⊆ Sol g A n ∧
      2 ^ (Nat.log g (n / g ^ A.r - 1) - 12) ≤ S.card ^ 8 := by
  obtain ⟨u, v, e, π, hX, hY, hu, hv, he, heh, huv, hπ, hT, hR, ε0, hv0, hc0, -⟩ :=
    (criterion_varpi g hg A n).1 hsol
  set r := A.r with hr
  set M := n / g ^ r - e with hMdef
  have hgr : 0 < g ^ r := pow_pos (by omega) _
  have hh : g ^ (4 * r + 5) ≤ n / g ^ r := by
    rw [Nat.le_div_iff_mul_le hgr, ← pow_add]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn
  have hM : g ^ (4 * r + 4) ≤ M := by
    have : g ^ (4 * r + 5) = g * g ^ (4 * r + 4) := by rw [pow_succ']
    have h2 : 2 * g ^ (4 * r + 4) ≤ g * g ^ (4 * r + 4) := Nat.mul_le_mul_right _ hg
    have h1 : 1 ≤ g ^ (4 * r + 4) := Nat.one_le_pow _ _ (by omega)
    omega
  have hM1 : 1 ≤ M := le_trans (Nat.one_le_pow _ _ (by omega)) hM
  set K := Nat.log g M with hKdef
  have hk0K : Nat.log g (n / g ^ r - 1) ≤ K := Nat.log_mono_right (by omega)
  have hK : 4 * r + 4 ≤ K := Nat.le_log_of_pow_le (by omega) hM
  -- a valid `ε` of parity `π` with `2ϖ(ε) ≥ (g-1)(K-4)`
  have hε : ∃ ε, Valid g M ε ∧ cnum ε % 2 = π % 2 ∧
      ((g : ℤ) - 1) * ((K : ℤ) - 4) ≤ 2 * varpi g M ε := by
    by_cases hs : IsSpecial g M
    · refine ⟨ε0, hv0, hc0, ?_⟩
      rw [((flip_a hg hs).2 ε0 hv0).2]
      obtain ⟨d, K', hd1, hd, hK'⟩ := hs
      have hP : 1 ≤ g ^ K' := Nat.one_le_pow _ _ (by omega)
      have hlog : K = K' := by
        rw [hKdef, hK']
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · have : 2 * g ^ K' ≤ (d + 1) * g ^ K' := Nat.mul_le_mul_right _ (by omega)
          omega
        · have : (d + 1) * g ^ K' ≤ g * g ^ K' := Nat.mul_le_mul_right _ (by omega)
          rw [pow_succ']; omega
      rw [hK', sg_special hg hd1 hd K', ← hlog]
      have : ((K * (g - 1) : ℕ) : ℤ) = (K : ℤ) * ((g : ℤ) - 1) := by
        push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
      push_cast [this]
      nlinarith
    · obtain ⟨ε, hv, hc, hb⟩ := flip_c hg hM1 hs π hπ
      exact ⟨ε, hv, by omega, hb⟩
  obtain ⟨ε, ⟨hhead, hva⟩, hcε, hbig⟩ := hε
  rcases ε with _ | ⟨c0, es⟩
  · simp at hhead
  simp only [List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  set ds := Nat.digits g M with hds
  have hdig : ∀ m ∈ ds, m < g := fun m hm => Nat.digits_lt_base (by omega) hm
  set W := WN g ds (0 :: es) with hWdef
  have hW : (W : ℤ) = ((tList g ds (0 :: es)).map (wOf g)).sum := WN_eq hg ds 0 es hva hdig
  have hpar := (P_main hg M 0 es hva).2.2.2
  have hsum := tList_sum g ds 0 es hva
  change (((tList g ds (0 :: es)).map (wOf g)).sum - (tList g ds (0 :: es)).sum) % 2 = 0 at hpar
  change ((g : ℤ) - 1) * ((K : ℤ) - 4) ≤ 2 * ((tList g ds (0 :: es)).map (wOf g)).sum at hbig
  rw [← hW] at hpar hbig
  rw [hsum] at hpar
  have hcn : cnum (0 :: es) = es.sum := by simp [cnum]
  rw [hcn] at hcε
  obtain ⟨q, hq⟩ : ∃ q, es.sum = π + 2 * q := ⟨es.sum / 2, by omega⟩
  have hsM : (ds.sum : ℤ) = sg g M := rfl
  set δ : ℤ := (sg g u : ℤ) - sg g v with hδ
  have hsu := sg_le_of_lt_pow hg r u hu
  have hsv := sg_le_of_lt_pow hg r v hv
  have hδb : -((r * (g - 1) : ℕ) : ℤ) ≤ δ ∧ δ ≤ ((r * (g - 1) : ℕ) : ℤ) := by
    constructor <;> omega
  have hrg : ((r * (g - 1) : ℕ) : ℤ) = (r : ℤ) * ((g : ℤ) - 1) := by
    push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; ring
  rw [hrg] at hδb
  have hg1 : (0 : ℤ) ≤ (g : ℤ) - 1 := by omega
  have hKr : (4 * (r : ℤ)) ≤ (K : ℤ) - 4 := by omega
  have hmul := mul_le_mul_of_nonneg_left hKr hg1
  have e4 : ((g : ℤ) - 1) * (4 * (r : ℤ)) = 4 * ((r : ℤ) * ((g : ℤ) - 1)) := by ring
  have hWδ1 : 2 * δ ≤ W := by linarith [hδb.2]
  have hWδ2 : -(W : ℤ) ≤ 2 * δ := by linarith [hδb.1]
  -- parity of `ϖ - δ`
  have hqZ : ((g : ℤ) - 1) * (es.sum : ℤ) = ((g : ℤ) - 1) * π + 2 * (((g : ℤ) - 1) * q) := by
    rw [hq]; push_cast; ring
  rw [hqZ] at hpar
  have hWpar : ((W : ℤ) - δ) % 2 = 0 := by
    rw [hsM] at hpar; simp only [Nat.cast_zero, sub_zero] at hpar; omega
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ((W : ℤ) - δ) / 2 = J := Int.eq_ofNat_of_zero_le (by omega)
  have hJ2 : 2 * (J : ℤ) = W - δ := by omega
  have hJW : J ≤ W := by omega
  have hmin : W ≤ 4 * min J (W - J) := by omega
  -- the count
  have hc := RP_card hg ds 0 es hva hdig J hJW
  set mn := min J (W - J)
  set a := mn / (g - 1)
  have hka : Nat.log g (n / g ^ r - 1) - 12 ≤ 8 * a := by
    have hdm : (g - 1) * a + mn % (g - 1) = mn := Nat.div_add_mod mn (g - 1)
    have hrr := Nat.mod_lt mn (show 0 < g - 1 by omega)
    have h8 : (g - 1) * K ≤ 8 * mn + 4 * (g - 1) := by
      have : ((g : ℤ) - 1) * ((K : ℤ) - 4) ≤ 8 * (mn : ℤ) := by
        have : (2 * W : ℤ) ≤ 8 * mn := by exact_mod_cast (by omega : 2 * W ≤ 8 * mn)
        linarith
      have h' : (((g - 1) * K : ℕ) : ℤ) ≤ ((8 * mn + 4 * (g - 1) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (show 1 ≤ g by omega)]; linarith
      exact_mod_cast h'
    have hlt : (g - 1) * K < (g - 1) * (8 * a + 12) := by
      have e1 : (g - 1) * (8 * a + 12) = 8 * ((g - 1) * a) + 12 * (g - 1) := by ring
      rw [e1]; omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega
  set F : ℕ × ℕ → ℕ × ℕ := fun p => (u + g ^ r * p.1, v + g ^ r * p.2) with hF
  have hFinj : Function.Injective F := by
    intro p p' hpp
    simp only [hF, Prod.mk.injEq] at hpp
    have e1 : g ^ r * p.1 = g ^ r * p'.1 := by omega
    have e2 : g ^ r * p.2 = g ^ r * p'.2 := by omega
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hgr e1) (Nat.eq_of_mul_eq_mul_left hgr e2)
  refine ⟨(RP g ds (0 :: es) J).image F, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image, Set.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨i1, i2, i3⟩ := RP_sem hg ds 0 es J p hva hdig hp
    rw [Nat.add_zero, hds, Nat.ofDigits_digits] at i1
    rw [hsum, hsM, hqZ] at i2
    simp only [Nat.cast_zero, sub_zero] at i2
    obtain ⟨T2, hT2⟩ : (2 : ℤ) ∣ (sg g M : ℤ) + ((g : ℤ) - 1) * π - δ := Int.dvd_of_emod_eq_zero hT
    have hsp1 : (sg g p.1 : ℤ) = T2 + ((g : ℤ) - 1) * q := by omega
    have hsp12 : (sg g p.1 : ℤ) - sg g p.2 = -δ := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show u + g ^ r * p.1 + (v + g ^ r * p.2) = n
      have h1 : g ^ r * p.1 + g ^ r * p.2 = g ^ r * M := by rw [← mul_add]; congr 1
      have h2 : g ^ r * M + e * g ^ r = g ^ r * (n / g ^ r) := by
        rw [mul_comm e, ← mul_add]; congr 1; omega
      have h3 := Nat.mod_add_div n (g ^ r)
      omega
    · show sg g (u + g ^ r * p.1) = sg g (v + g ^ r * p.2)
      rw [sg_split hg r u p.1 hu, sg_split hg r v p.2 hv]; omega
    · show (u + g ^ r * p.1) % g ^ r ∈ A.X
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]; exact hX
    · show (v + g ^ r * p.2) % g ^ r ∈ A.Y
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]; exact hY
    · show (sg g (u + g ^ r * p.1) : ℤ) % ((g : ℤ) - 1) ∈ A.R
      rw [sg_split hg r u p.1 hu]
      have hR' := hR
      rw [show (sg g (n / g ^ A.r - e) : ℤ) + ((g : ℤ) - 1) * π - ((sg g u : ℤ) - sg g v)
        = 2 * T2 from hT2, Int.mul_ediv_cancel_left _ (by norm_num)] at hR'
      have : ((sg g u + sg g p.1 : ℕ) : ℤ) = ((sg g u : ℤ) + T2) + ((g : ℤ) - 1) * q := by
        push_cast; rw [hsp1]; ring
      rw [this, Int.add_mul_emod_self_left]
      exact hR'
  · rw [Finset.card_image_of_injective _ hFinj]
    calc 2 ^ (Nat.log g (n / g ^ r - 1) - 12) ≤ 2 ^ (8 * a) :=
          Nat.pow_le_pow_right (by norm_num) hka
      _ = (2 ^ a) ^ 8 := by ring
      _ ≤ _ := Nat.pow_le_pow_left hc 8

end D9Finish
end DigitSums

#print axioms DigitSums.D9Finish.locAdm_MY
#print axioms DigitSums.D9Finish.sum_two_units
#print axioms DigitSums.D9Finish.units_cond
#print axioms DigitSums.D9Finish.piCond_MY_odd
#print axioms DigitSums.D9Finish.rs_MY_even
#print axioms DigitSums.D9Finish.rs_MY_odd3
#print axioms DigitSums.D9Finish.rs_MY_odd1
#print axioms DigitSums.D9Finish.closed_b_locAdm_odd
#print axioms DigitSums.D9Finish.closed_b_odd3
#print axioms DigitSums.D9Finish.closed_b_odd1
#print axioms DigitSums.D9Finish.closed_c_locAdm
#print axioms DigitSums.D9Finish.closed_c_even
#print axioms DigitSums.D9Finish.closed_c_odd3
#print axioms DigitSums.D9Finish.closed_c_odd1
#print axioms DigitSums.D9Finish.RP_sem
#print axioms DigitSums.D9Finish.RP_card
#print axioms DigitSums.D9Finish.dichotomy
