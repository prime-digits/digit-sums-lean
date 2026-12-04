import DigitSums.D9Finish4
import DigitSums.KAPMarkov

/-!
# D9: the Mirror Principle's second sentence for the k-step Fibonacci system, and the
# algebraic 5-digit pairings of Section `sec:basegR` (work package A3)

Paper: `papers/D9-carries/carries_every_base.tex`.

* `mirror_max_kbonacci`: Corollary `cor:e26-mirror`, second sentence ("the largest of the
  numbers `N(n;D)` is `N(n;0)` or `N(n;1)`"), for the `k`-step Fibonacci system.
* The 5-digit carry-isolation pairing of Lemma `lem:bgr-pairing` (i), (ii) and of
  Lemma `lem:bgr-pairing-nonflat`, for every base `g ≥ 3`, every block `N_I < g^5`, both
  `k ∈ {1,2}`, and all incoming carries `c_ε ≤ 3` and borrows `d_ε ≤ 4`.

Conventions.  `ε ∈ {0,1}^k` is encoded as a subset of `Fin k` (the set of `i` with `ε_i = 1`),
so `|ε|` is its cardinality and `σ_ε = (-1)^{|ε|+k}`.  `s5 g x` is the sum of the five lowest
base-`g` digits of `x`, the paper's `s_5`.  For integers `/` is Euclidean division, which for
the positive divisor `g^5` is the floor `⌊·/g^5⌋` of the paper, and `%` the matching residue.
-/

namespace DigitSums
namespace D9Finish5

open DigitSums.D9 DigitSums.D9Finish2 DigitSums.D9Finish3 Finset

/-! ## 1. Corollary `cor:e26-mirror`, second sentence, `k`-step Fibonacci system -/

/-- **Corollary `cor:e26-mirror`, second sentence, `k`-step Fibonacci system.**

Paper: D9 §3, Corollary \ref{cor:e26-mirror} (label cor:e26-mirror): "The largest of the numbers
`N(n;D)` is `N(n;0)` or `N(n;1)`", for `w` the number of terms in the `k`-step Fibonacci
representation and `N(n;D) = #{0 ≤ a ≤ n : w(a) - w(n-a) = D}`.  Full, for every `k ≥ 2`, every
`n` and every `D` (from the Balance Law `D9Finish3.balance_kbonacci`). -/
theorem mirror_max_kbonacci {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (D : ℤ) :
    ((range (n + 1)).filter (fun a => (wk k a : ℤ) - wk k (n - a) = D)).card ≤
      max ((range (n + 1)).filter (fun a => (wk k a : ℤ) - wk k (n - a) = 0)).card
          ((range (n + 1)).filter (fun a => (wk k a : ℤ) - wk k (n - a) = 1)).card := by
  have hP := balance_kbonacci hk n
  rcases Int.emod_two_eq_zero_or_one D with h | h
  · exact le_max_of_le_left (hP.le_of_abs (by simp) (by omega))
  · refine le_max_of_le_right (hP.le_of_abs ?_ (by omega))
    rw [abs_one]
    have := abs_nonneg D
    rcases abs_choice D with h' | h' <;> omega

/-- The same, stated through the paper's `N(n;D)` of the digit system (`NR` of `D9Finish2`
for the `k`-bonacci numbers and the family of all intervals of length `k`). -/
theorem mirror_max_kbonacci_NR {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (D : ℤ) :
    NR (kG k) (KIv k) n D ≤ max (NR (kG k) (KIv k) n 0) (NR (kG k) (KIv k) n 1) := by
  rw [NR_kbonacci hk, NR_kbonacci hk, NR_kbonacci hk]
  exact mirror_max_kbonacci hk n D

/-! ## 2. Digit sums of five-digit numbers -/

/-- `s_5(x)`: the sum of the five lowest base-`g` digits of `x`. -/
def s5 (g x : ℕ) : ℕ := ∑ r ∈ range 5, x / g ^ r % g

theorem divmod_digit {g a b : ℕ} (ha : a < g) : (a + g * b) / g = b ∧ (a + g * b) % g = a := by
  have hg : 0 < g := by omega
  constructor
  · rw [Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt ha, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem s5_digits {g a0 a1 a2 a3 a4 : ℕ} (h0 : a0 < g) (h1 : a1 < g) (h2 : a2 < g)
    (h3 : a3 < g) (h4 : a4 < g) :
    s5 g (a0 + g * (a1 + g * (a2 + g * (a3 + g * a4)))) = a0 + a1 + a2 + a3 + a4 := by
  have e : ∀ r x, x / g ^ (r + 1) = x / g / g ^ r := by
    intro r x; rw [pow_succ', Nat.div_div_eq_div_mul]
  have d0 := divmod_digit (b := a1 + g * (a2 + g * (a3 + g * a4))) h0
  have d1 := divmod_digit (b := a2 + g * (a3 + g * a4)) h1
  have d2 := divmod_digit (b := a3 + g * a4) h2
  have d3 := divmod_digit (b := a4) h3
  simp only [s5, sum_range_succ, sum_range_zero, pow_zero, Nat.div_one, e, d0.1, d1.1, d2.1,
    d3.1, d0.2, d1.2, d2.2, d3.2, Nat.mod_eq_of_lt h4]
  omega

theorem lt_mul_of_digit {g a b B : ℤ} (ha0 : 0 ≤ a) (ha : a < g) (hb : b < B) :
    a + g * b < g * B := by nlinarith

/-- `s_5` of an integer written as `lo + g² a₂ + g³ a₃ + g⁴ a₄` with `0 ≤ lo < g²` and
digits `0 ≤ a_i < g`. -/
theorem s5_int {g : ℕ} (hg : 2 ≤ g) {x lo a2 a3 a4 : ℤ} (hlo0 : 0 ≤ lo) (hlo : lo < (g : ℤ) ^ 2)
    (h20 : 0 ≤ a2) (h2 : a2 < g) (h30 : 0 ≤ a3) (h3 : a3 < g) (h40 : 0 ≤ a4) (h4 : a4 < g)
    (hx : x = lo + (g : ℤ) ^ 2 * a2 + (g : ℤ) ^ 3 * a3 + (g : ℤ) ^ 4 * a4) :
    (s5 g x.toNat : ℤ) = lo % g + lo / g + a2 + a3 + a4 := by
  lift lo to ℕ using hlo0
  lift a2 to ℕ using h20
  lift a3 to ℕ using h30
  lift a4 to ℕ using h40
  have hg0 : 0 < g := by omega
  have hlo' : lo < g * g := by exact_mod_cast (show (lo : ℤ) < g * g by nlinarith)
  have hq : lo / g < g := (Nat.div_lt_iff_lt_mul hg0).2 hlo'
  have hm : lo % g < g := Nat.mod_lt _ hg0
  have hxn : x.toNat = lo % g + g * (lo / g + g * (a2 + g * (a3 + g * a4))) := by
    have : x = ((lo % g + g * (lo / g + g * (a2 + g * (a3 + g * a4))) : ℕ) : ℤ) := by
      rw [hx]; push_cast
      have := Int.emod_add_mul_ediv (lo : ℤ) (g : ℤ)
      linear_combination -this
    rw [this, Int.toNat_natCast]
  rw [hxn, s5_digits hm hq (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4)]
  push_cast; ring


/-- A number written with a low part `0 ≤ lo < g²` and three digits lies in `[0, g^5)`. -/
theorem bound5 {g lo a2 a3 a4 : ℤ} (hg : 2 ≤ g) (hlo0 : 0 ≤ lo) (hlo : lo < g ^ 2)
    (h20 : 0 ≤ a2) (h2 : a2 < g) (h30 : 0 ≤ a3) (h3 : a3 < g) (h40 : 0 ≤ a4) (h4 : a4 < g) :
    0 ≤ lo + g ^ 2 * a2 + g ^ 3 * a3 + g ^ 4 * a4 ∧
      lo + g ^ 2 * a2 + g ^ 3 * a3 + g ^ 4 * a4 < g ^ 5 := by
  have hg0 : 0 < g := by omega
  have e : lo + g ^ 2 * a2 + g ^ 3 * a3 + g ^ 4 * a4 = lo + g ^ 2 * (a2 + g * (a3 + g * a4)) := by
    ring
  have b1 : a3 + g * a4 < g * g := lt_mul_of_digit h30 h3 h4
  have b2 : a2 + g * (a3 + g * a4) < g * (g * g) := lt_mul_of_digit h20 h2 b1
  have p1 : 0 ≤ a3 + g * a4 := by positivity
  have p2 : 0 ≤ a2 + g * (a3 + g * a4) := by positivity
  rw [e]
  constructor
  · positivity
  · have hg2 : 0 < g ^ 2 := by positivity
    have : lo + g ^ 2 * (a2 + g * (a3 + g * a4)) < g ^ 2 * (g * (g * g)) := by
      have h' : a2 + g * (a3 + g * a4) + 1 ≤ g * (g * g) := by omega
      nlinarith
    calc _ < g ^ 2 * (g * (g * g)) := this
      _ = g ^ 5 := by ring

/-! ## 3. The 5-digit block and the choices of the proof of `lem:bgr-pairing` -/

section Block

variable (g NI : ℕ)

/-- `N_lo = N_I mod g²`. -/
def Nlo : ℕ := NI % g ^ 2
/-- The digit `n_2` of `N_I`. -/
def n2 : ℕ := NI / g ^ 2 % g
/-- The digit `n_3` of `N_I`. -/
def n3 : ℕ := NI / g ^ 3 % g
/-- The digit `n_4` of `N_I`. -/
def n4 : ℕ := NI / g ^ 4 % g
/-- `y_lo := 0` if `N_lo ≥ 4`, else `4`. -/
def ylo : ℕ := if 4 ≤ Nlo g NI then 0 else 4
/-- The borrow `b_2 ∈ {0,1}` into position 2. -/
def b2 : ℕ := if 4 ≤ Nlo g NI then 0 else 1
/-- `y_4 := 0` if `n_4 ≥ 1`, else `1`. -/
def y4 : ℕ := if 1 ≤ n4 g NI then 0 else 1
/-- The outgoing borrow at position 5 (`1` iff `n_4 = 0`). -/
def bet : ℤ := if 1 ≤ n4 g NI then 0 else 1
/-- `b_eff := n_2 - b_2 ∈ {-1, …, g-1}`. -/
def beff : ℤ := (n2 g NI : ℤ) - b2 g NI
/-- `Y(y_2, y_3) := y_lo + g² y_2 + g³ y_3 + g⁴ y_4`. -/
def Yof (y2 y3 : ℕ) : ℕ := ylo g NI + g ^ 2 * y2 + g ^ 3 * y3 + g ^ 4 * y4 g NI

/-- The carry `1[y_2 + |ε| ≥ g]` into position 3 (here `m = |ε|`). -/
def cr (m y2 : ℕ) : ℤ := if g ≤ y2 + m then 1 else 0
/-- The borrow `D_3(ε) = ⌈(y_2 + |ε| - b_eff)/g⌉ ∈ {0,1,2}` into position 3 (as in the proof of
`lem:bgr-pairing-nonflat`; the value `2` occurs). -/
def D3 (m y2 : ℕ) : ℤ :=
  if (y2 : ℤ) + m - beff g NI ≤ 0 then 0 else if (y2 : ℤ) + m - beff g NI ≤ g then 1 else 2
/-- The borrow `D_4(ε) = 1[y_3 + D_3(ε) > n_3]` into position 4. -/
def D4 (m y2 y3 : ℕ) : ℤ := if (n3 g NI : ℤ) < y3 + D3 g NI m y2 then 1 else 0
/-- `1[y_2+|ε| ≥ g] + D_3(ε) + D_4(ε)`, the bracket in the displayed formula for `Ψ/(g-1)`. -/
def Fm (m y2 y3 : ℕ) : ℤ := cr g m y2 + D3 g NI m y2 + D4 g NI m y2 y3

/-- The low two digits of `N_I - Y - |ε|h* - d_ε`, made non-negative by the borrow `b_2`. -/
def LoB (d : ℕ) : ℤ := (Nlo g NI : ℤ) - ylo g NI - d + (g : ℤ) ^ 2 * b2 g NI
/-- The additive constant of one `ε`-term (independent of `(y_2, y_3)`). -/
def Kc (m c d : ℕ) : ℤ :=
  ((ylo g NI + c : ℕ) : ℤ) % g + ((ylo g NI + c : ℕ) : ℤ) / g + 2 * m + 2 * (y4 g NI : ℤ)
    - (LoB g NI d % g + LoB g NI d / g) - beff g NI - n3 g NI - n4 g NI - g * bet g NI

/-- `Y + |ε| h* + c_ε`. -/
def Aval (Y m c : ℕ) : ℕ := Y + m * g ^ 2 + c
/-- `N_I - Y - |ε| h* - d_ε` (an integer). -/
def Braw (Y m d : ℕ) : ℤ := (NI : ℤ) - Y - (m : ℤ) * (g : ℤ) ^ 2 - d

end Block

/-- `σ_ε = (-1)^{|ε|+k}`. -/
def sgn (k : ℕ) (ε : Finset (Fin k)) : ℤ := (-1) ^ (ε.card + k)

/-- **`Ψ(Y)` of Lemma `lem:bgr-pairing`**:
`Ψ(Y) = Σ_ε σ_ε (s_5(Y + |ε|h* + c_ε) - s_5((N_I - Y - |ε|h* - d_ε) mod g^5))`, `h* = g²`. -/
def Psi (g NI k : ℕ) (c d : Finset (Fin k) → ℕ) (Y : ℕ) : ℤ :=
  ∑ ε : Finset (Fin k), sgn k ε *
    ((s5 g (Aval g Y ε.card (c ε)) : ℤ) - s5 g ((Braw g NI Y ε.card (d ε)) % (g : ℤ) ^ 5).toNat)

/-- Outgoing carry `⌊(Y + |ε|h* + c_ε)/g^5⌋`. -/
def carryOut (g k : ℕ) (c : Finset (Fin k) → ℕ) (Y : ℕ) (ε : Finset (Fin k)) : ℕ :=
  Aval g Y ε.card (c ε) / g ^ 5
/-- Outgoing borrow `⌊(N_I - Y - |ε|h* - d_ε)/g^5⌋`. -/
def borrowOut (g NI k : ℕ) (d : Finset (Fin k) → ℕ) (Y : ℕ) (ε : Finset (Fin k)) : ℤ :=
  Braw g NI Y ε.card (d ε) / (g : ℤ) ^ 5

theorem NI_decomp {g NI : ℕ} (hg : 2 ≤ g) (hNI : NI < g ^ 5) :
    (NI : ℤ) = Nlo g NI + (g : ℤ) ^ 2 * n2 g NI + (g : ℤ) ^ 3 * n3 g NI + (g : ℤ) ^ 4 * n4 g NI ∧
    Nlo g NI < g ^ 2 ∧ n2 g NI < g ∧ n3 g NI < g ∧ n4 g NI < g := by
  have hg0 : 0 < g := by omega
  have e1 := Nat.mod_add_div NI (g ^ 2)
  have e2 := Nat.mod_add_div (NI / g ^ 2) g
  have e3 := Nat.mod_add_div (NI / g ^ 3) g
  have q2 : NI / g ^ 2 / g = NI / g ^ 3 := by rw [Nat.div_div_eq_div_mul]; ring_nf
  have q3 : NI / g ^ 3 / g = NI / g ^ 4 := by rw [Nat.div_div_eq_div_mul]; ring_nf
  have h4 : NI / g ^ 4 < g := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; calc NI < g ^ 5 := hNI
      _ = g * g ^ 4 := by ring
  have n4e : n4 g NI = NI / g ^ 4 := Nat.mod_eq_of_lt h4
  refine ⟨?_, Nat.mod_lt _ (by positivity), Nat.mod_lt _ hg0, Nat.mod_lt _ hg0, by
    rw [n4e]; exact h4⟩
  rw [q2] at e2; rw [q3] at e3
  have : NI = Nlo g NI + g ^ 2 * n2 g NI + g ^ 3 * n3 g NI + g ^ 4 * n4 g NI := by
    unfold Nlo n2 n3; rw [n4e]
    calc NI = NI % g ^ 2 + g ^ 2 * (NI / g ^ 2 % g + g * (NI / g ^ 3 % g + g * (NI / g ^ 4))) := by
          rw [e3, e2, e1]
      _ = _ := by ring
  exact_mod_cast this

/-- **The computation of one `ε`-term in the proof of `lem:bgr-pairing`** (and of
`lem:bgr-pairing-nonflat`), on the domain `𝒟` (`y_3 ≤ g-2`, or `y_3 = g-1` and `y_2 ≤ g-3`):
`s_5(Y + |ε|h* + c) - s_5((N_I - Y - |ε|h* - d) mod g^5) = K + 2(y_2+y_3) - (g-1)(1[y_2+|ε|≥g] +
D_3 + D_4)` with `K` independent of `(y_2, y_3)`; the outgoing carry is `0` and the outgoing borrow
is `-1[n_4 = 0]`, both independent of `(y_2, y_3)` and `ε`. -/
theorem term_eq {g NI : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) {m c d y2 y3 : ℕ} (hm : m ≤ 2)
    (hc : c ≤ 3) (hd : d ≤ 4) (hy2 : y2 < g) (hy3 : y3 < g) (hD : y3 + 2 ≤ g ∨ y2 + 3 ≤ g) :
    (s5 g (Aval g (Yof g NI y2 y3) m c) : ℤ)
        - s5 g ((Braw g NI (Yof g NI y2 y3) m d) % (g : ℤ) ^ 5).toNat
      = Kc g NI m c d + 2 * ((y2 : ℤ) + y3) - ((g : ℤ) - 1) * Fm g NI m y2 y3 ∧
    Aval g (Yof g NI y2 y3) m c / g ^ 5 = 0 ∧
    Braw g NI (Yof g NI y2 y3) m d / (g : ℤ) ^ 5 = - bet g NI := by
  obtain ⟨hdec, hlo, hn2, hn3, hn4⟩ := NI_decomp (by omega : 2 ≤ g) hNI
  have hg2 : (9 : ℤ) ≤ (g : ℤ) ^ 2 := by
    have : (3 : ℤ) ≤ g := by exact_mod_cast hg
    nlinarith
  have hgz : (2 : ℤ) ≤ g := by exact_mod_cast (by omega : 2 ≤ g)
  -- the A side
  have hylo : ylo g NI ≤ 4 := by unfold ylo; split_ifs <;> omega
  have hy4 : y4 g NI ≤ 1 := by unfold y4; split_ifs <;> omega
  have hA : ((Aval g (Yof g NI y2 y3) m c : ℕ) : ℤ) = ((ylo g NI + c : ℕ) : ℤ)
      + (g : ℤ) ^ 2 * ((y2 : ℤ) + m - g * cr g m y2) + (g : ℤ) ^ 3 * ((y3 : ℤ) + cr g m y2)
      + (g : ℤ) ^ 4 * (y4 g NI : ℤ) := by
    unfold Aval Yof; push_cast; ring
  have hAlo0 : (0 : ℤ) ≤ ((ylo g NI + c : ℕ) : ℤ) := by positivity
  have hAlo : ((ylo g NI + c : ℕ) : ℤ) < (g : ℤ) ^ 2 := by push_cast; omega
  have hA2 : 0 ≤ (y2 : ℤ) + m - g * cr g m y2 ∧ (y2 : ℤ) + m - g * cr g m y2 < g := by
    unfold cr; split_ifs <;> omega
  have hA3 : 0 ≤ (y3 : ℤ) + cr g m y2 ∧ (y3 : ℤ) + cr g m y2 < g := by
    unfold cr; split_ifs <;> omega
  have hA4 : (0 : ℤ) ≤ (y4 g NI : ℤ) ∧ (y4 g NI : ℤ) < g := by omega
  have sA := s5_int (by omega : 2 ≤ g) hAlo0 hAlo hA2.1 hA2.2 hA3.1 hA3.2 hA4.1 hA4.2 hA
  rw [Int.toNat_natCast] at sA
  have bA := bound5 hgz hAlo0 hAlo hA2.1 hA2.2 hA3.1 hA3.2 hA4.1 hA4.2
  -- the B side
  have hB : Braw g NI (Yof g NI y2 y3) m d = (LoB g NI d
      + (g : ℤ) ^ 2 * (beff g NI - y2 - m + g * D3 g NI m y2)
      + (g : ℤ) ^ 3 * ((n3 g NI : ℤ) - y3 - D3 g NI m y2 + g * D4 g NI m y2 y3)
      + (g : ℤ) ^ 4 * ((n4 g NI : ℤ) - y4 g NI - D4 g NI m y2 y3 + g * bet g NI))
      + (-bet g NI) * (g : ℤ) ^ 5 := by
    unfold Braw Yof LoB beff; push_cast; linear_combination hdec
  have hlo' : (Nlo g NI : ℤ) < (g : ℤ) ^ 2 := by exact_mod_cast hlo
  have hL : 0 ≤ LoB g NI d ∧ LoB g NI d < (g : ℤ) ^ 2 := by
    unfold LoB ylo b2; split_ifs with h <;> push_cast <;> omega
  have hb2 : b2 g NI ≤ 1 := by unfold b2; split_ifs <;> omega
  have hbe : -1 ≤ beff g NI ∧ beff g NI ≤ g - 1 := by unfold beff; omega
  have hB2 : 0 ≤ beff g NI - y2 - m + g * D3 g NI m y2 ∧
      beff g NI - y2 - m + g * D3 g NI m y2 < g := by
    unfold D3; split_ifs <;> omega
  have hD3 : 0 ≤ D3 g NI m y2 ∧ D3 g NI m y2 ≤ 2 ∧ (y2 + 3 ≤ g → D3 g NI m y2 ≤ 1) := by
    unfold D3; split_ifs <;> omega
  have hB3 : 0 ≤ (n3 g NI : ℤ) - y3 - D3 g NI m y2 + g * D4 g NI m y2 y3 ∧
      (n3 g NI : ℤ) - y3 - D3 g NI m y2 + g * D4 g NI m y2 y3 < g := by
    unfold D4; split_ifs <;> omega
  have hD4 : 0 ≤ D4 g NI m y2 y3 ∧ D4 g NI m y2 y3 ≤ 1 := by unfold D4; split_ifs <;> omega
  have hB4 : 0 ≤ (n4 g NI : ℤ) - y4 g NI - D4 g NI m y2 y3 + g * bet g NI ∧
      (n4 g NI : ℤ) - y4 g NI - D4 g NI m y2 y3 + g * bet g NI < g := by
    unfold y4 bet; split_ifs <;> push_cast <;> omega
  have bB := bound5 hgz hL.1 hL.2 hB2.1 hB2.2 hB3.1 hB3.2 hB4.1 hB4.2
  have hmod : Braw g NI (Yof g NI y2 y3) m d % (g : ℤ) ^ 5 = LoB g NI d
      + (g : ℤ) ^ 2 * (beff g NI - y2 - m + g * D3 g NI m y2)
      + (g : ℤ) ^ 3 * ((n3 g NI : ℤ) - y3 - D3 g NI m y2 + g * D4 g NI m y2 y3)
      + (g : ℤ) ^ 4 * ((n4 g NI : ℤ) - y4 g NI - D4 g NI m y2 y3 + g * bet g NI) := by
    rw [hB, Int.add_mul_emod_self_right, Int.emod_eq_of_lt bB.1 bB.2]
  have sB := s5_int (by omega : 2 ≤ g) hL.1 hL.2 hB2.1 hB2.2 hB3.1 hB3.2 hB4.1 hB4.2 hmod
  refine ⟨?_, ?_, ?_⟩
  · rw [sA, sB]; unfold Kc Fm; ring
  · apply Nat.div_eq_of_lt
    have : ((Aval g (Yof g NI y2 y3) m c : ℕ) : ℤ) < ((g ^ 5 : ℕ) : ℤ) := by
      rw [hA]; push_cast; exact bA.2
    exact_mod_cast this
  · rw [hB, Int.add_mul_ediv_right _ _ (by positivity), Int.ediv_eq_zero_of_lt bB.1 bB.2,
      zero_add]


/-! ## 4. Summing over `ε ∈ {0,1}^k` -/

theorem sum_fin1 (G : Finset (Fin 1) → ℤ) : ∑ ε : Finset (Fin 1), G ε = G ∅ + G {0} := by
  rw [show (univ : Finset (Finset (Fin 1))) = {∅, {0}} from by decide]
  rw [sum_insert (by decide), sum_singleton]

theorem sum_fin2 (G : Finset (Fin 2) → ℤ) :
    ∑ ε : Finset (Fin 2), G ε = G ∅ + G {0} + G {1} + G {0, 1} := by
  rw [show (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

/-- `Σ_ε σ_ε G(|ε|)` for `k ∈ {1,2}`: `G(1) - G(0)` for `k = 1`, `G(0) - 2G(1) + G(2)` for
`k = 2`. -/
def Sk (k : ℕ) (G : ℕ → ℤ) : ℤ := if k = 1 then G 1 - G 0 else G 0 - 2 * G 1 + G 2

theorem sum_sgn {k : ℕ} (hk : k = 1 ∨ k = 2) (G : ℕ → ℤ) :
    ∑ ε : Finset (Fin k), sgn k ε * G ε.card = Sk k G := by
  rcases hk with rfl | rfl
  · rw [sum_fin1]; simp [sgn, Sk]; ring
  · rw [sum_fin2]
    have h01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    simp [sgn, Sk, h01]; ring

theorem Sk_congr {k : ℕ} {G G' : ℕ → ℤ} (h : ∀ m ≤ 2, G m = G' m) : Sk k G = Sk k G' := by
  unfold Sk; rw [h 0 (by omega), h 1 (by omega), h 2 (by omega)]

theorem Sk_step {k : ℕ} (hk : k = 1 ∨ k = 2) (a C : ℤ) {G : ℕ → ℤ}
    (hG : ∀ m ≤ 2, G m = a * (if m = 0 then 0 else 1) + C) : |Sk k G| = |a| := by
  rw [Sk_congr hG]
  rcases hk with rfl | rfl
  · simp [Sk]
  · simp [Sk]; rw [show C - 2 * (a + C) + (a + C) = -a by ring, abs_neg]

/-! ## 5. The jump formula -/

/-- The domain `𝒟` of the proof of `lem:bgr-pairing-nonflat`: `0 ≤ y_2, y_3 ≤ g-1` and
`y_2 + g y_3 + 2 < g²` (equivalently `y_3 ≤ g-2`, or `y_3 = g-1` and `y_2 ≤ g-3`; see
`InDom_iff`). -/
def InDom (g y2 y3 : ℕ) : Prop := y2 < g ∧ y3 < g ∧ (y3 + 2 ≤ g ∨ y2 + 3 ≤ g)

theorem InDom_iff {g y2 y3 : ℕ} (hg : 3 ≤ g) :
    InDom g y2 y3 ↔ y2 < g ∧ y3 < g ∧ y2 + g * y3 + 2 < g ^ 2 := by
  unfold InDom
  constructor
  · rintro ⟨h2, h3, h | h⟩
    · refine ⟨h2, h3, ?_⟩
      have : g * y3 + 2 * g ≤ g * g := by nlinarith
      nlinarith
    · refine ⟨h2, h3, ?_⟩
      have : g * y3 + g ≤ g * g := by nlinarith
      nlinarith
  · rintro ⟨h2, h3, h⟩
    refine ⟨h2, h3, ?_⟩
    by_contra hc
    rw [not_or] at hc
    have : y3 = g - 1 := by omega
    subst this
    have : g * (g - 1) + g = g * g := by
      rw [Nat.mul_sub_one]; have : g ≤ g * g := Nat.le_mul_self g; omega
    nlinarith

/-- **The displayed formula for `Ψ/(g-1)`** in the proofs of `lem:bgr-pairing` and
`lem:bgr-pairing-nonflat`: for two points of `𝒟`,
`Ψ(Y(p)) - Ψ(Y(q)) = -(g-1) Σ_ε σ_ε (F_ε(p) - F_ε(q))`, `F_ε = 1[y_2+|ε|≥g] + D_3(ε) + D_4(ε)`. -/
theorem psi_diff {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
    {p2 p3 q2 q3 : ℕ} (hp : InDom g p2 p3) (hq : InDom g q2 q3) :
    Psi g NI k c d (Yof g NI p2 p3) - Psi g NI k c d (Yof g NI q2 q3) =
      -((g : ℤ) - 1) * Sk k (fun m => Fm g NI m p2 p3 - Fm g NI m q2 q3) := by
  have hk2 : k ≤ 2 := by omega
  unfold Psi
  rw [← sum_sub_distrib]
  have : ∀ ε : Finset (Fin k), sgn k ε *
      ((s5 g (Aval g (Yof g NI p2 p3) ε.card (c ε)) : ℤ)
        - s5 g ((Braw g NI (Yof g NI p2 p3) ε.card (d ε)) % (g : ℤ) ^ 5).toNat)
      - sgn k ε * ((s5 g (Aval g (Yof g NI q2 q3) ε.card (c ε)) : ℤ)
        - s5 g ((Braw g NI (Yof g NI q2 q3) ε.card (d ε)) % (g : ℤ) ^ 5).toNat)
      = sgn k ε * ((fun m : ℕ => 2 * (((p2 : ℤ) + p3) - (q2 + q3))
          - ((g : ℤ) - 1) * (Fm g NI m p2 p3 - Fm g NI m q2 q3)) ε.card) := by
    intro ε
    have hcard : ε.card ≤ 2 := le_trans (card_le_univ ε) (by simp; omega)
    rw [(term_eq hg hNI hcard (hc ε) (hd ε) hp.1 hp.2.1 hp.2.2).1,
      (term_eq hg hNI hcard (hc ε) (hd ε) hq.1 hq.2.1 hq.2.2).1]
    ring
  rw [sum_congr rfl (fun ε _ => this ε)]
  refine (sum_sgn hk (fun m : ℕ => 2 * (((p2 : ℤ) + p3) - (q2 + q3))
          - ((g : ℤ) - 1) * (Fm g NI m p2 p3 - Fm g NI m q2 q3))).trans ?_
  rcases hk with rfl | rfl <;> simp only [Sk] <;> simp <;> ring

/-- Two points of `𝒟` give the pair `Y_1 = Y(q)`, `Y_2 = Y(p)` with identical outgoing carries
and borrows, and `|Ψ(Y_2) - Ψ(Y_1)| = (g-1) |Σ_ε σ_ε (F_ε(p) - F_ε(q))|`. -/
theorem realize {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
    {p2 p3 q2 q3 : ℕ} (hp : InDom g p2 p3) (hq : InDom g q2 q3) {a : ℤ}
    (hS : |Sk k (fun m => Fm g NI m p2 p3 - Fm g NI m q2 q3)| = |a|) (ha : a ≠ 0) :
    ∃ Y1 Y2 : ℕ, Y1 < g ^ 5 ∧ Y2 < g ^ 5 ∧ Y1 ≠ Y2 ∧
      (∀ ε, carryOut g k c Y1 ε = carryOut g k c Y2 ε ∧
        borrowOut g NI k d Y1 ε = borrowOut g NI k d Y2 ε) ∧
      |Psi g NI k c d Y2 - Psi g NI k c d Y1| = ((g : ℤ) - 1) * |a| := by
  have hk2 : k ≤ 2 := by omega
  have hdiff := psi_diff hg hNI hk c d hc hd hp hq
  have hval : |Psi g NI k c d (Yof g NI p2 p3) - Psi g NI k c d (Yof g NI q2 q3)| =
      ((g : ℤ) - 1) * |a| := by
    rw [hdiff, abs_mul, hS, abs_neg, abs_of_pos (by omega : (0 : ℤ) < (g : ℤ) - 1)]
  have hlt : ∀ y2 y3, InDom g y2 y3 → Yof g NI y2 y3 < g ^ 5 := by
    intro y2 y3 h
    have h0 := (term_eq (m := 0) (c := 0) (d := 0) hg hNI (by omega) (by omega) (by omega)
      h.1 h.2.1 h.2.2).2.1
    unfold Aval at h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (by positivity)
    · simpa using h0
  refine ⟨Yof g NI q2 q3, Yof g NI p2 p3, hlt _ _ hq, hlt _ _ hp, ?_, ?_, hval⟩
  · intro heq
    rw [heq, sub_self, abs_zero] at hval
    have : (0 : ℤ) < ((g : ℤ) - 1) * |a| :=
      mul_pos (by omega) (abs_pos.mpr ha)
    omega
  · intro ε
    have hcard : ε.card ≤ 2 := le_trans (card_le_univ ε) (by simp; omega)
    have tp := term_eq hg hNI hcard (hc ε) (hd ε) hp.1 hp.2.1 hp.2.2
    have tq := term_eq hg hNI hcard (hc ε) (hd ε) hq.1 hq.2.1 hq.2.2
    unfold carryOut borrowOut
    exact ⟨by rw [tp.2.1, tq.2.1], by rw [tp.2.2, tq.2.2]⟩


/-! ## 6. The case analysis -/

/-- The conclusion shared by the pairing lemmas, with jump `J`. -/
def PairConcl (g NI k : ℕ) (c d : Finset (Fin k) → ℕ) (J : ℤ) : Prop :=
  ∃ Y1 Y2 : ℕ, Y1 < g ^ 5 ∧ Y2 < g ^ 5 ∧ Y1 ≠ Y2 ∧
    (∀ ε, carryOut g k c Y1 ε = carryOut g k c Y2 ε ∧
      borrowOut g NI k d Y1 ε = borrowOut g NI k d Y2 ε) ∧
    |Psi g NI k c d Y2 - Psi g NI k c d Y1| = J

theorem beff_facts {g NI : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) :
    -1 ≤ beff g NI ∧ beff g NI ≤ g - 1 ∧ (beff g NI = -1 → n2 g NI = 0) ∧
      (beff g NI = g - 1 → n2 g NI = g - 1) ∧ (n2 g NI = 0 → beff g NI ≤ 0) ∧
      (n2 g NI = g - 1 → g - 2 ≤ beff g NI) ∧ n3 g NI < g := by
  obtain ⟨-, -, hn2, hn3, -⟩ := NI_decomp (by omega : 2 ≤ g) hNI
  have hb2 : b2 g NI ≤ 1 := by unfold b2; split_ifs <;> omega
  unfold beff; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hn3⟩ <;> intros <;> omega

theorem one_abs (g : ℕ) : ((g : ℤ) - 1) * |(1 : ℤ)| = (g : ℤ) - 1 := by simp
theorem two_abs (g : ℕ) : ((g : ℤ) - 1) * |(2 : ℤ)| = 2 * ((g : ℤ) - 1) := by simp; ring

section Cases

variable {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
  (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
include hg hNI hk hc hd

/-- Case 1 of the proof of `lem:bgr-pairing-nonflat`: `0 ≤ b_eff`, `n_3 ≤ g-2`;
`y_2 = b_eff`, `y_3 ∈ {n_3, y_3^*}`. -/
theorem case1 (hA : 0 ≤ beff g NI ∧ n3 g NI + 2 ≤ g) : PairConcl g NI k c d ((g : ℤ) - 1) := by
  obtain ⟨hb1, hb2, -, -, -, -, hn3⟩ := beff_facts hg hNI
  obtain ⟨y3s, hs1, hs2⟩ : ∃ y, y ≠ n3 g NI ∧ y + 2 ≤ g :=
    ⟨if n3 g NI = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
  set y2 := (beff g NI).toNat with hy2d
  have hy2 : (y2 : ℤ) = beff g NI := Int.toNat_of_nonneg hA.1
  have hG : ∀ m ≤ 2, (fun m => Fm g NI m y2 (n3 g NI) - Fm g NI m y2 y3s) m =
      1 * (if m = 0 then 0 else 1) + (-(if (n3 g NI : ℤ) < y3s then 1 else 0)) := by
    intro m hm; simp only; unfold Fm D4 D3; split_ifs <;> omega
  obtain ⟨Y1, Y2, h⟩ := realize hg hNI hk c d hc hd (p2 := y2) (p3 := n3 g NI) (q2 := y2)
    (q3 := y3s) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    (Sk_step hk _ _ hG) one_ne_zero
  exact ⟨Y1, Y2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, one_abs]⟩

/-- Case 2: `b_eff = -1`, `n_3 ≥ 1`; `y_2 = g-1`, `y_3 ∈ {n_3 - 1, y_3^*}`. -/
theorem case2 (hB : beff g NI = -1 ∧ 1 ≤ n3 g NI) : PairConcl g NI k c d ((g : ℤ) - 1) := by
  obtain ⟨hb1, hb2, -, -, -, -, hn3⟩ := beff_facts hg hNI
  obtain ⟨y3s, hs1, hs2⟩ : ∃ y, y ≠ n3 g NI - 1 ∧ y + 2 ≤ g :=
    ⟨if n3 g NI = 1 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
  have hG : ∀ m ≤ 2, (fun m => Fm g NI m (g - 1) (n3 g NI - 1) - Fm g NI m (g - 1) y3s) m =
      1 * (if m = 0 then 0 else 1) + (-(if (n3 g NI : ℤ) ≤ y3s then 1 else 0)) := by
    intro m hm; simp only; unfold Fm D4 D3; split_ifs <;> omega
  obtain ⟨Y1, Y2, h⟩ := realize hg hNI hk c d hc hd (p2 := g - 1) (p3 := n3 g NI - 1)
    (q2 := g - 1) (q3 := y3s) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    (Sk_step hk _ _ hG) one_ne_zero
  exact ⟨Y1, Y2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, one_abs]⟩

/-- Case 3: `0 ≤ b_eff ≤ g-3`, `n_3 = g-1`; `y_2 = b_eff`, `y_3 ∈ {g-1, 0}`. -/
theorem case3 (hC : 0 ≤ beff g NI ∧ beff g NI + 3 ≤ g ∧ n3 g NI = g - 1) :
    PairConcl g NI k c d ((g : ℤ) - 1) := by
  obtain ⟨hb1, hb2, -, -, -, -, hn3⟩ := beff_facts hg hNI
  set y2 := (beff g NI).toNat with hy2d
  have hy2 : (y2 : ℤ) = beff g NI := Int.toNat_of_nonneg hC.1
  have hG : ∀ m ≤ 2, (fun m => Fm g NI m y2 (g - 1) - Fm g NI m y2 0) m =
      1 * (if m = 0 then 0 else 1) + 0 := by
    intro m hm; simp only; unfold Fm D4 D3; split_ifs <;> omega
  obtain ⟨Y1, Y2, h⟩ := realize hg hNI hk c d hc hd (p2 := y2) (p3 := g - 1) (q2 := y2)
    (q3 := 0) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    (Sk_step hk _ _ hG) one_ne_zero
  exact ⟨Y1, Y2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, one_abs]⟩

/-- The two flat cases `b_eff = -1, n_3 = 0` and `b_eff = n_3 = g-1`: the points
`(0,0)` and `(g-1,0)` give the jump `2(g-1)`. -/
theorem case_flat (hF : (beff g NI = -1 ∧ n3 g NI = 0) ∨ (beff g NI = g - 1 ∧ n3 g NI = g - 1)) :
    PairConcl g NI k c d (2 * ((g : ℤ) - 1)) := by
  obtain ⟨hb1, hb2, -, -, -, -, hn3⟩ := beff_facts hg hNI
  have hG : ∀ m ≤ 2, (fun m => Fm g NI m (g - 1) 0 - Fm g NI m 0 0) m =
      2 * (if m = 0 then 0 else 1) + 0 := by
    intro m hm; simp only; unfold Fm D4 D3 cr; split_ifs <;> omega
  obtain ⟨Y1, Y2, h⟩ := realize hg hNI hk c d hc hd (p2 := g - 1) (p3 := 0)
    (q2 := 0) (q3 := 0) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    (Sk_step hk _ _ hG) two_ne_zero
  exact ⟨Y1, Y2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, two_abs]⟩

end Cases

theorem fm_diff_case4 {g NI : ℕ} (hg : 3 ≤ g)
    (hD : beff g NI = g - 2 ∧ n3 g NI = g - 1) :
    Fm g NI 0 (g - 1) 0 - Fm g NI 0 0 0 = 1 ∧ Fm g NI 1 (g - 1) 0 - Fm g NI 1 0 0 = 2 ∧
    Fm g NI 0 (g - 1) 0 - Fm g NI 0 (g - 2) 0 = 1 ∧
    Fm g NI 1 (g - 1) 0 - Fm g NI 1 (g - 2) 0 = 1 ∧
    Fm g NI 2 (g - 1) 0 - Fm g NI 2 (g - 2) 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold Fm D4 D3 cr; split_ifs <;> omega)

/-- Case 4: `b_eff = g-2`, `n_3 = g-1`; `y_3 = 0` and `y_2 ∈ {g-1, 0}` for `k = 1`,
`y_2 ∈ {g-1, g-2}` for `k = 2`. -/
theorem case4 {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
    (hD : beff g NI = g - 2 ∧ n3 g NI = g - 1) : PairConcl g NI k c d ((g : ℤ) - 1) := by
  obtain ⟨e0, e1, f0, f1, f2⟩ := fm_diff_case4 hg hD
  rcases hk with rfl | rfl
  · have hS : |Sk 1 (fun m => Fm g NI m (g - 1) 0 - Fm g NI m 0 0)| = |(1 : ℤ)| := by
      rw [show Sk 1 (fun m => Fm g NI m (g - 1) 0 - Fm g NI m 0 0) =
        (Fm g NI 1 (g - 1) 0 - Fm g NI 1 0 0) - (Fm g NI 0 (g - 1) 0 - Fm g NI 0 0 0) from
        by simp [Sk], e0, e1]; norm_num
    obtain ⟨Y1, Y2, h⟩ := realize hg hNI (Or.inl rfl) c d hc hd (p2 := g - 1) (p3 := 0)
      (q2 := 0) (q3 := 0) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      hS one_ne_zero
    exact ⟨Y1, Y2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, one_abs]⟩
  · have hS : |Sk 2 (fun m => Fm g NI m (g - 1) 0 - Fm g NI m (g - 2) 0)| = |(1 : ℤ)| := by
      rw [show Sk 2 (fun m => Fm g NI m (g - 1) 0 - Fm g NI m (g - 2) 0) =
        (Fm g NI 0 (g - 1) 0 - Fm g NI 0 (g - 2) 0) - 2 * (Fm g NI 1 (g - 1) 0 -
          Fm g NI 1 (g - 2) 0) + (Fm g NI 2 (g - 1) 0 - Fm g NI 2 (g - 2) 0) from
        by simp [Sk], f0, f1, f2]; norm_num
    obtain ⟨Y1, Y2, h⟩ := realize hg hNI (Or.inr rfl) c d hc hd (p2 := g - 1) (p3 := 0)
      (q2 := g - 2) (q3 := 0) ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      hS one_ne_zero
    exact ⟨Y1, Y2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, one_abs]⟩

/-- **The core of `lem:bgr-pairing` and `lem:bgr-pairing-nonflat`.** For every block, either a
pair with jump exactly `g-1` exists, or the pair `(n_2, n_3)` is flat (`(0,0)` or `(g-1,g-1)`)
and a pair with jump `2(g-1)` exists.  The cases are those of the proof of
`lem:bgr-pairing-nonflat` (Cases 1–4, which use non-flatness only to exclude the two flat cases
`b_eff = -1, n_3 = 0` and `b_eff = n_3 = g-1`), plus these two cases (`case_flat`). -/
theorem pairing_core {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4) :
    PairConcl g NI k c d ((g : ℤ) - 1) ∨
      (((n2 g NI = 0 ∧ n3 g NI = 0) ∨ (n2 g NI = g - 1 ∧ n3 g NI = g - 1)) ∧
        PairConcl g NI k c d (2 * ((g : ℤ) - 1))) := by
  obtain ⟨hb1, hb2, hbm, hbM, -, -, hn3⟩ := beff_facts hg hNI
  by_cases hA : 0 ≤ beff g NI ∧ n3 g NI + 2 ≤ g
  · exact Or.inl (case1 hg hNI hk c d hc hd hA)
  by_cases hB : beff g NI = -1 ∧ 1 ≤ n3 g NI
  · exact Or.inl (case2 hg hNI hk c d hc hd hB)
  by_cases hC : 0 ≤ beff g NI ∧ beff g NI + 3 ≤ g ∧ n3 g NI = g - 1
  · exact Or.inl (case3 hg hNI hk c d hc hd hC)
  by_cases hD : beff g NI = g - 2 ∧ n3 g NI = g - 1
  · exact Or.inl (case4 hg hNI hk c d hc hd hD)
  have hflat : (beff g NI = -1 ∧ n3 g NI = 0) ∨ (beff g NI = g - 1 ∧ n3 g NI = g - 1) := by
    omega
  refine Or.inr ⟨?_, case_flat hg hNI hk c d hc hd hflat⟩
  rcases hflat with h' | h'
  · exact Or.inl ⟨hbm h'.1, h'.2⟩
  · exact Or.inr ⟨hbM h'.1, h'.2⟩


/-! ## 7. The lemmas of the paper -/

/-- **Lemma `lem:bgr-pairing-nonflat`** (5-digit pairing for non-flat pairs).

Paper: D9 §4.15, Lemma \ref{lem:bgr-pairing-nonflat}.  Let `g ≥ 3`, `k ∈ {1,2}`, `h* = g²`,
`N_I = Σ_{r<5} n_r g^r < g^5` with `(n_2, n_3) ∉ {(0,0), (g-1,g-1)}`, and incoming carries
`c_ε ≤ 3` and borrows `d_ε ≤ 4`.  Then there are `Y_1 ≠ Y_2` in `[0, g^5)` with identical
outgoing carries `⌊(Y_i + |ε|h* + c_ε)/g^5⌋` and borrows `⌊(N_I - Y_i - |ε|h* - d_ε)/g^5⌋` for
every `ε`, and `|Ψ(Y_2) - Ψ(Y_1)| = g - 1`.  Full. -/
theorem pairing_nonflat {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
    (hnf : ¬ (n2 g NI = 0 ∧ n3 g NI = 0) ∧ ¬ (n2 g NI = g - 1 ∧ n3 g NI = g - 1)) :
    PairConcl g NI k c d ((g : ℤ) - 1) := by
  rcases pairing_core hg hNI hk c d hc hd with h | ⟨hf, -⟩
  · exact h
  · rcases hf with hf | hf
    · exact absurd hf hnf.1
    · exact absurd hf hnf.2

/-- **Lemma `lem:bgr-pairing`(i)** (universal 5-digit pairing).

Paper: D9 §4, Lemma \ref{lem:bgr-pairing}(i): for every block `N_I < g^5` and all incoming
carries `c_ε ≤ 3` and borrows `d_ε ≤ 4` there are `Y_1 ≠ Y_2` in `[0, g^5)` with identical
outgoing carries and borrows for every `ε` and `|Ψ(Y_2) - Ψ(Y_1)| ∈ {g-1, 2(g-1)}`.  Full.
The jump `2(g-1)` is needed only for the flat pairs `(n_2,n_3) ∈ {(0,0),(g-1,g-1)}`.  (The
statement is proved here by a different choice of points from the paper's proof in the case
`b_eff = -1`; see the report: the paper's borrow formula `d_3(ε) = 1[y_2+|ε| > b_eff]` misses
the double borrow there.) -/
theorem pairing_i {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4) :
    PairConcl g NI k c d ((g : ℤ) - 1) ∨ PairConcl g NI k c d (2 * ((g : ℤ) - 1)) := by
  rcases pairing_core hg hNI hk c d hc hd with h | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **Lemma `lem:bgr-pairing`(ii)** (interior digit pair).

Paper: D9 §4, Lemma \ref{lem:bgr-pairing}(ii): if `n_2, n_3 ∈ {1, …, g-2}`, there are
`Y_1 ≠ Y_2` with identical outgoing carries and borrows and `|Ψ(Y_2) - Ψ(Y_1)| = g - 1`.  Full. -/
theorem pairing_ii {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) (hk : k = 1 ∨ k = 2)
    (c d : Finset (Fin k) → ℕ) (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
    (h2 : 1 ≤ n2 g NI ∧ n2 g NI ≤ g - 2) (_h3 : 1 ≤ n3 g NI ∧ n3 g NI ≤ g - 2) :
    PairConcl g NI k c d ((g : ℤ) - 1) :=
  pairing_nonflat hg hNI hk c d hc hd ⟨by omega, by omega⟩

/-- The digits `n_r` used above are the base-`g` digits of `N_I`:
`N_I = N_lo + g² n_2 + g³ n_3 + g⁴ n_4` with `N_lo = n_0 + g n_1 < g²`. -/
theorem digits_spec {g NI : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5) :
    NI = Nlo g NI + g ^ 2 * n2 g NI + g ^ 3 * n3 g NI + g ^ 4 * n4 g NI ∧
      Nlo g NI < g ^ 2 ∧ n2 g NI < g ∧ n3 g NI < g ∧ n4 g NI < g := by
  obtain ⟨h, h1, h2, h3, h4⟩ := NI_decomp (by omega : 2 ≤ g) hNI
  exact ⟨by exact_mod_cast h, h1, h2, h3, h4⟩


/-! ## 8. Lemma `lem:bgr-3step-add`: the contraction at `z = 1`

`M(b,1) = (1/g) [[b+1, -(g-1-b)], [b, -(g-b)]]` (the matrix of `lem:bgr-2step` at `z = 1`, with
empty sums `0` for `b ∈ {0, g-1}`).  A row vector `v = (x, y)` is multiplied on the right. -/

/-- `v ↦ v · M(b,1)`. -/
def vM (g b : ℕ) (v : ℚ × ℚ) : ℚ × ℚ :=
  ((v.1 * (b + 1) + v.2 * b) / g, (-(v.1 * ((g : ℚ) - 1 - b)) - v.2 * ((g : ℚ) - b)) / g)

/-- The `ℓ¹` norm of a row vector. -/
def l1 (v : ℚ × ℚ) : ℚ := |v.1| + |v.2|

/-- `‖M(b,1)‖_∞ ≤ 1`, in the form `‖v M(b,1)‖₁ ≤ ‖v‖₁`. -/
theorem l1_vM_le {g b : ℕ} (hb : b < g) (v : ℚ × ℚ) : l1 (vM g b v) ≤ l1 v := by
  have hg : (0 : ℚ) < g := by exact_mod_cast (show 0 < g by omega)
  have hb' : (b : ℚ) + 1 ≤ g := by exact_mod_cast hb
  have h1 : (0 : ℚ) ≤ (g : ℚ) - 1 - b := by linarith
  have h2 : (0 : ℚ) ≤ (g : ℚ) - b := by linarith
  have h0 : (0 : ℚ) ≤ b := by positivity
  unfold l1 vM
  simp only [abs_div, abs_of_pos hg]
  rw [← add_div, div_le_iff₀ hg]
  have e1 : |v.1 * (b + 1) + v.2 * b| ≤ |v.1| * (b + 1) + |v.2| * b := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ b + 1), abs_of_nonneg h0]
  have e2 : |-(v.1 * ((g : ℚ) - 1 - b)) - v.2 * ((g : ℚ) - b)| ≤
      |v.1| * ((g : ℚ) - 1 - b) + |v.2| * ((g : ℚ) - b) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  nlinarith [abs_nonneg v.1, abs_nonneg v.2]

/-- The row-vector step in the proof of `lem:bgr-3step-add`: if `v = ±(a₀, -a₁)/g` with
`a₀, a₁ ≥ 1` and `a₀ + a₁ = g`, then `‖v M(b,1)‖₁ ≤ 1 - 2/g²` for every `b ∈ [0, g-1]`. -/
theorem l1_row_step {g b a0 a1 : ℕ} (hg : 3 ≤ g) (hb : b < g) (h0 : 1 ≤ a0) (h1 : 1 ≤ a1)
    (hs : a0 + a1 = g) (s : ℚ) (hs1 : s = 1 ∨ s = -1) :
    l1 (vM g b (s * a0 / g, -(s * a1) / g)) ≤ 1 - 2 / (g : ℚ) ^ 2 := by
  have hg0 : (0 : ℚ) < g := by exact_mod_cast (show 0 < g by omega)
  have hgs : ((a0 : ℚ) + a1) = g := by exact_mod_cast hs
  set A1 : ℚ := a0 * (b + 1)
  set B1 : ℚ := a1 * b
  set A2 : ℚ := a1 * ((g : ℚ) - b)
  set B2 : ℚ := a0 * ((g : ℚ) - 1 - b)
  have hsum : A1 + B1 + A2 + B2 = (g : ℚ) ^ 2 := by
    simp only [A1, B1, A2, B2]; rw [← hgs]; ring
  have ha0 : (1 : ℚ) ≤ a0 := by exact_mod_cast h0
  have ha1 : (1 : ℚ) ≤ a1 := by exact_mod_cast h1
  have hbg : (b : ℚ) + 1 ≤ g := by exact_mod_cast hb
  have hA1 : 1 ≤ A1 := by simp only [A1]; nlinarith
  have hA2 : 1 ≤ A2 := by simp only [A2]; nlinarith
  have hB1 : 0 ≤ B1 := by simp only [B1]; positivity
  have hB2 : 0 ≤ B2 := by simp only [B2]; nlinarith
  have hcase : 1 ≤ B1 ∨ 1 ≤ B2 := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · right; simp only [B2]; subst hb0
      have : (3 : ℚ) ≤ g := by exact_mod_cast hg
      simp only [Nat.cast_zero, sub_zero]
      nlinarith
    · left; simp only [B1]
      have : (1 : ℚ) ≤ b := by exact_mod_cast hb0
      nlinarith
  have key : |A1 - B1| + |A2 - B2| ≤ (g : ℚ) ^ 2 - 2 := by
    rcases hcase with h | h
    · have e1 : |A1 - B1| ≤ A1 + B1 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have e2 : |A2 - B2| ≤ A2 + B2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have e1 : |A1 - B1| ≤ A1 + B1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have e2 : |A2 - B2| ≤ A2 + B2 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have hv : vM g b (s * a0 / g, -(s * a1) / g) =
      (s * (A1 - B1) / (g : ℚ) ^ 2, s * (A2 - B2) / (g : ℚ) ^ 2) := by
    simp only [vM, A1, B1, A2, B2]
    ext <;> field_simp <;> ring
  have habs : |s| = 1 := by rcases hs1 with rfl | rfl <;> simp
  rw [hv]; unfold l1
  rw [abs_div, abs_div, abs_mul, abs_mul, habs, one_mul, one_mul,
    abs_of_pos (by positivity : (0 : ℚ) < (g : ℚ) ^ 2), ← add_div,
    div_le_iff₀ (by positivity)]
  rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

/-- **Lemma `lem:bgr-3step-add`, the bound at `z = 1`.**

Paper: D9 §4.16, proof of Lemma \ref{lem:bgr-3step-add}: for every non-flat pair `(b₁, b₂)` and
every `b₃`, `‖M(b₁,1) M(b₂,1) M(b₃,1)‖_∞ ≤ 1 - 2/g²` (each row `c ∈ {0,1}` of the product has
`ℓ¹` norm at most `1 - 2/g²`).  Full, for every `g ≥ 3`.  The perturbation in `θ` (the three
regimes of `‖θ‖`) and the second claim of the lemma are not formalized here. -/
theorem three_step_one {g b1 b2 b3 : ℕ} (hg : 3 ≤ g) (h1 : b1 < g) (h2 : b2 < g) (h3 : b3 < g)
    (hnf : ¬ (b1 = 0 ∧ b2 = 0) ∧ ¬ (b1 = g - 1 ∧ b2 = g - 1)) (c : Fin 2) :
    l1 (vM g b3 (vM g b2 (vM g b1 (if c = 0 then (1, 0) else (0, 1))))) ≤ 1 - 2 / (g : ℚ) ^ 2 := by
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  -- row `c` of `M(b₁,1)` is `(a₀, -a₁)/g` with `a₀ = b₁ + 1 - c`, `a₁ = g - a₀`
  have row : vM g b1 (if c = 0 then (1, 0) else (0, 1)) =
      ((1 : ℚ) * ((b1 + 1 - c.val : ℕ) : ℚ) / g, -((1 : ℚ) * ((g - (b1 + 1 - c.val) : ℕ) : ℚ)) / g) := by
    fin_cases c
    · simp only [vM]; simp
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    · simp only [vM]; simp
      rw [Nat.cast_sub (by omega)]; ring
  rw [row]
  by_cases hint : 1 ≤ b1 + 1 - c.val ∧ 1 ≤ g - (b1 + 1 - c.val)
  · exact (l1_vM_le h3 _).trans (l1_row_step hg h2 hint.1 hint.2 (by omega) 1 (Or.inl rfl))
  · have hc := c.isLt
    rcases Nat.lt_or_ge (b1 + 1 - c.val) 1 with h | h
    · -- `b₁ = 0`, `c = 1`: the row is `(0, -1)`, and `(0,-1) M(b₂,1) = -(b₂, -(g-b₂))/g`
      have hb1 : b1 = 0 := by omega
      have hcv : c.val = 1 := by omega
      have hb2 : 1 ≤ b2 := by
        by_contra hh; exact hnf.1 ⟨hb1, by omega⟩
      have e : vM g b2 ((1 : ℚ) * ((b1 + 1 - c.val : ℕ) : ℚ) / g,
          -((1 : ℚ) * ((g - (b1 + 1 - c.val) : ℕ) : ℚ)) / g) =
          ((-1 : ℚ) * (b2 : ℕ) / g, -((-1 : ℚ) * ((g - b2 : ℕ) : ℚ)) / g) := by
        rw [hcv, hb1]; simp only [vM]
        have hc2 : ((g - b2 : ℕ) : ℚ) = (g : ℚ) - b2 := Nat.cast_sub (by omega)
        rw [hc2]
        norm_num
        constructor <;> field_simp
      rw [e]
      exact l1_row_step hg h3 hb2 (by omega) (by omega) (-1) (Or.inr rfl)
    · -- `b₁ = g-1`, `c = 0`: the row is `(1, 0)`, and `(1,0) M(b₂,1) = (b₂+1, -(g-1-b₂))/g`
      have hb1 : b1 = g - 1 := by omega
      have hcv : c.val = 0 := by omega
      have hb2 : b2 + 2 ≤ g := by
        by_contra hh; exact hnf.2 ⟨hb1, by omega⟩
      have e : vM g b2 ((1 : ℚ) * ((b1 + 1 - c.val : ℕ) : ℚ) / g,
          -((1 : ℚ) * ((g - (b1 + 1 - c.val) : ℕ) : ℚ)) / g) =
          ((1 : ℚ) * ((b2 + 1 : ℕ) : ℚ) / g, -((1 : ℚ) * ((g - (b2 + 1) : ℕ) : ℚ)) / g) := by
        rw [hcv, hb1, show g - 1 + 1 - 0 = g by omega, Nat.sub_self]; simp only [vM]
        rw [Nat.cast_sub (by omega)]; push_cast
        ext <;> field_simp <;> ring
      rw [e]
      exact l1_row_step hg h3 (by omega) (by omega) (by omega) 1 (Or.inl rfl)


/-! ## 9. Equation `eq:bgr-odd-phase` -/

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; push_cast; ring_nf

theorem ee_int (n : ℤ) : ee n = 1 := by
  unfold ee
  have := Complex.exp_int_mul_two_pi_mul_I n
  rw [← this]; congr 1; push_cast; ring

theorem ee_half_odd (k c : ℕ) : ee (-((2 * k + 1 : ℝ) * c / 2)) = (-1) ^ c := by
  unfold ee
  have h : (2 * Real.pi * Complex.I * ((-((2 * k + 1 : ℝ) * c / 2) : ℝ) : ℂ)) =
      (((2 * k + 1) * c : ℕ) : ℂ) * (-(Real.pi * Complex.I)) := by push_cast; ring
  rw [h, Complex.exp_natCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I, pow_mul]
  have : ((-1 : ℂ)⁻¹) ^ (2 * k + 1) = -1 := by
    rw [inv_neg, inv_one]; exact Odd.neg_one_pow ⟨k, rfl⟩
  rw [this]

/-- **Equation `eq:bgr-odd-phase`.**

Paper: D9 §4.16, display \eqref{eq:bgr-odd-phase}: since `D(u) = 2s(u) - s(n) - (g-1)c(u)` and
`s(u) ≡ u (mod g-1)`, for `0 ≤ k ≤ g-2`,
`e((2k+1)D(u)/(2(g-1))) = e(-(2k+1)s(n)/(2(g-1))) e((2k+1)u/(g-1)) (-1)^{c(u)}`.
Formalized as the algebraic deduction from the two displayed facts (taken as hypotheses on
integers `D`, `s(u)`, `s(n)`, `c(u)`, `u`), for every `k ≥ 0`. -/
theorem odd_phase {g : ℕ} (hg : 2 ≤ g) (k : ℕ) (D sn u : ℤ) (su c : ℕ)
    (hD : D = 2 * (su : ℤ) - sn - ((g : ℤ) - 1) * c) (hmod : (su : ℤ) ≡ u [ZMOD ((g : ℤ) - 1)]) :
    ee ((2 * k + 1) / (2 * ((g : ℝ) - 1)) * D) =
      ee (-(2 * k + 1) / (2 * ((g : ℝ) - 1)) * sn) * ee ((2 * k + 1) * u / ((g : ℝ) - 1)) *
        (-1) ^ c := by
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd hmod.symm)
  have hg1 : ((g : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hDr : (D : ℝ) = 2 * ((u : ℝ) + ((g : ℝ) - 1) * t) - sn - ((g : ℝ) - 1) * c := by
    have : (su : ℤ) = u + ((g : ℤ) - 1) * t := by linarith
    rw [hD, this]; push_cast; ring
  have harg : (2 * k + 1) / (2 * ((g : ℝ) - 1)) * D =
      (-(2 * k + 1) / (2 * ((g : ℝ) - 1)) * sn + (2 * k + 1) * u / ((g : ℝ) - 1)) +
        (((2 * (k : ℤ) + 1) * t : ℤ) : ℝ) + -((2 * k + 1 : ℝ) * c / 2) := by
    rw [hDr]; push_cast; field_simp; ring
  rw [harg, ee_add, ee_add, ee_add, ee_int, ee_half_odd, mul_one]


/-! ## 10. The binomial estimate in the proof of `cor:bgr-exp-almost-all` -/

/-- **The binomial estimate in the proof of Corollary `cor:bgr-exp-almost-all`.**

Paper: D9 §4.15, proof of Corollary \ref{cor:bgr-exp-almost-all}:
`Σ_{j<K₀} C(M,j) (2/g²)^{M-j} (1-2/g²)^j ≤ K₀ (g²M/2)^{K₀} (2/g²)^M`, "using `C(M,j) ≤ M^{K₀}` and
`(2/g²)^{M-j} ≤ (2/g²)^M (g²/2)^{K₀}`".  Proved for any `0 < a ≤ 1` in place of `2/g²`, any
`0 ≤ b ≤ 1` in place of `1 - 2/g²`, and `M ≥ 1`.  The probabilistic count that precedes it and
the asymptotic comparison that follows it are not formalized. -/
theorem binom_tail_le (K M : ℕ) (hM : 1 ≤ M) {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    ∑ j ∈ range K, (M.choose j : ℝ) * a ^ (M - j) * b ^ j ≤ K * (M / a) ^ K * a ^ M := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have term : ∀ j ∈ range K, (M.choose j : ℝ) * a ^ (M - j) * b ^ j ≤ (M / a) ^ K * a ^ M := by
    intro j hj
    rw [mem_range] at hj
    rcases Nat.lt_or_ge M j with hjM | hjM
    · rw [Nat.choose_eq_zero_of_lt hjM]; simp; positivity
    have hc : (M.choose j : ℝ) ≤ (M : ℝ) ^ K := by
      calc (M.choose j : ℝ) ≤ (M : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow M j
        _ ≤ (M : ℝ) ^ K := pow_le_pow_right₀ hMr hj.le
    have hbj : b ^ j ≤ 1 := pow_le_one₀ hb0 hb1
    have haj : a ^ (M - j) ≤ a ^ M * (1 / a) ^ K := by
      have e : a ^ M = a ^ (M - j) * a ^ j := by rw [← pow_add, Nat.sub_add_cancel hjM]
      have h1 : (1 : ℝ) ≤ (1 / a) ^ j := one_le_pow₀ (by rw [le_div_iff₀ ha0]; linarith)
      have h2 : (1 / a) ^ j ≤ (1 / a) ^ K :=
        pow_le_pow_right₀ (by rw [le_div_iff₀ ha0]; linarith) hj.le
      have h3 : a ^ (M - j) = a ^ M * (1 / a) ^ j := by
        rw [e, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha0.ne'), mul_one]
      rw [h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc (M.choose j : ℝ) * a ^ (M - j) * b ^ j ≤ (M : ℝ) ^ K * (a ^ M * (1 / a) ^ K) * 1 := by
          gcongr
      _ = (M / a) ^ K * a ^ M := by rw [div_eq_mul_one_div, mul_pow]; ring
  calc ∑ j ∈ range K, (M.choose j : ℝ) * a ^ (M - j) * b ^ j
      ≤ ∑ _j ∈ range K, (M / a) ^ K * a ^ M := sum_le_sum term
    _ = K * (M / a) ^ K * a ^ M := by simp; ring

end D9Finish5
end DigitSums

#print axioms DigitSums.D9Finish5.mirror_max_kbonacci
#print axioms DigitSums.D9Finish5.mirror_max_kbonacci_NR
#print axioms DigitSums.D9Finish5.s5_int
#print axioms DigitSums.D9Finish5.term_eq
#print axioms DigitSums.D9Finish5.psi_diff
#print axioms DigitSums.D9Finish5.realize
#print axioms DigitSums.D9Finish5.pairing_core
#print axioms DigitSums.D9Finish5.pairing_nonflat
#print axioms DigitSums.D9Finish5.pairing_i
#print axioms DigitSums.D9Finish5.pairing_ii
#print axioms DigitSums.D9Finish5.digits_spec
#print axioms DigitSums.D9Finish5.l1_vM_le
#print axioms DigitSums.D9Finish5.l1_row_step
#print axioms DigitSums.D9Finish5.three_step_one
#print axioms DigitSums.D9Finish5.odd_phase
#print axioms DigitSums.D9Finish5.binom_tail_le
