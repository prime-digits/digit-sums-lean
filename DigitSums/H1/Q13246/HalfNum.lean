import Mathlib
open Real
namespace DigitSums.H1.Q13246
noncomputable section

lemma logp_gen (p L : ℝ) (n : ℕ) (hp : 1 < p) (hL : Real.log (p^2-1) = L) :
    |(∑ i ∈ Finset.range n, (1/p^2)^(i+1)/(i+1)) + (L - 2*Real.log p)| ≤
      (1/p^2)^(n+1)/(1-1/p^2) := by
  have hp2 : 1 < p^2 := by nlinarith
  have hx0 : 0 < 1/p^2 := by positivity
  have hx1 : 1/p^2 < 1 := by rw [div_lt_one (by positivity)]; exact hp2
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/p^2) (by rw [abs_of_pos hx0]; exact hx1) n
  rw [abs_of_pos hx0] at h
  have e : Real.log (1 - 1/p^2) = L - 2*Real.log p := by
    have : 1 - 1/p^2 = (p^2-1)/p^2 := by field_simp
    rw [this, Real.log_div (by linarith) (by positivity), hL, Real.log_pow]; push_cast; ring
  rw [e] at h
  exact h

lemma log2_bd : (0.6931471803:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (0.6931471808:ℝ) :=
  ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩

lemma log3_bd : (1.0986122882760:ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1.0986122890301:ℝ) := by
  have hL : Real.log ((3:ℝ)^2-1) = 3*Real.log 2 := by
    rw [show ((3:ℝ)^2-1) = 2^3 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 3 _ 11 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  constructor <;> linarith

lemma log5_bd : (1.6094379118442:ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (1.6094379129782:ℝ) := by
  have hL : Real.log ((5:ℝ)^2-1) = 3*Real.log 2 + 1*Real.log 3 := by
    rw [show ((5:ℝ)^2-1) = 2^3 * 3^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 5 _ 7 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  constructor <;> linarith

lemma log7_bd : (1.9459101483385:ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1.9459101497171:ℝ) := by
  have hL : Real.log ((7:ℝ)^2-1) = 4*Real.log 2 + 1*Real.log 3 := by
    rw [show ((7:ℝ)^2-1) = 2^4 * 3^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 7 _ 6 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  constructor <;> linarith

lemma log11_bd : (2.3978952719172:ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ (2.3978952736117:ℝ) := by
  have hL : Real.log ((11:ℝ)^2-1) = 3*Real.log 2 + 1*Real.log 3 + 1*Real.log 5 := by
    rw [show ((11:ℝ)^2-1) = 2^3 * 3^1 * 5^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 11 _ 5 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  constructor <;> linarith

lemma log13_bd : (2.5649493565127:ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ (2.5649493583365:ℝ) := by
  have hL : Real.log ((13:ℝ)^2-1) = 3*Real.log 2 + 1*Real.log 3 + 1*Real.log 7 := by
    rw [show ((13:ℝ)^2-1) = 2^3 * 3^1 * 7^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 13 _ 4 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b7l, b7h⟩ := log7_bd
  constructor <;> linarith

lemma log17_bd : (2.8332133430139:ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ (2.8332133450186:ℝ) := by
  have hL : Real.log ((17:ℝ)^2-1) = 5*Real.log 2 + 2*Real.log 3 := by
    rw [show ((17:ℝ)^2-1) = 2^5 * 3^2 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 17 _ 4 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  constructor <;> linarith

lemma log19_bd : (2.9444389780893:ℝ) ≤ Real.log 19 ∧ Real.log 19 ≤ (2.9444389801607:ℝ) := by
  have hL : Real.log ((19:ℝ)^2-1) = 3*Real.log 2 + 2*Real.log 3 + 1*Real.log 5 := by
    rw [show ((19:ℝ)^2-1) = 2^3 * 3^2 * 5^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 19 _ 4 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  constructor <;> linarith

lemma log23_bd : (3.1354942147726:ℝ) ≤ Real.log 23 ∧ Real.log 23 ≤ (3.1354942169970:ℝ) := by
  have hL : Real.log ((23:ℝ)^2-1) = 4*Real.log 2 + 1*Real.log 3 + 1*Real.log 11 := by
    rw [show ((23:ℝ)^2-1) = 2^4 * 3^1 * 11^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 23 _ 4 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b11l, b11h⟩ := log11_bd
  constructor <;> linarith

lemma log29_bd : (3.3672958287458:ℝ) ≤ Real.log 29 ∧ Real.log 29 ≤ (3.3672958311313:ℝ) := by
  have hL : Real.log ((29:ℝ)^2-1) = 3*Real.log 2 + 1*Real.log 3 + 1*Real.log 5 + 1*Real.log 7 := by
    rw [show ((29:ℝ)^2-1) = 2^3 * 3^1 * 5^1 * 7^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 29 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  obtain ⟨b7l, b7h⟩ := log7_bd
  constructor <;> linarith

lemma log31_bd : (3.4339872032135:ℝ) ≤ Real.log 31 ∧ Real.log 31 ≤ (3.4339872056588:ℝ) := by
  have hL : Real.log ((31:ℝ)^2-1) = 6*Real.log 2 + 1*Real.log 3 + 1*Real.log 5 := by
    rw [show ((31:ℝ)^2-1) = 2^6 * 3^1 * 5^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 31 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  constructor <;> linarith

lemma log37_bd : (3.6109179113234:ℝ) ≤ Real.log 37 ∧ Real.log 37 ≤ (3.6109179138636:ℝ) := by
  have hL : Real.log ((37:ℝ)^2-1) = 3*Real.log 2 + 2*Real.log 3 + 1*Real.log 19 := by
    rw [show ((37:ℝ)^2-1) = 2^3 * 3^2 * 19^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 37 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b19l, b19h⟩ := log19_bd
  constructor <;> linarith

lemma log41_bd : (3.7135720653349:ℝ) ≤ Real.log 41 ∧ Real.log 41 ≤ (3.7135720679685:ℝ) := by
  have hL : Real.log ((41:ℝ)^2-1) = 4*Real.log 2 + 1*Real.log 3 + 1*Real.log 5 + 1*Real.log 7 := by
    rw [show ((41:ℝ)^2-1) = 2^4 * 3^1 * 5^1 * 7^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 41 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  obtain ⟨b7l, b7h⟩ := log7_bd
  constructor <;> linarith

lemma log43_bd : (3.7612001143085:ℝ) ≤ Real.log 43 ∧ Real.log 43 ≤ (3.7612001169723:ℝ) := by
  have hL : Real.log ((43:ℝ)^2-1) = 3*Real.log 2 + 1*Real.log 3 + 1*Real.log 7 + 1*Real.log 11 := by
    rw [show ((43:ℝ)^2-1) = 2^3 * 3^1 * 7^1 * 11^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 43 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b7l, b7h⟩ := log7_bd
  obtain ⟨b11l, b11h⟩ := log11_bd
  constructor <;> linarith

lemma log47_bd : (3.8501476002858:ℝ) ≤ Real.log 47 ∧ Real.log 47 ≤ (3.8501476030252:ℝ) := by
  have hL : Real.log ((47:ℝ)^2-1) = 5*Real.log 2 + 1*Real.log 3 + 1*Real.log 23 := by
    rw [show ((47:ℝ)^2-1) = 2^5 * 3^1 * 23^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 47 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b23l, b23h⟩ := log23_bd
  constructor <;> linarith

lemma log53_bd : (3.9702919120996:ℝ) ≤ Real.log 53 ∧ Real.log 53 ≤ (3.9702919148927:ℝ) := by
  have hL : Real.log ((53:ℝ)^2-1) = 3*Real.log 2 + 3*Real.log 3 + 1*Real.log 13 := by
    rw [show ((53:ℝ)^2-1) = 2^3 * 3^3 * 13^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 53 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b13l, b13h⟩ := log13_bd
  constructor <;> linarith

lemma log59_bd : (4.0775374424044:ℝ) ≤ Real.log 59 ∧ Real.log 59 ≤ (4.0775374452913:ℝ) := by
  have hL : Real.log ((59:ℝ)^2-1) = 3*Real.log 2 + 1*Real.log 3 + 1*Real.log 5 + 1*Real.log 29 := by
    rw [show ((59:ℝ)^2-1) = 2^3 * 3^1 * 5^1 * 29^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 59 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  obtain ⟨b29l, b29h⟩ := log29_bd
  constructor <;> linarith

lemma log61_bd : (4.1108738626565:ℝ) ≤ Real.log 61 ∧ Real.log 61 ≤ (4.1108738655733:ℝ) := by
  have hL : Real.log ((61:ℝ)^2-1) = 3*Real.log 2 + 1*Real.log 3 + 1*Real.log 5 + 1*Real.log 31 := by
    rw [show ((61:ℝ)^2-1) = 2^3 * 3^1 * 5^1 * 31^1 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have h := logp_gen 61 _ 3 (by norm_num) hL
  norm_num [Finset.sum_range_succ, abs_le] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  obtain ⟨b31l, b31h⟩ := log31_bd
  constructor <;> linarith

lemma logpi_le : Real.log π ≤ (1.1447299686:ℝ) := by
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b7l, b7h⟩ := log7_bd
  obtain ⟨b11l, b11h⟩ := log11_bd
  have hpi := Real.pi_lt_d20
  have hp0 := Real.pi_pos
  have h1 : Real.log (7*π/22) ≤ 7*π/22 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (7*π/22) = Real.log 7 + Real.log π - Real.log 22 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) hp0.ne']
  have h22 : Real.log 22 = Real.log 2 + Real.log 11 := by
    rw [show (22:ℝ) = 2*11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

def Wf (j : ℕ) : ℝ := (Real.log π - Real.log 2 + Real.log (2*(j:ℝ)+1))/(2*(j:ℝ)+1)^2

lemma num_bd : 8*(∑ j ∈ Finset.range 32, Wf j) + (5*Real.log 2 + Real.log π + 1)/16
    ≤ (7.8018911:ℝ) := by
  have hpi := logpi_le
  obtain ⟨b2l, b2h⟩ := log2_bd
  obtain ⟨b3l, b3h⟩ := log3_bd
  obtain ⟨b5l, b5h⟩ := log5_bd
  obtain ⟨b7l, b7h⟩ := log7_bd
  obtain ⟨b11l, b11h⟩ := log11_bd
  obtain ⟨b13l, b13h⟩ := log13_bd
  obtain ⟨b17l, b17h⟩ := log17_bd
  obtain ⟨b19l, b19h⟩ := log19_bd
  obtain ⟨b23l, b23h⟩ := log23_bd
  obtain ⟨b29l, b29h⟩ := log29_bd
  obtain ⟨b31l, b31h⟩ := log31_bd
  obtain ⟨b37l, b37h⟩ := log37_bd
  obtain ⟨b41l, b41h⟩ := log41_bd
  obtain ⟨b43l, b43h⟩ := log43_bd
  obtain ⟨b47l, b47h⟩ := log47_bd
  obtain ⟨b53l, b53h⟩ := log53_bd
  obtain ⟨b59l, b59h⟩ := log59_bd
  obtain ⟨b61l, b61h⟩ := log61_bd
  have c9 : Real.log 9 = 2*Real.log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c15 : Real.log 15 = 1*Real.log 3 + 1*Real.log 5 := by
    rw [show (15:ℝ) = 3^1 * 5^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c21 : Real.log 21 = 1*Real.log 3 + 1*Real.log 7 := by
    rw [show (21:ℝ) = 3^1 * 7^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c25 : Real.log 25 = 2*Real.log 5 := by
    rw [show (25:ℝ) = 5^2 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c27 : Real.log 27 = 3*Real.log 3 := by
    rw [show (27:ℝ) = 3^3 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c33 : Real.log 33 = 1*Real.log 3 + 1*Real.log 11 := by
    rw [show (33:ℝ) = 3^1 * 11^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c35 : Real.log 35 = 1*Real.log 5 + 1*Real.log 7 := by
    rw [show (35:ℝ) = 5^1 * 7^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c39 : Real.log 39 = 1*Real.log 3 + 1*Real.log 13 := by
    rw [show (39:ℝ) = 3^1 * 13^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c45 : Real.log 45 = 2*Real.log 3 + 1*Real.log 5 := by
    rw [show (45:ℝ) = 3^2 * 5^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c49 : Real.log 49 = 2*Real.log 7 := by
    rw [show (49:ℝ) = 7^2 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c51 : Real.log 51 = 1*Real.log 3 + 1*Real.log 17 := by
    rw [show (51:ℝ) = 3^1 * 17^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c55 : Real.log 55 = 1*Real.log 5 + 1*Real.log 11 := by
    rw [show (55:ℝ) = 5^1 * 11^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c57 : Real.log 57 = 1*Real.log 3 + 1*Real.log 19 := by
    rw [show (57:ℝ) = 3^1 * 19^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  have c63 : Real.log 63 = 2*Real.log 3 + 1*Real.log 7 := by
    rw [show (63:ℝ) = 3^2 * 7^1 by norm_num]
    simp [Real.log_pow, Real.log_mul]
  simp only [Wf, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  linarith

def F (x : ℝ) : ℝ := (Real.log (π*x) + 1)/(π^2*x)

def tt (j : ℕ) : ℝ := Real.negMulLog (1/(π^2*((j:ℝ)+1/2)^2))

lemma pi_m_ge (j : ℕ) : 1 ≤ π*((j:ℝ)+1/2) := by
  have := Real.pi_gt_three
  have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

lemma tt_eq (j : ℕ) :
    tt j = 2*Real.log (π*((j:ℝ)+1/2))/(π^2*((j:ℝ)+1/2)^2) := by
  have hp := Real.pi_pos
  have hm : (0:ℝ) < (j:ℝ)+1/2 := by positivity
  have e : Real.log (1/(π^2*((j:ℝ)+1/2)^2)) = -(2*Real.log (π*((j:ℝ)+1/2))) := by
    rw [one_div, Real.log_inv, show π^2*((j:ℝ)+1/2)^2 = (π*((j:ℝ)+1/2))^2 by ring, Real.log_pow]
    push_cast; ring
  unfold tt
  rw [Real.negMulLog_def]
  simp only []
  rw [e]
  field_simp

lemma tt_nonneg (j : ℕ) : 0 ≤ tt j := by
  rw [tt_eq]
  have := Real.log_nonneg (pi_m_ge j)
  positivity

lemma tt_W (j : ℕ) : tt j = 8/π^2 * Wf j := by
  rw [tt_eq, Wf]
  have hp := Real.pi_pos
  have h0 : (0:ℝ) < 2*(j:ℝ)+1 := by positivity
  have e : Real.log (π*((j:ℝ)+1/2)) = Real.log π - Real.log 2 + Real.log (2*(j:ℝ)+1) := by
    rw [show π*((j:ℝ)+1/2) = π*(2*(j:ℝ)+1)/2 by ring, Real.log_div (by positivity) (by norm_num),
      Real.log_mul hp.ne' h0.ne']
    ring
  rw [e]
  field_simp
  ring

lemma F_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ F x := by
  have hp := Real.pi_gt_three
  have h1 : 1 ≤ π*x := by nlinarith
  have := Real.log_nonneg h1
  unfold F
  positivity

lemma step_alg (p u L a b m : ℝ) (hp : 0 < p) (hu0 : 0 < u) (hu1 : u < 1) (hm : m = 1/(2*u))
    (hk : 0 ≤ 2*u + 2*u^3*L + (1+u)*a - (1-u)*b) :
    2*L/(p^2*m^2) ≤ 2*((L+a+1)/(p^2*(m*(1-u))) - (L+b+1)/(p^2*(m*(1+u)))) := by
  subst hm
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 + u := by linarith
  rw [← sub_nonneg]
  have e : 2*((L+a+1)/(p^2*(1/(2*u)*(1-u))) - (L+b+1)/(p^2*(1/(2*u)*(1+u)))) -
      2*L/(p^2*(1/(2*u))^2) =
      4*u*(2*u + 2*u^3*L + (1+u)*a - (1-u)*b)/(p^2*(1-u^2)) := by
    have h3 : 1 - u^2 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [e]
  apply div_nonneg
  · exact mul_nonneg (by positivity) hk
  · have : 0 < 1 - u^2 := by nlinarith
    positivity

lemma log_k (u L : ℝ) (hu0 : 0 < u) (hu7 : u ≤ 1/7) (hL : 1 ≤ L) :
    0 ≤ 2*u + 2*u^3*L + (1+u)*Real.log (1-u) - (1-u)*Real.log (1+u) := by
  have hu1 : u < 1 := by linarith
  have h1 : 0 < 1 - u := by linarith
  have ha := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_pos hu0]; exact hu1) 3
  have hb := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg, abs_of_pos hu0]; exact hu1) 3
  rw [abs_of_pos hu0] at ha
  rw [abs_neg, abs_of_pos hu0] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha hb
  rw [sub_neg_eq_add] at hb
  set E := u^(3+1)/(1-u) with hE
  have hE6 : E ≤ u^3/6 := by
    rw [hE, div_le_iff₀ h1]
    have : 0 ≤ u^3 := by positivity
    nlinarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  rw [abs_le] at ha hb
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have ineq1 : (1+u)*(-(u + u^2/2 + u^3/3) - E) ≤ (1+u)*Real.log (1-u) :=
    mul_le_mul_of_nonneg_left (by norm_num at a1 ⊢; linarith) (by linarith)
  have ineq2 : (1-u)*Real.log (1+u) ≤ (1-u)*((u - u^2/2 + u^3/3) + E) :=
    mul_le_mul_of_nonneg_left (by norm_num at b2 ⊢; linarith) (by linarith)
  have hu3 : 0 ≤ u^3 := by positivity
  have : u^3 ≤ u^3*L := by nlinarith
  nlinarith

lemma tail_step (j : ℕ) (hj : 3 ≤ j) : tt j ≤ 2*(F (j:ℝ) - F ((j:ℝ)+1)) := by
  have hp := Real.pi_pos
  have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (j:ℝ)+1/2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1/(2*(j:ℝ)+1) := ⟨_, rfl⟩
  have h2j : (0:ℝ) < 2*(j:ℝ)+1 := by positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu7 : u ≤ 1/7 := by
    rw [hu, div_le_div_iff₀ h2j (by norm_num)]; linarith
  have hu1 : u < 1 := by linarith
  have hmu : m = 1/(2*u) := by rw [hm, hu]; field_simp
  have hjm : (j:ℝ) = m*(1-u) := by rw [hm, hu]; field_simp; ring
  have hj1 : (j:ℝ)+1 = m*(1+u) := by rw [hm, hu]; field_simp; ring
  have hm0 : 0 < m := by rw [hm]; positivity
  have hLm : Real.log (π*m) = Real.log (π*m) := rfl
  have hL1 : 1 ≤ Real.log (π*m) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have := Real.pi_gt_three
    rw [hm]; nlinarith
  have hlj : Real.log (π*(j:ℝ)) = Real.log (π*m) + Real.log (1-u) := by
    rw [hjm, show π*(m*(1-u)) = (π*m)*(1-u) by ring, Real.log_mul (by positivity) (by linarith)]
  have hlj1 : Real.log (π*((j:ℝ)+1)) = Real.log (π*m) + Real.log (1+u) := by
    rw [hj1, show π*(m*(1+u)) = (π*m)*(1+u) by ring, Real.log_mul (by positivity) (by linarith)]
  have hF1 : F (j:ℝ) = (Real.log (π*m) + Real.log (1-u) + 1)/(π^2*(m*(1-u))) := by
    unfold F; rw [hlj, ← hjm]
  have hF2 : F ((j:ℝ)+1) = (Real.log (π*m) + Real.log (1+u) + 1)/(π^2*(m*(1+u))) := by
    unfold F; rw [hlj1, ← hj1]
  rw [hF1, hF2, tt_eq, ← hm]
  exact step_alg π u _ _ _ m hp hu0 hu1 hmu (log_k u _ hu0 hu7 hL1)

lemma partial_bd (n : ℕ) :
    ∑ i ∈ Finset.range n, tt i ≤ (∑ i ∈ Finset.range 32, tt i) + 2*F 32 := by
  by_cases hn : n ≤ 32
  · calc ∑ i ∈ Finset.range n, tt i ≤ ∑ i ∈ Finset.range 32, tt i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => tt_nonneg i)
      _ ≤ _ := by
          have : 0 ≤ F 32 := F_nonneg (by norm_num)
          linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 32 + k := ⟨n - 32, by omega⟩
    have key : ∀ k : ℕ, ∑ i ∈ Finset.range (32+k), tt i ≤
        (∑ i ∈ Finset.range 32, tt i) + 2*F 32 - 2*F ((32:ℝ)+k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, Finset.sum_range_succ]
        have := tail_step (32+k) (by omega)
        push_cast at this
        have e : (32:ℝ) + ((k:ℝ)+1) = 32 + k + 1 := by ring
        push_cast
        rw [e]
        linarith
    have h := key k
    have : 0 ≤ F ((32:ℝ)+k) := F_nonneg (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    linarith

lemma main_nat : Summable tt ∧ ∑' j, tt j ≤ 0.7905 := by
  have hb : ∀ n, ∑ i ∈ Finset.range n, tt i ≤ 0.7905 := by
    intro n
    refine (partial_bd n).trans ?_
    have hp := Real.pi_pos
    have hA : ∑ i ∈ Finset.range 32, tt i = 8/π^2 * ∑ i ∈ Finset.range 32, Wf i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => tt_W i)
    have hF : 2*F 32 = (5*Real.log 2 + Real.log π + 1)/16/π^2 := by
      unfold F
      rw [show π*(32:ℝ) = π*2^5 by norm_num, Real.log_mul hp.ne' (by positivity), Real.log_pow]
      push_cast
      field_simp
      ring
    rw [hA, hF]
    have hnb := num_bd
    have hpi := Real.pi_gt_d20
    have e : 8/π^2 * ∑ i ∈ Finset.range 32, Wf i + (5*Real.log 2 + Real.log π + 1)/16/π^2
        = (8*(∑ j ∈ Finset.range 32, Wf j) + (5*Real.log 2 + Real.log π + 1)/16)/π^2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  exact ⟨summable_of_sum_range_le tt_nonneg hb, Real.tsum_le_of_sum_range_le tt_nonneg hb⟩

theorem H_half_le :
    Summable (fun k : ℤ => Real.negMulLog (1 / (π ^ 2 * ((k : ℝ) + 1 / 2) ^ 2))) ∧
    ∑' k : ℤ, Real.negMulLog (1 / (π ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) ≤ 1.581 := by
  obtain ⟨hs, ht⟩ := main_nat
  set f : ℤ → ℝ := fun k : ℤ => Real.negMulLog (1 / (π ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) with hf
  have h1 : (fun n : ℕ => f n) = tt := by
    funext n; simp [hf, tt]
  have h2 : (fun n : ℕ => f (-((n:ℤ) + 1))) = tt := by
    funext n
    simp only [hf, tt]
    have : (((-((n:ℤ)+1) : ℤ)) : ℝ) + 1/2 = -((n:ℝ)+1/2) := by push_cast; ring
    rw [this, neg_sq]
  have hs1 : Summable (fun n : ℕ => f n) := by rw [h1]; exact hs
  have hs2 : Summable (fun n : ℕ => f (-((n:ℤ) + 1))) := by rw [h2]; exact hs
  refine ⟨hs1.of_nat_of_neg_add_one hs2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, h1, h2]
  norm_num at ht ⊢
  linarith

end
end DigitSums.H1.Q13246
