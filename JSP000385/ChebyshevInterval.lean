import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chebyshev's 30-Factorial Bounds and Primes in `(n, 4n/3)`

We establish Chebyshev's elementary linear bounds on `Chebyshev.psi` via the
30-factorial combination
`U n = log (n!) - log ((n/2)!) - log ((n/3)!) - log ((n/5)!) + log ((n/30)!)`
and deduce that for all sufficiently large `n : ℕ`, there exists a prime `p`
with `n < p` and `3 * p < 4 * n`.
-/

namespace JSP000385

open Finset Real ArithmeticFunction Chebyshev

/-- `logFact n = ∑ m ∈ Icc 1 n, Real.log m = Real.log (n!)`. -/
noncomputable def logFact (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 n, Real.log m

/-- The Chebyshev 30-factorial combination. -/
noncomputable def chebU (n : ℕ) : ℝ :=
  logFact n - logFact (n / 2) - logFact (n / 3) - logFact (n / 5) + logFact (n / 30)

/-- Chebyshev's constant `A = (14 log 2 + 9 log 3 + 5 log 5) / 30 ≈ 0.92129`. -/
noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

/-- The periodic 0-1 weight `k - k/2 - k/3 - k/5 + k/30` in `chebU`. -/
def chebWeight (k : ℕ) : ℤ :=
  (k : ℤ) - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ) + (k / 30 : ℕ)

lemma chebWeight_zero : chebWeight 0 = 0 := by
  decide

lemma chebWeight_nonneg (k : ℕ) : 0 ≤ chebWeight k := by
  unfold chebWeight
  omega

lemma chebWeight_le_one (k : ℕ) : chebWeight k ≤ 1 := by
  unfold chebWeight
  omega

lemma chebWeight_eq_one_of_le_five {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) : chebWeight k = 1 := by
  unfold chebWeight
  omega

lemma card_multiples_Icc (n d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
  have hEq : (Icc 1 n).filter (fun m => d ∣ m) = (Icc 1 (n / d)).image (d * ·) := by
    ext m
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hm1, hmn⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk
        have hk0 : k = 0 := by omega
        subst hk0
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, k, rfl⟩
      · nlinarith
      · calc d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hkn
          _ ≤ n := Nat.mul_div_le n d
  rw [hEq, card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)), Nat.card_Icc,
      Nat.add_sub_cancel]

lemma logFact_eq_sum_vonMangoldt (n : ℕ) :
    logFact n = ∑ d ∈ Icc 1 n, Λ d * (n / d : ℕ) := by
  unfold logFact
  have h1 : ∀ m ∈ Icc 1 n, Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d := fun m _ =>
    (vonMangoldt_sum (n := m)).symm
  rw [sum_congr rfl h1]
  have h2 : ∀ m ∈ Icc 1 n, ∑ d ∈ m.divisors, Λ d = ∑ d ∈ (Icc 1 n).filter (· ∣ m), Λ d := by
    intro m hm
    refine sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hm_pos : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_le : m ≤ n := (mem_Icc.mp hm).2
    constructor
    · rintro ⟨hdm, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdm hm_pos, (Nat.le_of_dvd hm_pos hdm).trans hm_le⟩, hdm⟩
    · rintro ⟨_, hdm⟩
      exact ⟨hdm, by omega⟩
  rw [sum_congr rfl h2]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, card_multiples_Icc n d (mem_Icc.mp hd).1]

lemma logFact_div_eq_sum (n a : ℕ) :
    logFact (n / a) = ∑ d ∈ Icc 1 n, Λ d * ((n / d) / a : ℕ) := by
  rw [logFact_eq_sum_vonMangoldt (n / a)]
  have hsub : Icc 1 (n / a) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self n a)
  rw [sum_subset hsub]
  · refine sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm a d]
  · intro d hd hdn
    simp only [mem_Icc] at hd hdn
    have hgt : n / a < d := by omega
    simp [hgt]

lemma chebU_eq_sum (n : ℕ) :
    chebU n = ∑ d ∈ Icc 1 n, Λ d * (chebWeight (n / d) : ℝ) := by
  unfold chebU
  rw [logFact_eq_sum_vonMangoldt n,
      logFact_div_eq_sum n 2,
      logFact_div_eq_sum n 3,
      logFact_div_eq_sum n 5,
      logFact_div_eq_sum n 30]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  unfold chebWeight
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
  ring

lemma psi_nat_eq_sum_Icc_one (n : ℕ) : ψ n = ∑ d ∈ Icc 1 n, Λ d := by
  rw [psi_eq_sum_Icc, Nat.floor_natCast]
  have hsub : Icc 1 n ⊆ Icc 0 n := Icc_subset_Icc_left (Nat.zero_le 1)
  refine (sum_subset hsub ?_).symm
  intro d hd hdn
  simp only [mem_Icc] at hd hdn
  have hd0 : d = 0 := by omega
  subst hd0
  simp

lemma chebU_le_psi (n : ℕ) : chebU n ≤ ψ n := by
  rw [chebU_eq_sum, psi_nat_eq_sum_Icc_one]
  refine sum_le_sum fun d _ => ?_
  have hw : (chebWeight (n / d) : ℝ) ≤ 1 := by exact_mod_cast chebWeight_le_one (n / d)
  calc Λ d * (chebWeight (n / d) : ℝ) ≤ Λ d * 1 :=
        mul_le_mul_of_nonneg_left hw vonMangoldt_nonneg
    _ = Λ d := mul_one _

lemma psi_sub_psi_div_six_le_chebU (n : ℕ) :
    ψ n - ψ (n / 6 : ℕ) ≤ chebU n := by
  rw [chebU_eq_sum, psi_nat_eq_sum_Icc_one n, psi_nat_eq_sum_Icc_one (n / 6)]
  have hsub : Icc 1 (n / 6) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self n 6)
  rw [← sum_sdiff hsub]
  have hdiff : (∑ d ∈ Icc 1 n \ Icc 1 (n / 6), Λ d) + (∑ d ∈ Icc 1 (n / 6), Λ d) -
      ∑ d ∈ Icc 1 (n / 6), Λ d = ∑ d ∈ Icc 1 n \ Icc 1 (n / 6), Λ d := by ring
  rw [hdiff]
  calc ∑ d ∈ Icc 1 n \ Icc 1 (n / 6), Λ d
      = ∑ d ∈ Icc 1 n \ Icc 1 (n / 6), Λ d * (chebWeight (n / d) : ℝ) := by
        refine sum_congr rfl fun d hd => ?_
        simp only [mem_sdiff, mem_Icc] at hd
        have hd1 : 1 ≤ d := hd.1.1
        have hdn : d ≤ n := hd.1.2
        have hgt : n / 6 < d := by omega
        have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd1).mpr (by linarith)
        have h5 : n / d ≤ 5 := by
          have : n < 6 * d := by omega
          exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd1).mpr (by linarith))
        rw [chebWeight_eq_one_of_le_five h1 h5]
        simp
    _ ≤ ∑ d ∈ Icc 1 n, Λ d * (chebWeight (n / d) : ℝ) := by
        refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun d _ _ => ?_
        exact mul_nonneg vonMangoldt_nonneg (by exact_mod_cast chebWeight_nonneg (n / d))

/-! ### Elementary Stirling bounds for `logFact` -/

lemma log_step_lower (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) - (k : ℝ) * Real.log k - 1 ≤
      Real.log (k + 1 : ℕ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hlog : Real.log (((k + 1 : ℕ) : ℝ) / k) ≤ ((k + 1 : ℕ) : ℝ) / k - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
  rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
  have hmul : (k : ℝ) * (Real.log (k + 1 : ℕ) - Real.log k) ≤ (k : ℝ) * (((k + 1 : ℕ) : ℝ) / k - 1) :=
    mul_le_mul_of_nonneg_left hlog hk_pos.le
  have hrhs : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / k - 1) = 1 := by
    field_simp
    push_cast
    ring
  rw [hrhs] at hmul
  push_cast at hmul ⊢
  linarith

lemma log_step_upper (k : ℕ) (hk : 1 ≤ k) :
    Real.log k ≤ ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) - (k : ℝ) * Real.log k - 1 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hlog : Real.log ((k : ℝ) / (k + 1 : ℕ)) ≤ (k : ℝ) / (k + 1 : ℕ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
  have hmul : ((k + 1 : ℕ) : ℝ) * (Real.log k - Real.log (k + 1 : ℕ)) ≤
      ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / (k + 1 : ℕ) - 1) :=
    mul_le_mul_of_nonneg_left hlog hk1_pos.le
  have hrhs : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / (k + 1 : ℕ) - 1) = -1 := by
    field_simp
    push_cast
    ring
  rw [hrhs] at hmul
  push_cast at hmul ⊢
  linarith

lemma logFact_ge_stirling (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ logFact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [logFact]
    · have hm1 : 1 ≤ m := by omega
      have hrec : logFact (m + 1) = logFact m + Real.log (m + 1 : ℕ) := by
        unfold logFact
        rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp)]
        ring
      rw [hrec]
      have hih := ih hm1
      have hstep := log_step_lower m hm1
      push_cast at hstep ⊢
      linarith

lemma logFact_le_stirling (n : ℕ) (hn : 1 ≤ n) :
    logFact n ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [logFact]
    · have hm1 : 1 ≤ m := by omega
      have hrec : logFact (m + 1) = logFact m + Real.log (m + 1 : ℕ) := by
        unfold logFact
        rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp)]
        ring
      rw [hrec]
      have hih := ih hm1
      have hstep := log_step_upper m hm1
      push_cast at hstep ⊢
      linarith

lemma xlogx_sub_le {m y : ℝ} (hm : 1 ≤ m) (hmy : m ≤ y) (hym : y ≤ m + 1) :
    0 ≤ (y * Real.log y - y) - (m * Real.log m - m) ∧
    (y * Real.log y - y) - (m * Real.log m - m) ≤ Real.log y := by
  have hm_pos : 0 < m := by linarith
  have hy_pos : 0 < y := by linarith
  constructor
  · have hlog : Real.log (m / y) ≤ m / y - 1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hy_pos)
    rw [Real.log_div hm_pos.ne' hy_pos.ne'] at hlog
    have hmul : y * (Real.log m - Real.log y) ≤ y * (m / y - 1) :=
      mul_le_mul_of_nonneg_left hlog hy_pos.le
    have hrhs : y * (m / y - 1) = m - y := by field_simp
    rw [hrhs] at hmul
    have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
    have h1 : 0 ≤ (y - m) * Real.log m := mul_nonneg (by linarith) hlm
    linarith
  · have hlog : Real.log (y / m) ≤ y / m - 1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hm_pos)
    rw [Real.log_div hy_pos.ne' hm_pos.ne'] at hlog
    have hmul : m * (Real.log y - Real.log m) ≤ m * (y / m - 1) :=
      mul_le_mul_of_nonneg_left hlog hm_pos.le
    have hrhs : m * (y / m - 1) = y - m := by field_simp
    rw [hrhs] at hmul
    have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have h1 : (y - m) * Real.log y ≤ Real.log y := by nlinarith
    linarith

lemma logFact_div_bounds (n a : ℕ) (ha : 1 ≤ a) (hna : a ≤ n) :
    let y : ℝ := (n : ℝ) / a
    |logFact (n / a) - (y * Real.log y - y)| ≤ Real.log n + 2 := by
  intro y
  have hm1 : 1 ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr (by linarith)
  have hm_real : (1 : ℝ) ≤ (n / a : ℕ) := by exact_mod_cast hm1
  have ha_pos : (0 : ℝ) < a := by positivity
  have hmy : ((n / a : ℕ) : ℝ) ≤ y := by
    rw [le_div_iff₀ ha_pos]
    exact_mod_cast Nat.div_mul_le_self n a
  have hym : y ≤ ((n / a : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ ha_pos]
    have hlt : n < (n / a + 1) * a := by
      have := Nat.lt_mul_div_succ n ha
      linarith
    exact_mod_cast hlt.le
  have hy_le_n : y ≤ n := div_le_self (by positivity) (by exact_mod_cast ha)
  have hy_ge_1 : 1 ≤ y := le_trans hm_real hmy
  have hlog_y_le : Real.log y ≤ Real.log n :=
    Real.log_le_log (by linarith) hy_le_n
  have hlog_m_le : Real.log (n / a : ℕ) ≤ Real.log n :=
    Real.log_le_log (by linarith) (hmy.trans hy_le_n)
  have hdiff := xlogx_sub_le hm_real hmy hym
  have hge := logFact_ge_stirling (n / a) hm1
  have hle := logFact_le_stirling (n / a) hm1
  rw [abs_le]
  constructor <;> linarith

lemma chebU_bounds (n : ℕ) (hn : 30 ≤ n) :
    chebA * n - 5 * Real.log n - 10 ≤ chebU n ∧
    chebU n ≤ chebA * n + 5 * Real.log n + 10 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1 := logFact_div_bounds n 1 (by norm_num) (by omega)
  have h2 := logFact_div_bounds n 2 (by norm_num) (by omega)
  have h3 := logFact_div_bounds n 3 (by norm_num) (by omega)
  have h5 := logFact_div_bounds n 5 (by norm_num) (by omega)
  have h30 := logFact_div_bounds n 30 (by norm_num) (by omega)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  rw [abs_le] at h1 h2 h3 h5 h30
  have hid : ((n : ℝ) * Real.log n - n)
      - (((n : ℝ) / 2) * Real.log ((n : ℝ) / 2) - (n : ℝ) / 2)
      - (((n : ℝ) / 3) * Real.log ((n : ℝ) / 3) - (n : ℝ) / 3)
      - (((n : ℝ) / 5) * Real.log ((n : ℝ) / 5) - (n : ℝ) / 5)
      + (((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30)
      = chebA * n := by
    rw [Real.log_div hn_pos.ne' (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div hn_pos.ne' (by norm_num : (3 : ℝ) ≠ 0),
        Real.log_div hn_pos.ne' (by norm_num : (5 : ℝ) ≠ 0),
        Real.log_div hn_pos.ne' (by norm_num : (30 : ℝ) ≠ 0)]
    unfold chebA
    ring
  unfold chebU
  constructor <;> linarith

lemma chebA_gt_three_fifths : (3 / 5 : ℝ) < chebA := by
  unfold chebA
  have h2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have h25 : Real.log 2 ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
  linarith

lemma chebA_lt_two : chebA < 2 := by
  unfold chebA
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h5 : Real.log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
  have h30 : 0 ≤ Real.log 30 := Real.log_nonneg (by norm_num)
  linarith

lemma log_le_div_two_hundred {x : ℝ} (hx : 6000 ≤ x) :
    5 * Real.log x + 10 ≤ x / 30 := by
  have hx_pos : 0 < x := by linarith
  have hlog : Real.log (x / 200) ≤ x / 200 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx_pos.ne' (by norm_num : (200 : ℝ) ≠ 0)] at hlog
  have hlog200 : Real.log 200 ≤ 8 * Real.log 2 := by
    have : (200 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
    calc Real.log 200 ≤ Real.log ((2 : ℝ) ^ (8 : ℕ)) := Real.log_le_log (by norm_num) this
      _ = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog2_lt : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith

lemma psi_ge_chebA (n : ℕ) (hn : 30 ≤ n) :
    chebA * n - 5 * Real.log n - 10 ≤ ψ n :=
  (chebU_bounds n hn).1.trans (chebU_le_psi n)

lemma psi_le_linear : ∃ C : ℝ, ∀ n : ℕ, ψ n ≤ (6 / 5 * chebA + 1 / 25) * n + C := by
  let C₀ : ℝ := max 0 (ψ (6000 : ℝ))
  refine ⟨C₀, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 6000
    · have hmono : ψ (n : ℝ) ≤ ψ (6000 : ℝ) := psi_mono (by exact_mod_cast hn)
      have hA : 0 ≤ 6 / 5 * chebA + 1 / 25 := by linarith [chebA_gt_three_fifths]
      have hmul : 0 ≤ (6 / 5 * chebA + 1 / 25) * n := mul_nonneg hA (by positivity)
      have hmax : ψ (6000 : ℝ) ≤ C₀ := le_max_right _ _
      linarith
    · push Not at hn
      have hdiv_lt : n / 6 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih (n / 6) hdiv_lt
      have hU := (chebU_bounds n (by omega)).2
      have hstep := psi_sub_psi_div_six_le_chebU n
      have hlog := log_le_div_two_hundred (x := (n : ℝ)) (by exact_mod_cast hn.le)
      have hdiv_le : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
        exact_mod_cast Nat.div_mul_le_self n 6
      have hA_pos : 0 ≤ 6 / 5 * chebA + 1 / 25 := by linarith [chebA_gt_three_fifths]
      have hmul_le : (6 / 5 * chebA + 1 / 25) * ((n / 6 : ℕ) : ℝ) ≤
          (6 / 5 * chebA + 1 / 25) * ((n : ℝ) / 6) :=
        mul_le_mul_of_nonneg_left hdiv_le hA_pos
      linarith

lemma sqrt_mul_log_le_linear {x : ℝ} (hx : 1 ≤ x) :
    √x * Real.log x ≤ 4 * x ^ ((3 : ℝ) / 4) := by
  have hx_pos : 0 < x := by linarith
  have h1 : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
  rw [Real.log_rpow hx_pos] at h1
  have hlog : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by linarith
  calc √x * Real.log x ≤ √x * (4 * x ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    _ = 4 * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4)) := by
        rw [Real.sqrt_eq_rpow]; ring
    _ = 4 * x ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hx_pos]; norm_num

/-- For all sufficiently large `n`, there exists a prime `p` with `n < p` and `3 * p < 4 * n`. -/
theorem exists_prime_in_four_thirds :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 3 * p < 4 * n := by
  obtain ⟨C, hC⟩ := psi_le_linear
  -- For `m = (4 * n - 1) / 3`, we show `θ m > θ n` for sufficiently large `n`.
  -- Choose `N₀` large enough that `(0.03) * n > 20 * n^(3/4) + 5 * log (2n) + 10 + |C| + 10`.
  have hA := chebA_gt_three_fifths
  -- Using `x^(3/4) ≤ x / 1000` for `x ≥ 1000^4 = 10^12`:
  let N₀ : ℕ := max (10 ^ 13) (Nat.ceil (100 * (|C| + 100)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_big : 10 ^ 13 ≤ n := le_trans (le_max_left _ _) hn
  have hn_C : 100 * (|C| + 100) ≤ (n : ℝ) := by
    have : Nat.ceil (100 * (|C| + 100)) ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  let m : ℕ := (4 * n - 1) / 3
  have hm_ge : (4 * (n : ℝ) - 4) / 3 ≤ m := by
    have h1 : 4 * n - 1 < 3 * (m + 1) := by
      have := Nat.lt_mul_div_succ (4 * n - 1) (by norm_num : 0 < 3)
      omega
    have h2 : (4 * n - 1 : ℝ) ≤ 3 * (m : ℝ) + 3 := by
      have : 4 * n - 1 ≤ 3 * m + 3 := by omega
      have hcast : ((4 * n - 1 : ℕ) : ℝ) ≤ ((3 * m + 3 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ 4 * n)] at hcast
      push_cast at hcast
      linarith
    linarith
  have hm_le : (m : ℝ) ≤ 4 * (n : ℝ) / 3 := by
    have h1 : 3 * m ≤ 4 * n - 1 := Nat.mul_div_le (4 * n - 1) 3
    have h2 : (3 * m : ℝ) ≤ 4 * n := by
      have : 3 * m ≤ 4 * n := by omega
      exact_mod_cast this
    linarith
  have hm_ge30 : 30 ≤ m := by omega
  have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hpsi_m := psi_ge_chebA m hm_ge30
  have htheta_m : ψ m - θ m ≤ 2 * √m * Real.log m := psi_sub_theta_le hm_pos
  have hpsi_n := hC n
  have htheta_n : θ n ≤ ψ n := theta_le_psi n
  -- Bound `√m * log m ≤ 4 * m^(3/4)` and `m^(3/4) ≤ m / 1000`
  have hm_big : (10 ^ 12 : ℝ) ≤ m := by
    have : (10 ^ 13 : ℝ) ≤ n := by exact_mod_cast hn_big
    linarith
  have hm_rpow : (m : ℝ) ^ ((3 : ℝ) / 4) ≤ (m : ℝ) / 1000 := by
    have h1 : (1000 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1000 : (1000 : ℝ) = ((10 ^ 12 : ℝ)) ^ ((1 : ℝ) / 4) := by
        have h12 : (10 ^ 12 : ℝ) = (1000 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [h12, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1000]
      exact Real.rpow_le_rpow (by positivity) hm_big (by norm_num)
    have hmul : (m : ℝ) ^ ((3 : ℝ) / 4) * 1000 ≤ (m : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < m)] at hmul
    norm_num at hmul
    linarith
  have hsqrt_log : 2 * √m * Real.log m ≤ 8 * ((m : ℝ) / 1000) := by
    have := sqrt_mul_log_le_linear hm_pos
    nlinarith
  have hC_le : C ≤ |C| := le_abs_self C
  have htheta_lt : θ n < θ m := by
    have hlog_m_tight : 5 * Real.log m + 10 ≤ (m : ℝ) / 1000 := by
      have h1 : Real.log ((m : ℝ) ^ ((1 : ℝ) / 4)) ≤ (m : ℝ) ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
      rw [Real.log_rpow (by linarith)] at h1
      have hlog4 : Real.log m ≤ 4 * (m : ℝ) ^ ((1 : ℝ) / 4) := by linarith
      have hm14 : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) / 10 ^ 9 := by
        have h34 : (10 ^ 9 : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 4) := by
          have h9 : (10 ^ 9 : ℝ) = ((10 ^ 12 : ℝ)) ^ ((3 : ℝ) / 4) := by
            have h12 : (10 ^ 12 : ℝ) = (1000 : ℝ) ^ (4 : ℝ) := by norm_num
            rw [h12, ← Real.rpow_mul (by norm_num)]
            norm_num
          rw [h9]
          exact Real.rpow_le_rpow (by positivity) hm_big (by norm_num)
        have hm' : (m : ℝ) ^ ((1 : ℝ) / 4) * (10 ^ 9 : ℝ) ≤
            (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left h34 (by positivity)
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < m)] at hm'
        norm_num at hm'
        linarith
      linarith
    have hAm : chebA * ((4 * (n : ℝ) - 4) / 3) ≤ chebA * m :=
      mul_le_mul_of_nonneg_left hm_ge (by linarith)
    have hAm_eq : chebA * ((4 * (n : ℝ) - 4) / 3) = (4 / 3) * (chebA * n) - (4 / 3) * chebA := by
      ring
    have hA_lt : chebA < 2 := chebA_lt_two
    have hAn : (3 / 5 : ℝ) * n ≤ chebA * n :=
      mul_le_mul_of_nonneg_right hA.le (by positivity)
    have hn_pos_real : (10 ^ 13 : ℝ) ≤ n := by exact_mod_cast hn_big
    linarith
  -- From `θ n < θ m`, extract a prime `p` with `n < p ≤ m`
  rw [theta_eq_sum_primesLE_log n, theta_eq_sum_primesLE_log m] at htheta_lt
  by_contra hno
  push Not at hno
  have hsub : Nat.primesLE m ⊆ Nat.primesLE n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_, hp.2⟩
    by_contra hgt
    push Not at hgt
    have h3p : 4 * n ≤ 3 * p := hno p hp.2 hgt
    have : 3 * m ≤ 4 * n - 1 := Nat.mul_div_le (4 * n - 1) 3
    omega
  have hle : ∑ p ∈ Nat.primesLE m, Real.log p ≤ ∑ p ∈ Nat.primesLE n, Real.log p :=
    sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
  linarith

end JSP000385
