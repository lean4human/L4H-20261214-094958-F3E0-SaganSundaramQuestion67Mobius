import Target
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Factorial.BigOperators

open scoped BigOperators
open Polynomial

theorem fuss_denominator_dvd_choose (q k : ℕ) (positive : 1 ≤ q) :
    (q-1)*k+1 ∣ (q*k).choose k := by
  cases k with
  | zero => simp
  | succ k =>
    let D := (q-1)*(k+1)+1
    have qsplit : q = (q-1)+1 := by omega
    have balance : q * (k+1) - k = D := by
      dsimp [D]
      conv_lhs => rw [qsplit, Nat.add_mul, one_mul]
      omega
    have h := Nat.choose_succ_right_eq (q*(k+1)) k
    rw [balance] at h
    have divides : D ∣ ((q*(k+1)).choose (k+1)) * (k+1) :=
      ⟨(q*(k+1)).choose k, h.trans (Nat.mul_comm _ _)⟩
    have coprime : D.Coprime (k+1) := by
      dsimp [D]
      rw [Nat.add_comm, Nat.mul_comm (q-1), Nat.coprime_add_mul_left_left]
      simp
    exact coprime.dvd_of_dvd_mul_right divides

private noncomputable def fussPolynomial (q m : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range (m-1), (C ((q-1 : ℕ) : ℚ) * X + C ((i+2 : ℕ) : ℚ))

private theorem fussPolynomial_degree_lt (q m : ℕ) (positive : 0 < m) :
    (fussPolynomial q m).natDegree < m := by
  unfold fussPolynomial
  have each (i : ℕ) : (C ((q-1 : ℕ) : ℚ) * X + C ((i+2 : ℕ) : ℚ)).natDegree ≤ 1 := by
    calc
      _ ≤ max (C ((q-1 : ℕ) : ℚ) * X).natDegree (C ((i+2 : ℕ) : ℚ)).natDegree :=
        natDegree_add_le _ _
      _ ≤ 1 := by
        simp only [natDegree_C, max_zero]
        simpa using natDegree_C_mul_X_pow_le ((q-1 : ℕ) : ℚ) 1
  calc
    (∏ i ∈ Finset.range (m-1), (C ((q-1 : ℕ) : ℚ) * X + C ((i+2 : ℕ) : ℚ))).natDegree ≤
      ∑ i ∈ Finset.range (m-1),
        (C ((q-1 : ℕ) : ℚ) * X + C ((i+2 : ℕ) : ℚ)).natDegree := natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ Finset.range (m-1), (1 : ℕ) :=
      Finset.sum_le_sum (f := fun i =>
        (C ((q-1 : ℕ) : ℚ) * X + C ((i+2 : ℕ) : ℚ)).natDegree) (fun i _ => each i)
    _ < m := by simp; omega

private theorem fussPolynomial_eval (q m k : ℕ) :
    (fussPolynomial q m).eval (k : ℚ) =
      ((((q-1)*k+2).ascFactorial (m-1) : ℕ) : ℚ) := by
  rw [fussPolynomial, eval_prod, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp
  ring

private theorem cast_nat_div_of_dvd {x y : ℕ} (pos : 0 < y) (divides : y ∣ x) :
    ((x/y : ℕ) : ℚ) = (x : ℚ) / y := by
  have yNe : (y : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt pos)
  apply (eq_div_iff yNe).mpr
  exact_mod_cast Nat.div_mul_cancel divides

private theorem choose_as_rat_factorials {n k : ℕ} (le : k ≤ n) :
    ((n.choose k : ℕ) : ℚ) = (n.factorial : ℚ) /
      ((k.factorial : ℚ) * ((n-k).factorial : ℚ)) := by
  apply (eq_div_iff (by positivity)).mpr
  have product := Nat.choose_mul_factorial_mul_factorial le
  exact_mod_cast (by simpa only [mul_assoc] using product)

private theorem fuss_weight_polynomial (q m k : ℕ) (hq : 1 ≤ q) (hm : 0 < m) (hk : k ≤ m) :
    (((m + (q-1)*k).choose (q*k) : ℕ) : ℚ) *
      ((saganSundaram67Factor q k : ℤ) : ℚ) =
    (-1 : ℚ)^k * (m.choose k : ℚ) *
      (fussPolynomial q m).eval (k : ℚ) / (m.factorial : ℚ) := by
  let D := (q-1)*k
  have qsplit : q*k = D+k := by
    have qEq : q = (q-1)+1 := by omega
    calc
      q*k = ((q-1)+1)*k := congrArg (· * k) qEq
      _ = D+k := by simp [D, Nat.add_mul]
  have leftSub : (m+D)-q*k = m-k := by omega
  have rightSub : q*k-k = D := by omega
  have dd : 0 < D+1 := by omega
  have denom_dvd : D+1 ∣ (q*k).choose k := fuss_denominator_dvd_choose q k hq
  have factorQ : ((saganSundaram67Factor q k : ℤ) : ℚ) =
      (-1 : ℚ)^k * ((q*k).choose k : ℚ) / ((D+1 : ℕ) : ℚ) := by
    unfold saganSundaram67Factor
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [show ((Int.ofNat ((q*k).choose k / ((q-1)*k+1)) : ℤ) : ℚ) =
      (((q*k).choose k / ((q-1)*k+1) : ℕ) : ℚ) from Int.cast_natCast _]
    change (-1 : ℚ)^k * (((q*k).choose k / (D+1) : ℕ) : ℚ) =
      (-1 : ℚ)^k * ((q*k).choose k : ℚ) / ((D+1 : ℕ) : ℚ)
    rw [cast_nat_div_of_dvd dd denom_dvd]
    ring
  have factorialProduct : ((D+1).factorial : ℚ) *
      (fussPolynomial q m).eval (k : ℚ) = ((m+D).factorial : ℚ) := by
    rw [fussPolynomial_eval]
    exact_mod_cast (show (D+1).factorial * ((D+2).ascFactorial (m-1)) =
        (m+D).factorial from by
      rw [Nat.factorial_mul_ascFactorial, show D+1+(m-1) = m+D by omega])
  have factorialSucc : ((D+1).factorial : ℚ) = ((D+1 : ℕ) : ℚ) * (D.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_succ D
  rw [factorQ, choose_as_rat_factorials (show q*k ≤ m+D by omega),
    choose_as_rat_factorials (show k ≤ q*k by omega), choose_as_rat_factorials hk, leftSub, rightSub]
  rw [← factorialProduct, factorialSucc]
  field_simp


theorem fuss_interval_cancellation (q m : ℕ) (hq : 1 ≤ q) :
    (∑ k ∈ Finset.range (m+1),
      ((m + (q-1)*k).choose (q*k) : ℤ) * saganSundaram67Factor q k) =
        if m = 0 then 1 else 0 := by
  by_cases zero : m = 0
  · subst m
    simp [saganSundaram67Factor]
  rw [ite_eq_right zero]
  have hm : 0 < m := Nat.pos_of_ne_zero zero
  let P := fussPolynomial q m
  have diffZero := congrFun
    (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) (fussPolynomial_degree_lt q m hm)) (0 : ℚ)
  have cancellation :
      (∑ k ∈ Finset.range (m+1), ((-1 : ℚ)^(m-k) * (m.choose k : ℚ)) * P.eval (k : ℚ)) = 0 := by
    rw [fwdDiff_iter_eq_sum_shift] at diffZero
    simpa only [zero_add, nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, Pi.zero_apply] using diffZero
  have signs (k : ℕ) (hk : k ≤ m) : (-1 : ℚ)^m * (-1)^(m-k) = (-1)^k := by
    have twice : (-1 : ℚ)^(m-k) * (-1)^(m-k) = 1 := by rw [← mul_pow]; simp
    have splitPower : (-1 : ℚ)^m = (-1)^(m-k) * (-1)^k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    nth_rw 1 [splitPower]
    calc
      _ = ((-1 : ℚ)^(m-k) * (-1)^(m-k)) * (-1)^k := by ring
      _ = _ := by rw [twice, one_mul]
  have weightedZero :
      (∑ k ∈ Finset.range (m+1), (-1 : ℚ)^k * (m.choose k : ℚ) * P.eval (k : ℚ)) = 0 := by
    calc
      _ = (-1 : ℚ)^m * ∑ k ∈ Finset.range (m+1),
          ((-1 : ℚ)^(m-k) * (m.choose k : ℚ)) * P.eval (k : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [← signs k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
        ring
      _ = 0 := by rw [cancellation, mul_zero]
  have rational :
      (∑ k ∈ Finset.range (m+1), ((m + (q-1)*k).choose (q*k) : ℚ) *
        ((saganSundaram67Factor q k : ℤ) : ℚ)) = 0 := by
    calc
      _ = ∑ k ∈ Finset.range (m+1),
          (-1 : ℚ)^k * (m.choose k : ℚ) * P.eval (k : ℚ) / (m.factorial : ℚ) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact fuss_weight_polynomial q m k hq hm (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = 0 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, weightedZero, zero_mul]
  exact_mod_cast rational
