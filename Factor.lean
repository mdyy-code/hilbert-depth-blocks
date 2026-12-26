module

public import Formal
public import Signs
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace BlockDepth
open PowerSeries

def weight (n d : ℕ) : ℚ := ((n:ℚ)+d)/(d+1)

theorem weight_eq (n d : ℕ) : ((d:ℚ)+1)*weight n d = (n:ℚ)+d := by
  unfold weight
  field_simp

theorem weight_ge {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : 1 ≤ weight n d := by
  rw [weight, le_div_iff₀ (by positivity)]
  have h : (1:ℚ) ≤ n := by exact_mod_cast hn
  linarith

theorem factor_rec {n d : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((d:ℚ)+(k+1:ℚ))*coeff (k+1) (tailSeries n d * B (weight n d)) =
    ((d:ℚ)*weight n d + k)*coeff k (tailSeries n d * B (weight n d)) +
    ((d:ℚ)*constantCoeff (tailSeries n d))*coeff (k+1) (B (weight n d)) := by
  have r := op_prod d ((n:ℚ)+d) (-(weight n d)) (tailSeries n d) (B (weight n d))
  rw [B_op,mul_zero,add_zero,tail_op hn] at r
  have w : (n:ℚ)+d + -(weight n d) = (d:ℚ)*weight n d := by
    linarith [weight_eq n d]
  rw [w] at r
  have s := congrArg (coeff (k+1)) r
  rw [op_coeff,coeff_C_mul] at s
  linarith

theorem centered_first {n d : ℕ} (hn : 1 ≤ n) :
    coeff 1 (tailSeries n d * B (weight n d)) = 0 := by
  have e := factor_rec (d:=d) hn 0
  simp only [Nat.cast_zero,zero_add,add_zero,coeff_zero_eq_constantCoeff_apply,
      map_mul,B_zero,mul_one,B_first] at e
  apply mul_left_cancel₀ (by positivity : (d:ℚ)+1 ≠ 0)
  linarith

theorem tail_first {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    coeff 1 (tailSeries n d) = weight n d * constantCoeff (tailSeries n d) := by
  have e := centered_first (d:=d) hn
  rw [first,B_zero,B_first] at e
  linarith

theorem factor_good {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (k : ℕ) :
    Good d (weight n d) (k+1:ℚ)
      (coeff (k+1) (tailSeries n d * B (weight n d)))
      ((d*constantCoeff (tailSeries n d))*coeff (k+1) (B (weight n d))) := by
  have hq : (1:ℚ) ≤ d := by exact_mod_cast hd
  have hu := weight_ge hn d
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_add,centered_first hn,B_first]
    have a := tail_positive n d
    have h := mul_nonneg (mul_nonneg (show 0 ≤ (d:ℚ) by linarith) a.le)
      (show 0 ≤ weight n d by linarith)
    exact ⟨le_rfl, by linarith, fun _ => by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ]
    apply advance hq hu (by simp) ih
    · have e := B_rec (weight n d) (k+1)
      rw [Nat.cast_succ] at e
      linear_combination ((d:ℚ)*constantCoeff (tailSeries n d)) * e
    · have e := factor_rec (d:=d) hn (k+1)
      rw [Nat.cast_succ] at e
      exact e

theorem factor_nonneg {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    PositiveSeries (tailSeries n d * B (weight n d)) := by
  intro k
  cases k with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,map_mul,B_zero,mul_one]; exact (tail_positive n d).le
  | succ k => exact (factor_good hn hd k).1

#print axioms factor_nonneg
end BlockDepth
