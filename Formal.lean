module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor

@[expose] public section

noncomputable section
namespace BlockDepth
open PowerSeries
abbrev S := PowerSeries ℚ

/-- The differential operator z(1-z) f' + (q-vz) f. -/
def op (q v : ℚ) (f : S) : S :=
  X * derivative f - X * (X * derivative f) + C q * f - X * (C v * f)

theorem op_base (q v : ℚ) (f : S) : constantCoeff (op q v f) = q * constantCoeff f := by
  simp [op]

theorem op_coeff (q v : ℚ) (f : S) (k : ℕ) :
    coeff (k+1) (op q v f) = (q+(k+1:ℚ))*coeff (k+1) f - (v+k)*coeff k f := by
  simp only [op,map_sub,map_add,coeff_succ_X_mul,coeff_C_mul,coeff_derivative]
  cases k with
  | zero => simp only [coeff_zero_X_mul,Nat.cast_zero]; ring
  | succ k => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]; ring

theorem op_prod (q v w : ℚ) (f g : S) :
    op q (v+w) (f*g) = op q v f*g + f*op 0 w g := by
  unfold op
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_zero]
  ring

def bc (u : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (k-u)*bc u k/(k+1)

def B (u : ℚ) : S := mk (bc u)

@[simp] theorem B_zero (u : ℚ) : constantCoeff (B u) = 1 := by
  rw [B,constantCoeff_mk,bc]

theorem B_rec (u : ℚ) (k : ℕ) :
    (k+1:ℚ)*coeff (k+1) (B u) = (k-u)*coeff k (B u) := by
  simp only [B,coeff_mk,bc]
  field_simp

theorem B_op (u : ℚ) : op 0 (-u) (B u) = 0 := by
  ext k
  cases k with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,op_base,zero_mul,map_zero]
  | succ k => rw [op_coeff,map_zero]; linarith [B_rec u k]

theorem unique (u : ℚ) (f : S) (hf : op 0 (-u) f = 0) (h0 : constantCoeff f = 1) :
    f = B u := by
  ext k
  induction k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,h0]
  | succ k ih =>
    have e := congrArg (coeff (k+1)) hf
    rw [op_coeff,map_zero,ih] at e
    apply mul_left_cancel₀ (by positivity : (k+1:ℚ) ≠ 0)
    linarith [B_rec u k]

theorem B_add (u v : ℚ) : B (u+v) = B u * B v := by
  symm
  apply unique
  · rw [neg_add,op_prod,B_op,B_op,zero_mul,mul_zero,add_zero]
  · simp

theorem B_one : B 1 = 1-X := by
  symm
  apply unique
  · simp only [op,map_sub,derivative_one,derivative_X,map_zero,map_neg,map_one]
    ring
  · simp

theorem B_nat (d : ℕ) : B d = (1-X)^d := by
  induction d with
  | zero =>
    rw [Nat.cast_zero,pow_zero]
    symm
    apply unique
    · simp [op]
    · simp
  | succ d ih => rw [Nat.cast_succ,B_add,B_one,ih,pow_succ]



def PositiveSeries (f : S) : Prop := ∀ k, 0 ≤ coeff k f

theorem PositiveSeries.mul {f g : S} (hf : PositiveSeries f)
    (hg : PositiveSeries g) : PositiveSeries (f*g) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

theorem B_nonneg {v : ℚ} (hv : v ≤ 0) : PositiveSeries (B v) := by
  intro k
  induction k with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,B_zero]; exact zero_le_one
  | succ k ih =>
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (k+1:ℚ))
    rw [B_rec]
    exact mul_nonneg (sub_nonneg.mpr (hv.trans (Nat.cast_nonneg _))) ih

theorem first (f g : S) :
    coeff 1 (f*g) = constantCoeff f*coeff 1 g + coeff 1 f*constantCoeff g := by
  rw [coeff_mul]
  simp [Finset.Nat.sum_antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

theorem B_first (u : ℚ) : coeff 1 (B u) = -u := by
  have e := B_rec u 0
  simpa [coeff_zero_eq_constantCoeff_apply] using e

/-- Coefficients of the Hilbert series of the d-th power in n variables,
after factoring out the initial monomial of degree d. -/
def tailSeries (n d : ℕ) : S :=
  mk fun k => (((n-1)+(d+k)).choose (d+k) : ℚ)

theorem tail_positive (n d : ℕ) : 0 < constantCoeff (tailSeries n d) := by
  rw [tailSeries, constantCoeff_mk]
  exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)

theorem tail_op {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    op d ((n:ℚ)+d) (tailSeries n d) = C ((d:ℚ)*constantCoeff (tailSeries n d)) := by
  ext k
  cases k with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,op_base,coeff_zero_C]
  | succ k =>
    rw [op_coeff,coeff_succ_C]
    simp only [tailSeries,coeff_mk]
    have e := Nat.add_one_mul_choose_eq ((n-1)+(d+k)) (d+k)
    rw [← Nat.add_assoc d k 1, ← Nat.add_assoc (n-1) (d+k) 1]
    have he := congrArg (fun x : ℕ => (x : ℚ)) e
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn] at he
    linarith

end BlockDepth
