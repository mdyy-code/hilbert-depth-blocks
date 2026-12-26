module

public import Factor

@[expose] public section

/-! # Hilbert depth on disjoint blocks

The precise numerical criterion is formalized for the Hilbert series
given by stars and bars in each block. No depth or module theory is
assumed by these inequalities. See Hilbert.pdf for the translation via
Uliczka's theorem, and for the additional Borel result.
-/

noncomputable section
namespace BlockDepth
open PowerSeries

structure Block where
  n : ℕ
  d : ℕ
  size : 1 ≤ n
  power : 1 ≤ d

def mass (l : List Block) : ℚ := (l.map fun b => weight b.n b.d).sum
def start (l : List Block) : ℕ := (l.map fun b => b.d).sum
def core (l : List Block) : S := (l.map fun b => tailSeries b.n b.d).prod
def hilbert (l : List Block) : S := core l * X ^ start l

theorem mass_pos (l : List Block) : 0 ≤ mass l := by
  induction l with
  | nil => simp [mass]
  | cons b l ih =>
    have e := weight_ge b.size b.d
    exact add_nonneg ((show (0:ℚ) ≤ 1 by decide).trans e) ih

theorem starts_positive (l : List Block) : 0 < constantCoeff (core l) := by
  induction l with
  | nil => simp [core]
  | cons b l ih =>
    change 0 < constantCoeff (tailSeries b.n b.d * core l)
    rw [map_mul]
    exact mul_pos (tail_positive _ _) ih

theorem budget (l : List Block) :
    coeff 1 (core l) = mass l * constantCoeff (core l) := by
  induction l with
  | nil => simp [core,mass,coeff_one]
  | cons b l ih =>
    change coeff 1 (tailSeries b.n b.d * core l) =
      (weight b.n b.d + mass l) * constantCoeff (tailSeries b.n b.d * core l)
    rw [first,tail_first b.size,ih,map_mul]
    ring

theorem all_blocks (l : List Block) : PositiveSeries (core l * B (mass l)) := by
  induction l with
  | nil =>
    change PositiveSeries (1 * B 0)
    rw [one_mul]
    exact B_nonneg le_rfl
  | cons b l ih =>
    change PositiveSeries ((tailSeries b.n b.d * core l) * B (weight b.n b.d + mass l))
    rw [B_add,mul_mul_mul_comm]
    exact (factor_nonneg b.size b.power).mul ih

theorem shifted_nonneg_iff (s : S) (m : ℕ) :
    PositiveSeries (s * X^m) ↔ PositiveSeries s := by
  constructor
  · intro h k
    simpa only [coeff_mul_X_pow] using h (k+m)
  · intro h
    apply h.mul
    intro k
    rw [coeff_X_pow]
    split <;> simp

/-- All rational exponents are allowed. Equality is attained at the threshold. -/
theorem fractional_criterion (l : List Block) (p : ℚ) :
    PositiveSeries (hilbert l * B p) ↔ p ≤ mass l := by
  rw [hilbert,mul_right_comm, shifted_nonneg_iff]
  constructor
  · intro h
    have a := h 1
    rw [first, B_zero,B_first,budget] at a
    apply le_of_mul_le_mul_right _ (starts_positive l)
    linarith
  · intro h
    rw [show p = mass l + (p-mass l) by ring, B_add, ← mul_assoc]
    exact (all_blocks l).mul (B_nonneg (sub_nonpos.mpr h))

theorem powers_criterion (l : List Block) (p : ℕ) :
    PositiveSeries ((1-X)^p * hilbert l) ↔ p ≤ ⌊mass l⌋₊ := by
  rw [mul_comm, ← B_nat, fractional_criterion]
  exact ⟨Nat.le_floor, fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le (mass_pos l))⟩

theorem powers_depth (l : List Block) :
    IsGreatest {p : ℕ | PositiveSeries ((1-X)^p * hilbert l)} ⌊mass l⌋₊ := by
  exact ⟨(powers_criterion _ _).mpr le_rfl, fun p hp => (powers_criterion _ _).mp hp⟩

theorem ones_mass (l : List Block) (hl : ∀ b ∈ l, b.d = 1) :
    mass l = (((l.map Block.n).sum : ℕ) + (l.length:ℚ))/2 := by
  induction l with
  | nil => simp [mass]
  | cons b l ih =>
    have hd := hl b (by simp)
    have ht := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    change weight b.n b.d + mass l = _
    rw [ht,hd]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_succ,weight]
    ring

/-- The coefficient form of Balanescu and Cimpoeas, Conjecture 3.4. -/
theorem conjecture34 (l : List Block) (hl : ∀ b ∈ l, b.d = 1) :
    IsGreatest {p : ℕ | PositiveSeries ((1-X)^p * hilbert l)}
      ⌊(((l.map Block.n).sum : ℕ) + (l.length:ℚ))/2⌋₊ := by
  rw [← ones_mass l hl]
  exact powers_depth l

#print axioms factor_nonneg
#print axioms fractional_criterion
#print axioms powers_criterion
#print axioms powers_depth
#print axioms conjecture34
end BlockDepth
