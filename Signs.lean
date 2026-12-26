module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace BlockDepth

/-- A strengthened lower bound to absorb a negative binomial tail. -/
def Good (q u t g y : ℚ) : Prop :=
  0 ≤ g ∧ y ≤ (q+t)*g ∧ (u < t → (1-t)*y ≤ (q+t)*g)

theorem advance {q u t g y G Y : ℚ}
    (hq : 1 ≤ q) (hu : 1 ≤ u) (ht : 1 ≤ t) (h : Good q u t g y)
    (hy : (t+1)*Y = (t-u)*y)
    (hg : (q+(t+1))*G = (q*u+t)*g + Y) : Good q u (t+1) G Y := by
  obtain ⟨h0,h1,h2⟩ := h
  have hp : 0 < t+1 := by linarith
  have hQ : 0 < q+t := by linarith
  have hA : (q+t)*g ≤ (q*u+t)*g := by
    apply mul_le_mul_of_nonneg_right _ h0
    nlinarith
  have hn := (mul_nonneg hQ.le h0).trans hA
  have claim : 0 ≤ (q*u+t)*g + Y ∧
      (u < t+1 → (1-(t+1))*Y ≤ (q*u+t)*g + Y) := by
    by_cases hy0 : 0 ≤ Y
    · exact ⟨add_nonneg hn hy0,fun _ =>
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy0).trans (add_nonneg hn hy0)⟩
    have hY : (t-u)*y < 0 := hy ▸ mul_neg_of_pos_of_neg hp (lt_of_not_ge hy0)
    by_cases hi : u < t+1
    · have hh : -(t+1)*Y ≤ (q*u+t)*g := by
        by_cases hu' : u < t
        · have hy' : y ≤ 0 := by
            by_contra! hyp
            exact (mul_pos (by linarith : 0 < t-u) hyp).not_gt hY
          have aux := mul_le_mul_of_nonpos_right
            (show u-t ≥ 1-t by linarith) hy'
          linarith [h2 hu']
        · have hy' : 0 ≤ y := by
            by_contra! hyp
            exact (mul_nonneg_of_nonpos_of_nonpos (by linarith : t-u ≤ 0) hyp.le).not_gt hY
          linarith [mul_le_mul_of_nonneg_right (show u-t ≤ 1 by linarith) hy']
      constructor
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by linarith) (le_of_not_ge hy0)]
      · intro
        linarith
    · refine ⟨?_, fun hi' => (hi hi').elim⟩
      have aux : (u-t)*(q+t) ≤ (t+1)*(q*u+t) := by
        have e : 0 ≤ q*u - u := by nlinarith
        nlinarith [mul_nonneg (show 0 ≤ t by linarith) e]
      have r1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ u-t by linarith)
      have r2 := mul_le_mul_of_nonneg_right aux h0
      apply le_of_mul_le_mul_left _ hp
      linarith
  exact ⟨nonneg_of_mul_nonneg_right (hg.symm ▸ claim.1) (by linarith : 0 < q+(t+1)),
    by linarith, fun e => by linarith [claim.2 e]⟩

end BlockDepth
