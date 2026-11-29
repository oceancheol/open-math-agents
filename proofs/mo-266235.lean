import OMAStatements.S_mo_266235
import Mathlib

-- Problem: mo-266235, does the Bochner mean minimize the integral of the squared distance in a Banach space
-- Upstream: formal-conjectures statements/mo-266235.lean:0 (declaration OMA.S_mo_266235.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the statement asserts that in every Banach space the mean of a map
-- minimizes the integral of the squared distance. That holds in Hilbert spaces and fails in
-- general; this is a standard fact, and the MathOverflow question 266235 (no answer in the thread)
-- asks exactly whether it is true. No new result is claimed.
--
-- Counterexample. X = Fin 3 with the counting measure, Y = the plane with the maximum norm,
-- f = ((1, 0), (0, 1), (-1, -1)). The mean is 0 and the sum of the squared distances to 0 is 3,
-- while for y = (1/3, 1/3) the distances are 2/3, 2/3, 4/3 and the sum of squares is 24/9 < 3.

namespace OMA.MO266235

/-- Three points of the plane with the maximum norm whose mean is the origin. -/
noncomputable def f : Fin 3 → ℝ × ℝ := ![(1, 0), (0, 1), (-1, -1)]

theorem sum_f : ∑ x : Fin 3, f x = 0 := by
  rw [Fin.sum_univ_three]
  simp [f]

theorem lhs_value : ∑ x : Fin 3, ‖f x - (0 : ℝ × ℝ)‖ ^ 2 = 3 := by
  rw [Fin.sum_univ_three]
  simp [f, Prod.norm_def]
  norm_num

theorem rhs_value : ∑ x : Fin 3, ‖f x - ((1 / 3 : ℝ), (1 / 3 : ℝ))‖ ^ 2 = 24 / 9 := by
  rw [Fin.sum_univ_three]
  have h1 : ‖((1 : ℝ) - 1 / 3, (0 : ℝ) - 1 / 3)‖ = 2 / 3 := by
    rw [Prod.norm_def]
    norm_num [abs_of_pos, abs_of_neg]
  have h2 : ‖((0 : ℝ) - 1 / 3, (1 : ℝ) - 1 / 3)‖ = 2 / 3 := by
    rw [Prod.norm_def]
    norm_num [abs_of_pos, abs_of_neg]
  have h3 : ‖((-1 : ℝ) - 1 / 3, (-1 : ℝ) - 1 / 3)‖ = 4 / 3 := by
    rw [Prod.norm_def]
    norm_num [abs_of_pos, abs_of_neg]
  have e0 : f 0 - ((1 / 3 : ℝ), (1 / 3 : ℝ)) = ((1 : ℝ) - 1 / 3, (0 : ℝ) - 1 / 3) := by
    simp [f]
  have e1 : f 1 - ((1 / 3 : ℝ), (1 / 3 : ℝ)) = ((0 : ℝ) - 1 / 3, (1 : ℝ) - 1 / 3) := by
    simp [f]
  have e2 : f 2 - ((1 / 3 : ℝ), (1 / 3 : ℝ)) = ((-1 : ℝ) - 1 / 3, (-1 : ℝ) - 1 / 3) := by
    simp [f]
  rw [e0, e1, e2, h1, h2, h3]
  norm_num

end OMA.MO266235

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266235.main) := by
  intro h
  have key := h (Fin 3) (ℝ × ℝ) MeasureTheory.Measure.count OMA.MO266235.f
    MeasureTheory.Integrable.of_finite MeasureTheory.MemLp.of_discrete ((1 / 3 : ℝ), (1 / 3 : ℝ))
  rw [MeasureTheory.integral_count, MeasureTheory.integral_count, MeasureTheory.integral_count,
    OMA.MO266235.sum_f, smul_zero, OMA.MO266235.lhs_value, OMA.MO266235.rhs_value] at key
  norm_num at key
