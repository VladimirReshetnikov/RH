import OAI.NumberTheory.DirichletL.Nonvanishing

/-! Check the statement of OpenAI's quasi-Riemann hypothesis against Mathlib's zeta function. -/

example {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) : riemannZeta s ≠ 0 :=
  OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs

#print axioms OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re
