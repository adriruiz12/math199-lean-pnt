
noncomputable def eps_0 (x : ℝ) : ℝ :=
  sqrt (8 / (17 * π)) * sqrt (sqrt (log x / 6.455)) * exp (-sqrt (log x / 6.455))
