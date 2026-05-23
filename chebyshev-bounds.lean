--////

noncomputable def e (x : ℝ) : ℝ :=
  (T x - (x * log x - x + 1))

lemma lemma_1 (x : ℝ) : T x = x * log x - x + 1 + (e x) := by
  unfold e
  ring

lemma lemma_2 (x : ℝ) (hx : 1 ≤ x) : |e x| ≤ log x := by
  rw [abs_le]
  unfold e
  constructor <;> linarith [T.ge x hx, T.le x hx]

lemma lemma_3 (x : ℝ) :
    U x = ν.sum (fun m w ↦ w * ((x / m) * (log (x / m)))) -- “sumar, para cada m en el soporte de ν, el término w * (x/m)”.
          - ν.sum (fun m w ↦ w * (x / m))
          + ν.sum (fun _m w ↦ w) -- Why the warning?
          + ν.sum (fun m w ↦ w * e (x / m)) := by
  -- Expand U, then expand T(x/m) via lemma_1 and distribute
  unfold U
  -- Turn `Finsupp.sum` into a finite sum over support so we can use `Finset` algebra
  simp [Finsupp.sum, lemma_1, sub_eq_add_neg, add_mul, mul_comm, Finset.sum_add_distrib]

lemma lemma_4 (x : ℝ) (hx : 0 < x) : -- Is it valid to take this assumption? Problem with logarithms if not -> Sí es válido. De hecho, 30<\x
    ν.sum (fun m w ↦ w * ((x / m) * log (x / m))) = a * x := by
  have hx0 : x ≠ 0 := ne_of_gt hx --ne_of_gt turns a strict inequality into a “not equal” statement
  -- expand both sides
  rw [ν, -- w/ repeat maybe?
    -- Split the sum over an addition inside ν: (f+g).sum φ = f.sum φ + g.sum φ
    Finsupp.sum_add_index (by simp) (by intros; ring),
    -- Split the sum over a subtraction inside ν: (f-g).sum φ = f.sum φ - g.sum φ
    Finsupp.sum_sub_index (by intros; ring),
    -- Keep opening the nested subtractions
    Finsupp.sum_sub_index (by intros; ring),
    -- Keep opening the nested subtractions
    Finsupp.sum_sub_index (by intros; ring)]
  -- Expand a, and inside a expand ν as well, so both sides become comparable explicit expressions
  rw [a, ν,
  -- Open the addition in ν (inside a).
    Finsupp.sum_add_index (by simp) (by intros; ring),
    -- Open the nested subtractions in ν (inside a).
    Finsupp.sum_sub_index (by intros; ring),
    Finsupp.sum_sub_index (by intros; ring),
    Finsupp.sum_sub_index (by intros; ring)]
  -- rewrite all `log (x / n)` and finish
  -- Prove denominators are nonzero
--  have h2  : (2 : ℝ)  ≠ 0 := by norm_num
--  have h3  : (3 : ℝ)  ≠ 0 := by norm_num
--  have h5  : (5 : ℝ)  ≠ 0 := by norm_num
--  have h30 : (30 : ℝ) ≠ 0 := by norm_num
  -- Simplify:
  --  - rewrite subtractions as additions of negatives (`sub_eq_add_neg`),
  --  - rewrite log(x/n) as log x - log n using `Real.log_div` (needs hx0 and hn≠0),
  --  - simplify the resulting expression.
  simp [sub_eq_add_neg,
    Real.log_div hx0] -- , Real.log_div hx0 h3, Real.log_div hx0 h5, Real.log_div hx0 h30]
  ring

/-- Lemma 5 (linear term cancels): `∑ ν(m) * (x/m) = 0`. -/
lemma lemma_5 (x : ℝ) :
    ν.sum (fun m w ↦ w * (x / m)) = 0 := by
  -- Expand ν into the explicit 5-term linear combination
  rw [ν,
  -- Open the addition inside ν
    Finsupp.sum_add_index (by simp) (by intros; ring),
    -- Open the nested subtractions
    Finsupp.sum_sub_index (by intros; ring),
    Finsupp.sum_sub_index (by intros; ring),
    Finsupp.sum_sub_index (by intros; ring)]
  -- Reduce the sums over `single` and rewrite divisions
  simp [div_eq_mul_inv, sub_eq_add_neg]
  -- Now it is a pure numerical identity: x - x/2 - x/3 - x/5 + x/30 = 0
  ring_nf

/-- Lemma 6: the total weight of ν is -1. -/
lemma lemma_6 : ν.sum (fun _ w ↦ w) = (-1 : ℝ) := by -- Why this warning? I have copied the above demos
  -- Expand ν into the 5-term combination of `single`
  rw [ν,
    Finsupp.sum_add_index (by simp) (by intros; ring),
    Finsupp.sum_sub_index (by intros; simp),
    Finsupp.sum_sub_index (by intros; simp),
    Finsupp.sum_sub_index (by intros; simp)]
  -- Now it is just arithmetic: 1 - 1 - 1 - 1 + 1 = -1
  simp

lemma Finsupp.abs_sum_le (A : Type*) (ν : A →₀ ℝ) (g : A → ℝ → ℝ) : |ν.sum g| ≤ ν.sum |g| := by
  simp_rw [Finsupp.sum.eq_1]
  exact Finset.abs_sum_le_sum_abs (fun i ↦ g i (ν i)) ν.support




@[blueprint
  "U-bounds"
  (title := "Bounds for $U$")
  (statement := /-- For $x \geq 30$, we have $|U(x) - ax| \leq 5\log x - 5$. -/)
  (proof := /-- Use Lemma \ref{cheby-T-upper}, Lemma \ref{cheby-T-lower}, the definition of $a$, and the triangle inequality, also using that $\log(2)+\log(3)+\log(5)+\log(30) \geq 6$. -/)
  (latexEnv := "lemma")
  (discussion := 840)]
theorem U_bound (x : ℝ) (hx : 30 ≤ x) : |U x - a * x| ≤ 5 * log x - 5 := by

-- 1. We express U(x) as in Lemma 3.
  rw [lemma_3]

-- 2. We rewrite the logarithmic term \sum (...) \log(x/m) as \sum (...) (\log x - \sum (...) \log m). Also distribute the result
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx -- How to avoid adding an extra assumption?
  -- rewrite the big log term
  rw [lemma_4 x hxpos]
  -- now the a*x cancels with the "- a*x" in |U x - a*x| -> Step 4
  ring_nf

-- 3. We use Lemma 5 to cancel the terms involving \nu(m)/m.
  have hlin : ν.sum (fun m w ↦ x * w * (↑m)⁻¹) = 0 := by
    -- lemma_5 gives: ν.sum (fun m w ↦ w * (x / m)) = 0
    -- rewrite x/m as x * m⁻¹ and commute/associate multiplications
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (lemma_5 x)
  -- now use it in the goal (it occurs with a minus sign)
  rw [hlin] -- Is there a way to avoid adding this extra assumption and just apply it? Difference between simp and rw?
  ring_nf -- This way, w/o simp, the -5 stays on the rhs

-- 4. We use Lemma 4 to rewrite the term -\sum (...) \log m as a x. -> Already done

-- 5. Using the information we have, we deduce that \sum \nu(m) = -1 on the support we are working with.
  rw [lemma_6]

-- 6. We should obtain U(x) = a x - 1 + \sum \nu(m) e(x/m), and then subtract a x to the other side. -> I think the goal has slightly changed

-- 7. We take absolute values on both sides and bound the right-hand side using the triangle inequality, obtaining 1 + \sum |\nu(m)| |e(x/m)|.
  grw [abs_add_le]
  simp only [abs_neg, abs_one] -- simp only only uses what goes in brackets. Useful s.t. -5 doesn't turn into +5

-- 8. We use again lemma_6: that \sum \nu(m) = -1, hence \sum |\nu(m)| = 1. -> Already done

-- 9. We use Lemma 2 to bound \sum |e(x/m)| by \sum \log(x/m).
  grw [Finsupp.abs_sum_le]   -- First apply the triangle inequality for Finsupp.sum: |∑ w * e(x/m)| ≤ ∑ |w * e(x/m)|

  -- We now prove that |ν(m)| * |e(x/m)| ≤ |ν(m)| * log(x/m) for each m in supp(ν)
  have h : ν.sum |fun m w ↦ w * e (x * (↑m)⁻¹)| ≤ ν.sum (fun m w ↦ |w| * log (x * (↑m)⁻¹)) := by
    apply Finsupp.sum_le_sum -- Reduce the inequality on the Finsupp.sum to a pointwise inequality on each summand
    intro i hi -- Fix an arbitrary index i in the support of ν, with hypothesis hi : i ∈ supp(ν)
    simp only [Pi.abs_apply, abs_mul] --Tried with simp? to simplify the absolute value of the product: |w * e(...)| = |w| * |e(...)|
    have hi_nat : i ≤ 30 := by -- We show i ≤ 30, since the support of ν is exactly {1, 2, 3, 5, 30}
      have hmem : ν i ≠ 0 := Finsupp.mem_support_iff.mp hi  -- Restate membership in the support as ν(i) ≠ 0 (Claude gave the idea) Traducir la hipótesis hi : i ∈ supp(ν) a la forma equivalente ν i ≠ 0, usando el lema Finsupp.mem_support_iff que dice exactamente que i ∈ supp(f) ↔ f(i) ≠ 0
      -- Assume for contradiction that i > 30
      by_contra h
      push_neg at h
      apply hmem -- Derive a contradiction by showing ν(i) = 0 when i > 30
      unfold ν
      -- Each Kronecker delta δₙ(i) = 0 since i ≠ 1, 2, 3, 5, 30 (all guaranteed by i > 30)
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
                show 1 ≠ i from by omega, show 2 ≠ i from by omega,
                show 3 ≠ i from by omega, show 5 ≠ i from by omega,
                show 30 ≠ i from by omega, if_false]
      norm_num -- Numerically verify that 1 - 1 - 1 - 1 + 1 = 0
    -- Now cast the bound i ≤ 30 from ℕ to ℝ for later real-valued computations
    have hi' : (i : ℝ) ≤ 30 := by exact_mod_cast hi_nat

    have hxi : 1 ≤ x * (↑i)⁻¹ := by-- Show x * i⁻¹ ≥ 1, needed as hypothesis for Lemma 2 (which requires argument ≥ 1)
      rw [le_mul_inv_iff₀] -- Rewrite 1 ≤ x * i⁻¹ as i ≤ x using the positivity of i
      · grind -- Conclude i ≤ x from i ≤ 30 ≤ x

      -- Show i ≠ 0 (i.e. i > 0) to justify the rewrite: i = 0 would not be in supp(ν)
      unfold ν at hi
      simp only [Nat.cast_pos] -- Tried with simp?
      contrapose! hi
      simp at hi
      simp [hi]
    gcongr
    exact lemma_2 _ hxi -- No puede ser que quede el log con valor absoluto -> Quitado
  grw [h]

-- 10. We again use \sum (...) \log(x/m) = \sum (...) \log x - \sum (...) \log m.

  -- State the equality: ∑ |ν(m)| * log(x/m) = log(x) * ∑ |ν(m)| - ∑ |ν(m)| * log(m)
  have hlog_split : ν.sum (fun m w ↦ |w| * log (x * (↑m : ℝ)⁻¹)) =
      log x * ν.sum (fun m w ↦ |w|) - ν.sum (fun m w ↦ |w| * log (↑m : ℝ)) := by
    simp only [Finsupp.sum] -- Unfold Finsupp.sum to a plain Finset.sum over the support

    -- Rewrite the RHS: distribute log x over the sum and combine into a single sum of differences (help of Claude. Indicated to follow similar procedure as Step 2)
    conv_rhs =>
      -- Expand log(x) * ∑ |ν(m)| as ∑ (log x * |ν(m)|)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

    apply Finset.sum_congr rfl -- Reduce to showing equality of each summand individually
    intro m hm -- Fix an arbitrary m in the support of ν
    -- For m in the support of ν, m > 0 (the support is {1,2,3,5,30}). We need m > 0 (as a real number) to apply log_div
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
    -- Restate support membership: ν(m) ≠ 0
      have hm_ne : ν m ≠ 0 := Finsupp.mem_support_iff.mp hm
      -- Show 0 < m as a natural number
      have hm0 : 0 < m := by
        -- Assume for contradiction that m = 0 (we have done something similar in Step 9)
        by_contra h
        push_neg at h
        -- The only natural number ≤ 0 is 0 itself; rule it out by checking ν(0) = 0
        interval_cases m
        simp [ν] at hm_ne
      -- Cast the positivity from ℕ to ℝ
      exact_mod_cast hm0
    -- Now split: log(x * m⁻¹) = log x - log m
    rw [← div_eq_mul_inv, Real.log_div (ne_of_gt hxpos) (ne_of_gt hm_pos)]
    ring
  rw [hlog_split]


-- 11. We use the hypothesis that the remaining logarithmic sum \sum (...) \log m is >= 6.
  have hgeq6 : ν.sum (fun m w ↦ |w| * log ↑m) ≥ 6 := by
    -- Step 1: Determine the support of ν.
    -- We establish that supp(ν) = {1, 2, 3, 5, 30} by definitional unfolding and decidability.
    have hsupp : ν.support = {1, 2, 3, 5, 30} := by
      norm_num [ν, Finset.ext_iff]; grind
    -- Step 2: Evaluate the Finsupp.sum as an explicit Finset.sum.
    -- We unfold `Finsupp.sum` over the now-known support and peel off each element one by one using
    -- `Finset.sum_insert` (which requires decidable membership, checked by `decide`).
    -- The last element is handled by `Finset.sum_singleton`.
    have hsum_eq : ν.sum (fun m w ↦ |w| * log (↑m : ℝ)) = log 2 + log 3 + log 5 + log 30 := by
      rw [Finsupp.sum, hsupp]
      -- Peel off m = 1 from the sum, using the fact that 1 ∉ {2, 3, 5, 30}
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 30} : Finset ℕ)),
                -- Peel off m = 2, using the fact that 2 ∉ {3, 5, 30}
                Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 30} : Finset ℕ)),
                -- Peel off m = 3, using the fact that 3 ∉ {5, 30}
                Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 30} : Finset ℕ)),
                -- Peel off m = 5, using the fact that 5 ∉ {30}
                Finset.sum_insert (by decide : (5 : ℕ) ∉ ({30} : Finset ℕ)),
                -- The remaining singleton {30} is handled directly
                Finset.sum_singleton]
      -- Evaluate ν(m) at each point m ∈ {1, 2, 3, 5, 30} using the definition of ν as a
      -- linear combination of Kronecker deltas: ν = δ₁ - δ₂ - δ₃ - δ₅ + δ₃₀
      simp only [ν, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      -- The term |ν(1)| * log 1 = |1| * 0 = 0 vanishes; simplify and close by ring arithmetic
      norm_num [Real.log_one]
      ring
    -- Step 3: Use the numerical lower bounds on log 2, log 3, log 5 to finish.
    -- Substitute the explicit value of the sum just computed
    rw [hsum_eq]
    -- Rewrite log 30 as log 2 + log 3 + log 5 using the factorisation 30 = 2 * 3 * 5
    -- and the identity log(a * b) = log a + log b (valid for positive reals)
    have hlog30 : log 30 = log 2 + log 3 + log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]
    -- Combine the four logarithm terms into 2*(log 2 + log 3 + log 5) and use the library
    -- lower bounds `Real.log_two_gt_d9`, `log_three_gt`, `log_five_bounds.1` to get ≥ 6
    have hlog3 : log 3 > 1.09 := by interval_decide
    have hlog5 : log 5 > 1.60 := by interval_decide
    linarith [Real.log_two_gt_d9, hlog3, hlog5, hlog30]
--////
  -- Apply the bound hgeq6 to the current goal: the term `- ν.sum (fun m w ↦ |w| * log ↑m)`
  -- that appeared after the previous rewrites is bounded above by -6, so we can replace it
  grw [hgeq6]

-- 12. We simplify the resulting inequality to obtain the desired bound.
  -- The goal now reads `1 + ν.sum (fun m w ↦ |w|) * log x - 6 ≤ 5 * log x - 5`.
  -- We first compute the total absolute weight ν.sum (fun m w ↦ |w|) = 5.
  have habs : ν.sum (fun m w ↦ |w|) = 5 := by
    -- Sub-step 1: show that supp(ν) ⊆ {1, 2, 3, 5, 30}.
    -- We do not need equality here; a subset suffices because we will extend the sum
    -- to the full set {1, 2, 3, 5, 30}, filling in zeros for the missing elements.
    have hsupp : ν.support ⊆ ({1, 2, 3, 5, 30} : Finset ℕ) := by
      intro x hx
      -- Translate membership in the support to ν x ≠ 0
      simp only [Finsupp.mem_support_iff] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      -- Assume for contradiction that x ∉ {1, 2, 3, 5, 30}, i.e. x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 30
      by_contra h
      push_neg at h
      obtain ⟨h1, h2, h3, h5, h30⟩ := h
      -- Derive ν x = 0 by expanding the definition of ν and noting that every Kronecker delta
      -- δₙ(x) = 0 since x is different from each of n ∈ {1, 2, 3, 5, 30}
      apply hx
      simp only [ν, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
                if_neg h1.symm, if_neg h2.symm, if_neg h3.symm,
                if_neg h5.symm, if_neg h30.symm]
      ring
    -- Sub-step 2: extend the sum over the full set {1, 2, 3, 5, 30} (padding with |0| = 0
    -- for any extra elements) and then peel off each element with `Finset.sum_insert`.
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun x _ => abs_zero)]
    -- Peel off each element of {1, 2, 3, 5, 30} one by one, checking non-membership by `decide`
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,5,30} : Finset ℕ)),
              Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,5,30} : Finset ℕ)),
              Finset.sum_insert (by decide : (3:ℕ) ∉ ({5,30} : Finset ℕ)),
              Finset.sum_insert (by decide : (5:ℕ) ∉ ({30} : Finset ℕ)),
              Finset.sum_singleton]
    -- Sub-step 3: evaluate ν(m) at each of the five points using the definition of ν,
    -- then compute the absolute values numerically: |1|+|-1|+|-1|+|-1|+|1| = 5
    simp only [ν, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    norm_num

  -- Maybe too with -////
  rw [habs]
  linarith









-- Clean version:

theorem U_bound (x : ℝ) (hx : 30 ≤ x) : |U x - a * x| ≤ 5 * log x - 5 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  rw [lemma_3, lemma_4 x hxpos]
  ring_nf
  have hlin : ν.sum (fun m w ↦ x * w * (↑m)⁻¹) = 0 :=
    by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using lemma_5 x
  rw [hlin]; ring_nf; rw [lemma_6]
  grw [abs_add_le]; simp only [abs_neg, abs_one]
  grw [Finsupp.abs_sum_le]
  have hsupp_eq : ν.support = {1, 2, 3, 5, 30} := by norm_num [ν, Finset.ext_iff]; grind
  have hmem_of_supp : ∀ i ∈ ν.support, 0 < i ∧ i ≤ 30 := fun i hi ↦ by
    have : i ∈ ({1, 2, 3, 5, 30} : Finset ℕ) := hsupp_eq ▸ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    constructor <;> omega
  have h : ν.sum |fun m w ↦ w * e (x * (↑m)⁻¹)| ≤ ν.sum (fun m w ↦ |w| * log (x * (↑m)⁻¹)) := by
    apply Finsupp.sum_le_sum
    intro i hi
    simp only [Pi.abs_apply, abs_mul]
    obtain ⟨hi_pos, hi_le⟩ := hmem_of_supp i hi
    have hxi : 1 ≤ x * (↑i)⁻¹ := by
      rw [le_mul_inv_iff₀ (by exact_mod_cast hi_pos)]
      linarith [show (i : ℝ) ≤ 30 from by exact_mod_cast hi_le]
    gcongr; exact lemma_2 _ hxi
  grw [h]
  have hlog_split : ν.sum (fun m w ↦ |w| * log (x * (↑m : ℝ)⁻¹)) =
      log x * ν.sum (fun m w ↦ |w|) - ν.sum (fun m w ↦ |w| * log (↑m : ℝ)) := by
    simp only [Finsupp.sum]
    conv_rhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (hmem_of_supp m hm).1
    rw [← div_eq_mul_inv, Real.log_div (ne_of_gt hxpos) (ne_of_gt hm_pos)]; ring
  rw [hlog_split]
  have habs : ν.sum (fun m w ↦ |w|) = 5 := by
    rw [Finsupp.sum_of_support_subset _ hsupp_eq.le _ (fun x _ => abs_zero)]
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,5,30} : Finset ℕ)),
               Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,5,30} : Finset ℕ)),
               Finset.sum_insert (by decide : (3:ℕ) ∉ ({5,30} : Finset ℕ)),
               Finset.sum_insert (by decide : (5:ℕ) ∉ ({30} : Finset ℕ)),
               Finset.sum_singleton, ν, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    norm_num
  have hgeq6 : ν.sum (fun m w ↦ |w| * log ↑m) ≥ 6 := by
    have hsum_eq : ν.sum (fun m w ↦ |w| * log (↑m : ℝ)) = log 2 + log 3 + log 5 + log 30 := by
      rw [Finsupp.sum, hsupp_eq]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 30} : Finset ℕ)),
                 Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 30} : Finset ℕ)),
                 Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 30} : Finset ℕ)),
                 Finset.sum_insert (by decide : (5 : ℕ) ∉ ({30} : Finset ℕ)),
                 Finset.sum_singleton, ν, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
      norm_num [Real.log_one]; ring
    linarith [hsum_eq, Real.log_two_gt_d9,
              show log 3 > 1.09 from by interval_decide,
              show log 5 > 1.60 from by interval_decide,
              show log 30 = log 2 + log 3 + log 5 from by
                rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
                    Real.log_mul (by norm_num) (by norm_num),
                    Real.log_mul (by norm_num) (by norm_num)]]
  grw [hgeq6]; rw [habs]; linarith
