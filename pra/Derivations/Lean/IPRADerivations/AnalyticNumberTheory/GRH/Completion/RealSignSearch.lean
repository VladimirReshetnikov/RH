import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSignPoint
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.Core.Search

/-!
# The search for the step `η = 1/2^j` of the real sign test

For a root list `R` with `N` entries, a root index `k` and a separation factor `D`, the test at the
step `j` is the bounded formula

    `RealSignDominance.separated R N (pointAt R k j) k D (2^j)`:
    `|R_k + 1/2^j − R_i| ≥ D/2^j` for every `i < N`, `i ≠ k`,

that is, the separation `|x − r| ≥ D·η` of the real sign test at `x = R_k + η`, `η = 1/2^j`. In the
reference proof this choice is implicit in "real `x > a` near `a`" (`Lib/Analytic/Landau.lean`,
lines 190–199, the filter `𝓝[>] a`); here it is a program.

* `stepBit j R N k D`: the bit of the test (`Foundations.BoundedSyntax.bit`), with
  `step_bit_one`: `stepBit = 1` iff the test holds.
* `etaIndex R N k D K`: the least `j ≤ K` at which the test holds, and `K + 1` if there is none
  (`Search.mu`).
* `separation_search`: if the test holds at some `j ≤ K` (the success condition), then
  `etaIndex ≤ j` and the test holds at `etaIndex`.
* `search_first`: the test fails at every `i < etaIndex`.
* `separation_search_of_gap`: the search succeeds, with `etaIndex ≤ K`, if the other roots are at
  distance at least `1/Q` from `R_k` (`RealSignPoint.rootGap`) and `(D + 1)·Q ≤ 2^K`.
* `real_sign_contradiction_searched`: `RealSignTest.real_sign_contradiction_at` at the searched
  point `x = R_k + 1/2^j`, `j = etaIndex`, `E = 2^j`: the separation and the equation
  `1/(x − R_k) ≐ naturalPoint (2^j)` are discharged, the other hypotheses are stated at the
  searched point.

Not proved here: the success condition of `separation_search` (or, for
`separation_search_of_gap`, `1 ≤ Q`, `rootGap R N k Q` and `(D + 1)·Q ≤ 2^K`;
`RealSignPoint.gap_of_denominator` gives one row of `rootGap` from `R_k ≠ R_i` and a bound `Q` of
the denominator `rawDen (R_k − R_i)`); and in `real_sign_contradiction_searched` every hypothesis of
the real sign test other than the separation and the dominant term. The search treats one list; the
bound `Bt` of the twisted root sum at the searched point is a hypothesis.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignSearch

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection)
open GaussianRationalMetric (qsub qnormSq squaredTolerance bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianPositiveRealArithmetic (positive)
open RealSignDominance (pole separated subst_separated)
open RealSignPoint (pointAt subst_pointAt pole_at_point rootGap separated_of_gap)
open RealSignTest (modelAt real_sign_contradiction_at)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The bit of the test -/

private def separatedSyntax (R N x k D E : PTm n) : BFm n :=
  .all N (.imp (.not (.eq (var 0) (Syn.shift k)))
    (.le (RationalArgmin.left (squaredTolerance (Syn.shift D) (Syn.shift E))
        (qnormSq (qsub (Syn.shift x) (entry (Syn.shift R) (var 0)))))
      (RationalArgmin.left (qnormSq (qsub (Syn.shift x) (entry (Syn.shift R) (var 0))))
        (squaredTolerance (Syn.shift D) (Syn.shift E)))))

private theorem separated_formula (R N x k D E : PTm n) :
    formula (separatedSyntax R N x k D E) = separated R N x k D E := rfl

private def stepChecker : BFm 5 :=
  separatedSyntax (var 1) (var 2) (pointAt (var 1) (var 3) (var 0)) (var 3) (var 4) (pw two (var 0))

/-- The bit of the test at the step `j`: every root of `R` other than `R_k` is at distance at least
`D/2^j` from `R_k + 1/2^j`. -/
def stepBit (j R N k D : PTm n) : PTm n := bit stepChecker ![j, R, N, k, D]

theorem subst_stepBit {m : ℕ} (σ : Fin n → PTm m) (j R N k D : PTm n) :
    Syn.subst σ (stepBit j R N k D) =
      stepBit (Syn.subst σ j) (Syn.subst σ R) (Syn.subst σ N) (Syn.subst σ k) (Syn.subst σ D) := by
  simp only [stepBit, bit_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem step_instance (j R N k D : PTm n) :
    (formula stepChecker).subst ![j, R, N, k, D] =
      separated R N (pointAt R k j) k D (pw two j) := by
  rw [stepChecker, separated_formula, subst_separated, subst_pointAt]
  simp only [subst_ap2, Syn.subst_var, Matrix.cons_val, two, one, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

/-- The bit is one exactly when the test holds. -/
theorem step_bit_one (j R N k D : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (stepBit j R N k D ≐ one) (separated R N (pointAt R k j) k D (pw two j)) := by
  have h := bounded_reflection (Γ := Γ) stepChecker ![j, R, N, k, D]
  rwa [step_instance] at h

/-! ## The search -/

private def searchBody : PTm 2 :=
  monus one (stepBit (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1)))))

/-- The packed data `(R, N, k, D)` of the search. -/
def searchData (R N k D : PTm n) : PTm n := pairT R (pairT N (pairT k D))

private theorem search_body_at (j R N k D : PTm n) :
    Γ ⊢[PRAAx] inst2 searchBody j (searchData R N k D) ≐ monus one (stepBit j R N k D) := by
  simp only [searchBody, searchData, inst2, subst_stepBit, subst_fstT, subst_sndT, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ipra_congr (monus one (stepBit (var 0) (var 1) (var 2) (var 3) (var 4)) : PTm 5)
    with [.eqRefl j, fst_pair R (pairT N (pairT k D)),
      (congrFst (snd_pair R (pairT N (pairT k D)))).eqTrans (fst_pair N (pairT k D)),
      (congrFst ((congrSnd (snd_pair R (pairT N (pairT k D)))).eqTrans
        (snd_pair N (pairT k D)))).eqTrans (fst_pair k D),
      (congrSnd ((congrSnd (snd_pair R (pairT N (pairT k D)))).eqTrans
        (snd_pair N (pairT k D)))).eqTrans (snd_pair k D)]
    using [subst_stepBit]

private theorem test_of_bit (j R N k D : PTm n) (h : Γ ⊢[PRAAx] stepBit j R N k D ≐ one) :
    Γ ⊢[PRAAx] inst2 searchBody j (searchData R N k D) ≐ zero :=
  (search_body_at j R N k D).eqTrans ((congrMonus (.eqRefl one) h).eqTrans (monus_self one))

private theorem bit_of_test (j R N k D : PTm n)
    (h : Γ ⊢[PRAAx] inst2 searchBody j (searchData R N k D) ≐ zero) :
    Γ ⊢[PRAAx] stepBit j R N k D ≐ one :=
  .orE (Foundations.BoundedSyntax.bit_cases stepChecker ![j, R, N, k, D])
    (succ_ne_zero' _ ((monus_zero one).eqSymm.eqTrans
      ((congrMonus (.eqRefl one) (Prf.hyp0 : _ ⊢[PRAAx] stepBit j R N k D ≐ zero)).eqSymm.eqTrans
        ((search_body_at j R N k D).eqSymm.eqTrans h.wk))))
    Prf.hyp0

/-- The least `j ≤ K` at which every other root of `R` is at distance at least `D/2^j` from
`R_k + 1/2^j`, and `K + 1` if there is none. -/
def etaIndex (R N k D K : PTm n) : PTm n := Search.mu searchBody (succ K) (searchData R N k D)

/-- **The search for the step.** If the separation holds at some `j ≤ K`, the search returns an
index at most `j` at which it holds. -/
theorem separation_search (R N k D K j : PTm n) (hj : Γ ⊢[PRAAx] le j K)
    (success : Γ ⊢[PRAAx] separated R N (pointAt R k j) k D (pw two j)) :
    Γ ⊢[PRAAx] le (etaIndex R N k D K) j ⋏
      separated R N (pointAt R k (etaIndex R N k D K)) k D (pw two (etaIndex R N k D K)) := by
  have found := Search.search_found (f := searchBody) (N := succ K) (i := j)
    (x := searchData R N k D) (test_of_bit j R N k D ((step_bit_one j R N k D).iffMpr success))
    (Order.lt_succ_of_le hj)
  exact .andI found.andE₂.andE₂
    ((step_bit_one (etaIndex R N k D K) R N k D).iffMp
      (bit_of_test (etaIndex R N k D K) R N k D found.andE₂.andE₁))

/-- The separation fails at every index below the one returned by the search. -/
theorem search_first (R N k D K i : PTm n) (hi : Γ ⊢[PRAAx] lt i (etaIndex R N k D K)) :
    Γ ⊢[PRAAx] neg (separated R N (pointAt R k i) k D (pw two i)) :=
  .impI (.impE (Search.search_minimal (f := searchBody) (N := succ K) (i := i)
      (x := searchData R N k D) hi).wk
    (test_of_bit i R N k D ((step_bit_one i R N k D).iffMpr Prf.hyp0)))

/-- **The search succeeds for a list whose other roots are at distance at least `1/Q` from `R_k`**,
as soon as `(D + 1)·Q ≤ 2^K`. -/
theorem separation_search_of_gap (R N k D Q K : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (gap : Γ ⊢[PRAAx] rootGap R N k Q) (pay : Γ ⊢[PRAAx] le ((D+one)*Q) (pw two K)) :
    Γ ⊢[PRAAx] le (etaIndex R N k D K) K ⋏
      separated R N (pointAt R k (etaIndex R N k D K)) k D (pw two (etaIndex R N k D K)) :=
  separation_search R N k D K K (le_refl K) (separated_of_gap R N k D Q K hQ gap pay)

/-- **The real sign test at the searched point.** With `j = etaIndex Ru (length Ru) k D K`,
`x = Ru_k + 1/2^j` and `E = 2^j`: if the separation holds at some step `j₀ ≤ K`, the hypotheses
(a), (b), (d) of the real sign test and the bound of the twisted sum at `x` derive every formula. -/
theorem real_sign_contradiction_searched (Ru Rt k X C c ε B Bt T cu cl cv D K j₀ : PTm n)
    (φ : Fm PTm n) (hT : Γ ⊢[PRAAx] le one T) (hcv : Γ ⊢[PRAAx] le one cv)
    (hD : Γ ⊢[PRAAx] le one D) (hk : Γ ⊢[PRAAx] lt k (length Ru)) (hj : Γ ⊢[PRAAx] le j₀ K)
    (success : Γ ⊢[PRAAx] separated Ru (length Ru) (pointAt Ru k j₀) k D (pw two j₀))
    (window : Γ ⊢[PRAAx] positive X)
    (agree : Γ ⊢[PRAAx] distanceBounded X
      (modelAt C c Ru Rt (pointAt Ru k (etaIndex Ru (length Ru) k D K))) ε T)
    (regular : Γ ⊢[PRAAx] bounded C B T)
    (factor : Γ ⊢[PRAAx] positive c) (factorUpper : Γ ⊢[PRAAx] bounded c cu cv)
    (factorLower : Γ ⊢[PRAAx] lower c cl cv)
    (twisted : Γ ⊢[PRAAx] bounded
      (rootSum Rt (length Rt) (pointAt Ru k (etaIndex Ru (length Ru) k D K))) Bt T)
    (budget : Γ ⊢[PRAAx] lt
      ((ε+B)*(cv*D)+cu*(length Ru*pw two (etaIndex Ru (length Ru) k D K))*T+cu*Bt*D)
      (cl*pw two (etaIndex Ru (length Ru) k D K)*(T*D))) :
    Γ ⊢[PRAAx] φ :=
  real_sign_contradiction_at Ru Rt (pointAt Ru k (etaIndex Ru (length Ru) k D K)) k X C c ε B Bt T
    cu cl cv D (pw two (etaIndex Ru (length Ru) k D K)) φ hT hcv hD
    (pw_one_le Common.one_le_two _) hk window agree regular factor factorUpper factorLower
    (separation_search Ru (length Ru) k D K j₀ hj success).andE₂
    (pole_at_point Ru k (etaIndex Ru (length Ru) k D K)) twisted budget

#print axioms step_bit_one
#print axioms separation_search
#print axioms search_first
#print axioms separation_search_of_gap
#print axioms real_sign_contradiction_searched

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RealSignSearch
