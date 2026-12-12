import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexLossScan

/-! The chart may include primes beyond the original source range.
The unrounded source loss vanishes at all of those extra rows. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossTail

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (beyond_cutoff)
open TerminalRateSchedule (loss)
open TerminalSourceCredit (count factor lossBound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem trim (s : SourceData) (w : PTm 2) (N y : PTm n)
    (hp : Γ ⊢[PRAAx] le (scalarAt s.far y) (scalarAt s.exceptionPrime y))
    (long : Γ ⊢[PRAAx] le (succ (scalarAt s.exceptionPrime y)) N) :
    Γ ⊢[PRAAx] ap2 (sumF (s.signed.neg*w)) N y ≐
      ap2 (sumF (s.signed.neg*w)) (succ (scalarAt s.exceptionPrime y)) y := by
  ipra_sum_cut from long [_hi] with [hp] using [subst_scalarAt]
  ipra_scope i sh Δ shifting [y]
  let p := scalarAt s.exceptionPrime y'
  have late : Δ ⊢[PRAAx] lt p (succ p+i) := le_add_right _ _
  have ne : Δ ⊢[PRAAx] neg (succ p+i ≐ p) :=
    .impI (le_lt_absurd _ (le_congr (Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)) late.wk)
  rw [inst2_mul,s.loss_at]
  exact mul_eq_zero_of_left (beyond_cutoff _ _ _ _ _ _ _ _ _ _ (le_trans hp (le_of_lt late)) ne)

theorem estimate {Δ : List (Fm PTm 1)} (s : SourceData) (M L N : PTm 1)
    (hp : Δ ⊢[PRAAx] le s.far s.exceptionPrime)
    (long : Δ ⊢[PRAAx] le (count s) N)
    (h : Δ ⊢[PRAAx] loss s M L) :
    Δ ⊢[PRAAx] le (factor s*ap2 (sumF (s.signed.neg*column M L)) N (var 0)) (lossBound s (fact L)) := by
  let w := column M L
  have hw : Δ ⊢[PRAAx] TerminalSourceGain.supported s w M L (count s) :=
    .andI (.allI (.impI (le_refl _))) (ZT.derive rfl)
  have pay := TerminalSourceGain.loss s w M L (count s) hw
  have eq : Δ ⊢[PRAAx] ap2 (sumF (s.signed.neg*w)) N (var 0) ≐
      ap2 (sumF (s.signed.neg*w)) (count s) (var 0) := by
    unfold count
    simpa only [at_variable] using trim (Γ := Δ) s w N (var 0)
      (by simpa only [at_variable] using hp) (by simpa only [at_variable,count] using long)
  exact le_trans (mul_le_mul_left _ (le_congr eq.eqSymm (.eqRefl _) pay)) h

#print axioms trim
#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossTail
