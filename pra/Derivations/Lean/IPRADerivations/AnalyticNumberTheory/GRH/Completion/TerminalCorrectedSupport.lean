import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceMeshPrice

/-! The correction for the change of volume can involve primes
above the exceptional level. Extending the range to these primes
does not change either half of the repeated source gain. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedSupport

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalPrimeExponentSupport (zero_after_far)
open TerminalSourceCredit (count)
open TerminalSourceGain (copiesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tail (s : SourceData) (r : PTm 1) (w : PTm 2) (i y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (hp : Γ ⊢[PRAAx] le (scalarAt s.far y) (scalarAt s.exceptionPrime y))
    (late : Γ ⊢[PRAAx] lt (scalarAt s.exceptionPrime y) i) :
    let a := weighted (copiesAt s r) w
    Γ ⊢[PRAAx] inst2 a.pos i y ≐ zero ⋏ inst2 a.neg i y ≐ zero := by
  intro a
  have ne : Γ ⊢[PRAAx] neg (i ≐ scalarAt s.exceptionPrime y) :=
    .impI (le_lt_absurd _ (le_congr (Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)) late.wk)
  have hz := zero_after_far s i y hQ hx hN hb div (le_trans hp (le_of_lt late)) ne
  simp only [a,weighted,copiesAt,TerminalGainCopies.copies,inst2_mul]
  exact .andI (mul_eq_zero_of_left (mul_eq_zero_of_left hz.andE₁))
    (mul_eq_zero_of_left (mul_eq_zero_of_left hz.andE₂))

theorem unchanged (s : SourceData) (r : PTm 1) (w : PTm 2) (N y : PTm n)
    (hQ : Γ ⊢[PRAAx] le one (scalarAt s.conductor y))
    (hx : Γ ⊢[PRAAx] le one (scalarAt s.near y))
    (hN : Γ ⊢[PRAAx] le (scalarAt s.near y) (scalarAt s.far y))
    (hb : Γ ⊢[PRAAx] le one (scalarAt s.base y))
    (div : Γ ⊢[PRAAx] dvd (scalarAt s.conductor y*scalarAt s.far y) (scalarAt s.base y))
    (hp : Γ ⊢[PRAAx] le (scalarAt s.far y) (scalarAt s.exceptionPrime y))
    (long : Γ ⊢[PRAAx] le (succ (scalarAt s.exceptionPrime y)) N) :
    let a := weighted (copiesAt s r) w
    Γ ⊢[PRAAx] ZT.eq (a.sum N y) (a.sum (succ (scalarAt s.exceptionPrime y)) y) := by
  intro a
  have pos : Γ ⊢[PRAAx] ap2 (sumF a.pos) N y ≐ ap2 (sumF a.pos) (succ (scalarAt s.exceptionPrime y)) y := by
    ipra_sum_cut from long [_hi] with [hQ,hx,hN,hb,div,hp] using [subst_scalarAt]
    exact (tail s r w _ _ hQ hx hN hb div hp (le_add_right _ _)).andE₁
  have neg : Γ ⊢[PRAAx] ap2 (sumF a.neg) N y ≐ ap2 (sumF a.neg) (succ (scalarAt s.exceptionPrime y)) y := by
    ipra_sum_cut from long [_hi] with [hQ,hx,hN,hb,div,hp] using [subst_scalarAt]
    exact (tail s r w _ _ hQ hx hN hb div hp (le_add_right _ _)).andE₂
  exact congrAdd pos neg.eqSymm

#print axioms unchanged

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCorrectedSupport
