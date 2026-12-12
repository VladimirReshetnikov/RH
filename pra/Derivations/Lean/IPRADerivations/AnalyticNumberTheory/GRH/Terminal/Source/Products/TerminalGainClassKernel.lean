import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPlaceCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeGainSum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainSmoothingScale
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicBound

/-! Read the near and far envelopes at their own canonical smoothing
denominators, keeping the single literal prime logarithm. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassKernel

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.LogisticName (monus_scale)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam lamB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (wt)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialLambda (lam_zero)
open TerminalGainSmoothing (kernel)
open TerminalGainPlaceCorrection (clipped farValue nearValue)
open TerminalOriginalPrimeGainSum (classOneMask)
open PrimeRemainderPlaceWeights (offWeight split_weight_bounds)
open PrimeRemainderHarmonicBound (twistedResidue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficient (d j : PTm n) := monus one (inst2 quadP j d)+inst2 quadM j d

private theorem clipped_as_kernel (d j Y W C H : PTm n) (ratio : Γ ⊢[PRAAx] Y ≐ C*W) :
    Γ ⊢[PRAAx] clipped d j Y W H ≐ W*(coefficient d j*kernel j C one H) := by
  let k := quo H j
  have numerator := (congrMul (.eqRefl k) ratio).eqTrans
    (by ipra_ring : Γ ⊢[PRAAx] k*(C*W) ≐ W*(C*k))
  have denominator : Γ ⊢[PRAAx] H*W ≐ W*(one*H) := by ipra_ring
  have norm := (congrMonus numerator denominator).eqTrans (monus_scale (C*k) (one*H) W)
  exact (congrMul (.eqRefl (coefficient d j)) norm).eqTrans (by dsimp only [kernel,k]; ipra_ring)

theorem near_value (d j x N b : PTm n) :
    Γ ⊢[PRAAx] nearValue d j x N b ≐ b*(coefficient d j*kernel j x one (fact N)) :=
  clipped_as_kernel d j (x*b) b x (fact N) (.eqRefl _)

theorem far_value (d j Q x N b : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    Γ ⊢[PRAAx] farValue d j x N b ≐ offWeight x N b*(coefficient d j*kernel j N one (fact N)) :=
  clipped_as_kernel d j (x*b) (offWeight x N b) N (fact N)
    (split_weight_bounds Q x N b hQ hx hN hb div).andE₂.andE₂.andE₂.andE₂.eqSymm

/-- The far term uses the original smoothed row at denominator N!. -/
theorem far_weighted (d q j Q x N b M F : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hx : Γ ⊢[PRAAx] le one x) (hN : Γ ⊢[PRAAx] le x N)
    (hb : Γ ⊢[PRAAx] le one b) (div : Γ ⊢[PRAAx] dvd (Q*N) b) :
    Γ ⊢[PRAAx] classOneMask q j*Lam wt j (pairT M F)*farValue d j x N b ≐
      offWeight x N b*(twistedResidue d q j*Lam wt j (pairT M F)*kernel j N one (fact N)) := by
  ipra_rw [far_value d j Q x N b hQ hx hN hb div]
  dsimp only [classOneMask,twistedResidue,coefficient]
  ipra_ring

/-- The near term reads the identical smoothing kernel at its near
factorial after clearing the two reciprocal denominators. -/
theorem near_weighted (d q j x N b M F : PTm n)
    (hN : Γ ⊢[PRAAx] le x N) :
    Γ ⊢[PRAAx] fact x*(classOneMask q j*Lam wt j (pairT M F)*nearValue d j x N b) ≐
      (fact N*b)*(twistedResidue d q j*Lam wt j (pairT M F)*kernel j x one (fact x)) := by
  refine .orE (zero_or_succ j) ?_ ?_
  · ipra_branch atZero
    have read := congrAp2 (sumF (lamB wt)) (congrSucc atZero) (congrPairT atZero (.eqRefl (pairT M F)))
    have vanish := read.eqTrans (lam_zero wt (pairT M F))
    ipra_rw [vanish]
    ipra_ring
  · ipra_branch positive with [hN]
    have scales := TerminalGainSmoothingScale.same_fraction j one x N (Common.one_le_of_pos positive) hN
    dsimp only at scales
    ipra_rw [pw_one j] at scales
    ipra_rw [near_value d j x N b]
    let W := b*(twistedResidue d q j*Lam wt j (pairT M F))
    refine Prf.eqTrans ?_ ((congrMul (.eqRefl W) scales).eqTrans ?_)
    · dsimp only [W,classOneMask,twistedResidue,coefficient]
      ipra_ring
    · dsimp only [W]
      ipra_ring

#print axioms far_weighted
#print axioms near_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainClassKernel
