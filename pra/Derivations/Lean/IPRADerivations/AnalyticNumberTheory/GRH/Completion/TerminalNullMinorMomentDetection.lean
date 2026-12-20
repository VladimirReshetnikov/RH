import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation
import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentCleared

/-! Detect the original weighted column by cancelling the factor p^u
in its cleared value. The real part of the moment is well-formed by
construction, so the only precision loss is the explicit shift u. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalPrimeDivisibility (sDivisible sDivisible_congr sDivisible_congr_exp cancel_divisible_power)
open RationalFiniteFubini (column)
open TerminalJetChain (first)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)

export RationalPrimeDivisibility (natural_nonzero preserve_obstruction unscale_sum)

variable {Δ : List (Fm PTm 1)}
variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem column_survives (T P k u b j : PTm 1) (E : PTm 2)
    (hp : prime a.p ∈ theory M x) (hk : le k a.N ∈ theory M x)
    (ok : a.valid (theory M x)) (nz : nonzero (Blend.mass a T) ∈ theory M x)
    (h : labelRange (degreeCounts b (inst2 E j (var 0)) a.Q) a.Q (pw a.p a.spacing) ∈ theory M x) :
    ∃ l : PTm 1, lt l a.degree ∈ theory M x ∧ sDivisible a.p (u + succ (succ P))
      (clearedColumn a T P k l (pw a.p u) b j E) ∉ theory M x := by
  obtain ⟨l,hl,live⟩ := survives a (succ P) k b _ hp hk (fun s hs => (ok s hs).2.1) h
  refine ⟨l,hl,fun bad => live ?_⟩
  refine of_derivation (ipra_uses [hp, nz, bad]) ?_
  refine cancel_divisible_power a.p (succ (succ P)) u _ Prf.hyp0 ?_ ?_
  · exact (GaussianRationalFiniteSum.sum_canonical termBody _ _).andE₂.andE₁
  · exact sDivisible_congr_exp _ _ (add_comm u _)
      (sDivisible_congr _ _ (clear_column a T P k l _ b j E Prf.hyp1) Prf.hyp2)

theorem unscale (T P k l c b j K : PTm 1) (E : PTm 2)
    (hp : Δ ⊢[PRAAx] prime a.p) (nz : Δ ⊢[PRAAx] nonzero (Blend.mass a T))
    (h : Δ ⊢[PRAAx] labelRange (degreeCounts b (inst2 E j (var 0)) a.Q) a.Q (pw a.p a.spacing))
    (live : Δ ⊢[PRAAx] neg (sDivisible a.p K (clearedColumn a T P k l c b j E))) :
    let W := Blend.coefficients a T P k l c
    let A := Blend.powers a.Q (Blend.side a) b E
    Δ ⊢[PRAAx] nonzero (column (first W A) j (Blend.size a) (var 0)) := by
  intro W A
  exact (RationalPrimeFactors.factors (Blend.mass a T) _
    (natural_nonzero _ _ _ _ hp (cleared_value a T P k l c b j E hp nz h) live)).andE₂

#print axioms column_survives
#print axioms unscale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
