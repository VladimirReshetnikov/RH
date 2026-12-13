import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentDetection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentValuation

/-! Reflect the surviving cleared column back to the actual rational
column. Nonzero is needed on the original rational numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalFiniteFubini (column)
open TerminalJetChain (first)
open MinorLift (transform adjust adjust_mul)
open TerminalFillingKronecker (labelRange)
open TerminalFillingTraceLabelCounts (degreeCounts)
open HeckeColengthResidueUnitSearch (coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem natural_nonzero (p k z x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] z ≐ natCode x) (live : Γ ⊢[PRAAx] neg (sDivisible p k z)) :
    Γ ⊢[PRAAx] nonzero z := by
  have hz := sDivisible_congr p zero ((natural_real x).eqTrans h.eqSymm)
    (visible_integral p x hp).andE₁
  apply OrderTactics.one_le_of_ne_zero
  exact .impI (live.wk.impE (.andI hz.andE₁.wk (dvd_congr Prf.hyp0.eqSymm (rem_zero _))))

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

theorem unscale (T P k l c b j K : PTm 1) (E : PTm 2)
    (hp : Δ ⊢[PRAAx] prime a.p) (nz : Δ ⊢[PRAAx] nonzero (Blend.mass a T))
    (h : Δ ⊢[PRAAx] labelRange (degreeCounts b (inst2 E j (var 0)) a.Q) a.Q (pw a.p a.spacing))
    (live : Δ ⊢[PRAAx] neg (sDivisible a.p K (clearedColumn a T P k l c b j E))) :
    let W := Blend.coefficients a T P k l c
    let A := Blend.powers a.Q (Blend.side a) b E
    Δ ⊢[PRAAx] nonzero (column (first W A) j (Blend.size a) (var 0)) := by
  intro W A
  have q := natural_nonzero a.p K _ _ hp (cleared_value a T P k l c b j E hp nz h) live
  exact (TerminalIndexedFactors.factors (Blend.mass a T) (column (first W A) j (Blend.size a) (var 0)) q).andE₂

#print axioms natural_nonzero
#print axioms unscale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
