import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWideJetEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRawOrderRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentIntegral

/-! Recover integrality of a divided rational from a lower bound on the valuation before division. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalJetDivisibility (factorialTerms)
open TerminalFillingPolynomialProduct (fillingHorizon)
open TerminalJetChain (pairing multiply_at)
open RationalAlgebra (multiply_congr)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_associative multiply_commutative)
open RationalPrimeValuation (subst_nonzero subst_value)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalArithmetic (multiply multiply_guard)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Valuation (val)
local notation "ν" => RationalPrimeValuation.value

variable {Γ : List (Fm PTm 1)}

theorem undivided (d x : PTm 1)
    (hd : Γ ⊢[PRAAx] le one d) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] multiply (natCode d) (multiply (inverseNat d) x) ≐ x :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (inverse_nat d hd) (.eqRefl _)).eqTrans
      ((multiply_commutative _ _).eqTrans (RationalSumConstants.multiply_one_right _ hx)))

theorem quotient_integral (p d x y : PTm 1) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hy : Γ ⊢[PRAAx] wellFormed y)
    (eq : Γ ⊢[PRAAx] multiply (natCode d) y ≐ x)
    (h : Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat (val p d)) (ν p x)) :
    Γ ⊢[PRAAx] integral p y := by
  refine TerminalIndexedValuation.integral_of_nonnegative p y hp hy ?_
  ipra_enter [nz] with [hp,hd,eq,h]
  have m := natural_multiple_value p d y hp hd nz
  have paid : nonzero y :: Γ ⊢[PRAAx] zle (ZT.ofNat (val p d)) (ν p (multiply (natCode d) y)) := by
    ipra_rw [eq] using [subst_value]
    apply h.impE
    ipra_rw [eq.eqSymm] using [subst_nonzero]
    exact m.andE₁
  refine zle_congr ?_ ?_ (zle_add paid (zle_refl (-(ZT.ofNat (val p d)))))
  · simp [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_ofNat,Q.mk_zero]
  · rw [ZT.toZ_add,ZT.toZ_neg,ZT.toZ_eq m.andE₂,ZT.toZ_add]
    ring

#print axioms undivided
#print axioms quotient_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
