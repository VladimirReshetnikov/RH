import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentAll
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendMomentColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendLive

/-! Pay for a weighted monomial using only its original coefficient and the common real factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPrimeValuation (nonzero subst_nonzero value_multiply val_prime_power subst_value)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode)
open PolynomialBisection (zle_add zle_congr zle_refl)
open Primes (prime)
open MinorLift (adjust adjust_mul)
local notation "ν" => RationalPrimeValuation.value
open MinorLift (transform horizon)
open TerminalJetChain (first second)
open RationalFiniteFubini (column)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

theorem charged_moment (T P b l u R y j : PTm 1) (E : PTm 2)
    (hp : Γ ⊢[PRAAx] prime a.p) (nz : Γ ⊢[PRAAx] nonzero (mass a T))
    (h : Γ ⊢[PRAAx] covers a.p u y (mass a T)) :
    let W := coefficients a T P b l (pw a.p u)
    let A := powers a.Q (side a) R E
    Γ ⊢[PRAAx] integral a.p (multiply y (column (first W A) j (size a) (var 0))) := by
  intro W A
  have eq := power_column (Γ := Γ) (transform a (succ P) b l) a.degree a.Q (side a) R
    (adjust (pw a.p u) (mass a T)) E j (var 0)
  simp only [slot_inst] at eq
  have hU : Γ ⊢[PRAAx] le a.degree (horizon a) := le_add_right _ _
  have q := all_moments_integral a.p a.degree a.S (succ P) a.Q (a.commonFactor (succ P) b)
    l a.J a.spacing (horizon a) R (inst2 E j (var 0)) hp (a.positive hp) hU
  exact integral_congr a.p ((multiply_congr (.eqRefl y) eq).eqTrans (multiply_associative _ _ _).eqSymm)
    (integral_multiply _ _ _ hp (adjusted_integral a.p u y _ hp nz h) q.andE₁.andE₁)

#print axioms charged_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
