import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPairedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalModularFrame

/-! # A prime test from a congruence on the short columns

With an integral local form, a factorization of Z X through s columns
modulo p^d earns 2(u−s)d in the product, where u is the short rank.
No congruence is required on the remaining columns of Z. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalDivision (divide)
open RationalLiftCompression (pairing)
open RationalLocalClearing (gain_of_mod_factor cost_integral restriction_le_ambient)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matEq matMul integralRect)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMatrixValuation (modAt)
open RationalPrimeValuation (nonzero value ratio)

variable {L : PRAModel} {t : L.V} (q : Request) (r v e M H V U m X R p : PTm 1)

theorem pairedPrime_of_mod_factor {D Z b ρ j d s B C : PTm 1}
    (hp : prime p ∈ theory L t)
    (hr : nonzero ρ ∈ theory L t)
    (eq : matEq (metricGram D Z b (e*v)) (scaleMat ρ (pairing H V U m (e*v)) (e*v) (e*v))
      (e*v) (e*v) ∈ theory L t)
    (dim : le (e*v) b ∈ theory L t)
    (form : integralRect p D b b ∈ theory L t)
    (int : integralRect p (scaleMat (ratio p j zero) Z b (e*v)) b (e*v) ∈ theory L t)
    (short : integralRect p (matMul Z X b (e*v) (e*r)) b (e*r) ∈ theory L t)
    (cong : modAt p d (matMul Z X b (e*v) (e*r)) (matMul B C b s (e*r)) b (e*r) ∈ theory L t)
    (bound : let k := e*v
             let u := e*r
             zle (requiredOrder q r v e M p + ZT.ofNat (two * (PTm.monus k u * j + s*d)))
               (ZT.ofNat (two*u*d) + ZT.ofNat k * value p (divide R ρ)) ∈ theory L t) :
    pairedPrime q r v e M H V U m X R p (theory L t) := by
  refine ⟨D,Z,b,ρ,j,ZT.ofNat d,hr,eq,int,?_⟩
  ipra_derive [hp,dim,form,short,cong,bound]
  have gain := gain_of_mod_factor hp short cong
  have free := le_congr (.eqRefl _) (cost_integral p D b b hp form)
    (restriction_le_ambient D Z b hp dim)
  ipra_zle [two,one] zsl bound + 2 * zsl gain + sl free

#print axioms pairedPrime_of_mod_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
