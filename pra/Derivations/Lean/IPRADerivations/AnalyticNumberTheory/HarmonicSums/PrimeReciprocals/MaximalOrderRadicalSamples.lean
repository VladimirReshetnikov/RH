import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MaximalOrderBlockSamples
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.ObservedRadicalTable

/-! # Power samples from a radical multiplication table

A shared precision pays for both the real trace and the cyclotomic
products. Block zero reads the original primitive powers exactly. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (half_degree realPrecision)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicPowers (cap)
open CyclotomicPowerColumn (tableEntry powerCap errorCap productClock program
  program_bounded program_product program_lower)
open RationalDivision (rationalEq_of_eq)
open RationalFirstBlock (inclusion)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {N P A : PTm 1}

theorem PowerSamples.of_radical (hP : le (succ two) P ∈ theory M x)
    (hn : le one N ∈ theory M x) (dim : (p.d ≐ N * phi P) ∈ theory M x)
    (tab : ∀ i k, lt i p.d ∈ theory M x → lt k p.d ∈ theory M x →
      tableEntry N P A p.E p.d i k ∈ theory M x) :
    PowerSamples M x p P (inclusion N (phi P)) (phi P) (powerCap N P A * cap) (errorCap N P A) one := by
  refine PowerSamples.of_block hn dim ?_
  intro Q hQ _
  let a := realPrecision P Q + productClock P A Q
  refine ⟨a,program N P A a Q,?_,?_⟩
  · ipra_derive []
    exact le_add_right (realPrecision P Q) (productClock P A Q)
  intro j hj
  have pos := ipra_fact [hP] => le_trans (Common.one_le_succ two) hP
  have index : lt j (phi P) ∈ theory M x := by
    ipra_derive [hP,hj]
    exact lt_congr (.eqRefl _) (half_degree hP).eqSymm (lt_of_lt_of_le hj (le_add_right _ _))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    ipra_derive [pos,index,dim,hi,hQ]
    exact program_bounded A a pos index dim hi hQ
  · intro i k hi hk
    ipra_derive [pos,index,dim,hi,hk,hQ,row := tab i k hi hk]
    exact program_product pos index dim hi hk hQ
      (le_add_left (productClock P A Q) (realPrecision P Q)) row
  · intro i hi
    ipra_derive [hi]
    exact rationalEq_of_eq (congrFst (program_lower N P A a Q j hi))

#print axioms PowerSamples.of_radical

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
