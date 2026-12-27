import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRepresentedInputs
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EnlargedClassQuotients

/-! # Choosing the maximal order class group in the ordinary query

The moving trace order supplies its own index data in every context.
Use its enlarged class number at both occurrences of the class charge.
The three exponents are computed separately for each prime. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (atLevel index_data)
open OrdinaryTwistParameter (coefficient)
open PrimeDigitCharge (traceToOrderProgram)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val val_dvd)

variable {D : PRAModel} {x : D.V} (q : Request)

def enlargedClassNumber :=
  let d := q.movingInputs.twist
  (traceToOrderProgram (atLevel d cutoffCoordinate) (coefficient d)).enlarged.classNumber

theorem enlarged_class_quotient
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    classQuotient q (enlargedClassNumber q) D x := by
  have prime := (selected_query q hN).andE₁.andE₂.andE₁
  have residue := query_twist_residue q hN
  apply TraceOrder.represented_enlarged
  exact Supported.pure fun _ => index_data cutoffCoordinate
    prime.ofNil residue.ofNil

theorem enlarged_class_dvd
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    dvd (enlargedClassNumber q) (traceIndex q) ∈ theory D x :=
  class_quotient_dvd q hN (enlarged_class_quotient q hN)

theorem primeClasses_of_quotients {S R : PTm 1} (p U : PTm 1)
    (hs : classQuotient q S D x) (hr : classQuotient q R D x) :
    primeClasses q p (val p S) (val p U) (val p (R * levelGroup q q.tailOrder)) U D x :=
  ⟨S,R,hs,hr,of_derivation .nil val_dvd,of_derivation .nil val_dvd,of_derivation .nil val_dvd⟩

theorem enlarged_primeClasses (p : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let H := enlargedClassNumber q
    let U := twistInteger q
    primeClasses q p (val p H) (val p U) (val p (H * levelGroup q q.tailOrder)) U D x :=
  primeClasses_of_quotients q p _ (enlarged_class_quotient q hN) (enlarged_class_quotient q hN)

#print axioms enlarged_class_quotient
#print axioms enlarged_class_dvd
#print axioms primeClasses_of_quotients
#print axioms enlarged_primeClasses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
