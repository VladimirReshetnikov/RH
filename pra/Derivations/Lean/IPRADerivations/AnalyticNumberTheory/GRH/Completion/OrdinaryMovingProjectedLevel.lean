import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxLevelSubstitution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingPrograms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRepresentativeList

/-! # Reading the translation level at one coordinate

The cutoff and twist may come from a projection. Only their supply
data are projected. The point codes, ranks, addresses and sample
precisions remain arbitrary terms in the ambient variable. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 66000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame (rankMask targetField sourceField)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open OrdinaryTwistParameter (subst_coefficient)
open SpreadNeighborOrdinaryConductor (subst_conductor)
open private subst_field subst_period from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingPrograms

variable {Γ : List (Fm PTm 1)} {d X M : PTm 1} {π : QT 1}

def generatorAt (π : QT 1) (x : PTm 1) : QT 1 := ⟨π.re.subst ![x],π.im.subst ![x]⟩

theorem projected_level (x : PTm 1) (data : traceLevel Γ d X M π) :
    traceLevel (Γ.map fun ψ => ψ.subst ![x]) (inst1 d x) (inst1 X x) (inst1 M x)
      (generatorAt π x) := by
  simpa only [traceLevel,inst1,generatorAt,subst_conductor,subst_coefficient,binaryIndex,
    ternaryIndex,subst_field,subst_period,PTm.subst_add,PTm.subst_num,PTm.subst_succ]
      using data.subst ![x]

theorem projected_comparison (x : PTm 1) {F G : PTm 2} (f g : PTm 2)
    {U V D t R u : PTm 1} (y s i v j q p : PTm 1)
    (res : ([] : List (Fm PTm 1)) ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (data : traceLevel Γ d X M π) :
    let a := inst1 d x
    let b := inst1 X x
    (movingPoint G a b V R u :: movingPoint F a b U D t :: Γ.map fun ψ => ψ.subst ![x]) ⊢[PRAAx]
      pointComparison F G f g a b U V D t R u (inst1 M x) y s i v j q p (generatorAt π x) := by
  intro a b
  have r : ([] : List (Fm PTm 1)) ⊢[PRAAx] rem a (num 18480) ≐ num 9239 := by
    simpa only [a,inst1,List.map_nil,Fm.subst_eq,rem,subst_ap2,PTm.subst_num] using res.subst ![x]
  have z := projected_level x data
  exact representative_of_evaluation f g p z.wk.wk
    (point_evaluation (rankMask f targetField) (rankMask g sourceField) y zero s i v j q p zero
      (r.weaken (List.nil_subset _)) Prf.hyp0.wk Prf.hyp0 z.wk.wk)

#print axioms projected_level
#print axioms projected_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
