import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableTagAction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableBalancedImage

/-! # The tagged ordered table has a balanced action

At input zero the operation reads the class label itself. Every
label is attained by its decoded class, and commuting the arguments
preserves the output. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1} {F G W : PTm 2}
  {P Q : PTm 3} {N : PTm 1}

theorem ordered_tags (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x)
    (hv : le one b.v ∈ theory M x) (wide : le (pw (classBound b.d b.D) b.d) b.v ∈ theory M x)
    (law : (b.tagImage F G).TagLaws M x P Q)
    (f : (b.orderedRows B).withPartners.TagFactors M x W
      (b.orderedCount B one) (b.orderedCount B two) F G P Q) :
    let c := b.tagImage F G
    ClassMask.balanced M x b.E b.e b.d b.D c.card (c.operation P Q) ∧
    (b.orderedRows B).withPartners.LabelAction M x W
      (b.orderedCount B one) (b.orderedCount B two) c.card (c.operation P Q) := by
  intro c
  have o : orderData c.E c.e c.d c.D ∈ theory M x := ord
  have valid := (ordered_valid ord a cap h B).prefix (ordered_length b B)
  have desc := ordered_predecessors ord a cap h B
  have cl : c.Closed M x P Q := valid.tag_closure desc hv wide law f.shifts
  have act := valid.tag_action law f cl
  have pos := ipra_fact [o] => ClassImage.card_pos o
  refine ⟨act.balanced valid desc ?_ pos hv wide ?_,act⟩
  · intro u v hu hv'
    ipra_derive [eu := law.operation_zero o hu,ev := law.operation_zero o hv',
      sym := cl.symmetric o law hu hv']
    ipra_rw [eu,ev] using [subst_inst3]
    exact sym
  · intro j hj
    obtain ⟨on,read⟩ := ClassImage.read_label o hj
    exact ⟨_,on,ipra_fact [zeroTag := law.operation_zero o on,read] => zeroTag.eqTrans read⟩

#print axioms ordered_tags

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
