import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClassList
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitLabels

/-! # Bounded reduction supplies stable multiplicative labels -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n H v w i : PTm 1}
variable {R : PTm 1 → PTm 1 → Prop} {T : PTm 3}

theorem UnitCongruence.labels (h : UnitCongruence M x p R)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (test : UnitComparison M x p R T) (red : UnitReduction M x p R H) :
    UnitLabels M x p (unitClasses p H T).size (unitClasses p H T).label (unitClasses p H T).rep := by
  have c := h.cover ord test red
  refine ⟨fun a => c.into a,?_,?_,fun hi => ⟨c.rep_valid hi,c.section_label hi⟩⟩
  · intro v w a b e
    exact (h.label_iff ord test red a b).mpr (h.congr a b e)
  intro v v' w w' a a' b b' e f
  exact (h.label_iff ord test red (a.mul b ord) (a'.mul b' ord)).mpr
    (h.mul a a' b b' ((h.label_iff ord test red a a').mp e) ((h.label_iff ord test red b b').mp f))

theorem UnitCongruence.stable_labels (h : UnitCongruence M x p R)
    (t : PeriodicAction M x p S n)
    (test : UnitComparison M x p R T) (red : UnitReduction M x p R H)
    (s : StableCongruence M x p S R) :
    StableLabels M x p S (unitClasses p H T).label := by
  intro v w a b e
  exact (h.label_iff t.source test red (a.action t) (b.action t)).mpr
    (s a b ((h.label_iff t.source test red a b).mp e))

#print axioms UnitCongruence.labels
#print axioms UnitCongruence.stable_labels

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
