import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitWordList
import IPRADerivations.Foundations.GeneratedModels.ClassListLabels

/-! # List the unit classes using a bounded height box -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory ClassList)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalColumnHeight (height)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n H v w i : PTm 1}
variable {R : PTm 1 → PTm 1 → Prop} {T : PTm 3}

def unitClasses (p : OrderProgram) (H : PTm 1) (T : PTm 3) : ClassList :=
  ⟨RationalColumnSearch.count p.d H,unitWords p H,T⟩

theorem UnitCongruence.cover (h : UnitCongruence M x p R)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (test : UnitComparison M x p R T) (red : UnitReduction M x p R H) :
    (unitClasses p H T).Cover M x (UnitColumn M x p) := by
  refine ⟨fun {i} _ => word_unit ord H i,?_,?_,?_,?_⟩
  · intro v a
    obtain ⟨w,b,hw,r⟩ := red a
    obtain ⟨i,hi,e⟩ := b.word ord hw
    have z := word_unit ord H i
    exact ⟨i,hi,(test z a).mpr (h.trans z b a (h.congr z b e) r)⟩
  · intro v a
    exact (test a a).mpr (h.refl a)
  · intro v w a b e
    exact (test b a).mpr (h.symm a b ((test a b).mp e))
  · intro u v w a b c e f
    exact (test a c).mpr (h.trans a b c ((test a b).mp e) ((test b c).mp f))

theorem UnitCongruence.label_iff (h : UnitCongruence M x p R)
    (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (test : UnitComparison M x p R T) (red : UnitReduction M x p R H)
    (a : UnitColumn M x p v) (b : UnitColumn M x p w) :
    (read (unitClasses p H T).label v ≐ read (unitClasses p H T).label w) ∈ theory M x ↔
      R v w :=
  ((h.cover ord test red).label_iff a b).trans (test a b)

#print axioms UnitCongruence.cover
#print axioms UnitCongruence.label_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
