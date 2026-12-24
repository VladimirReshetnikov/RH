import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiGraphLabels
import IPRADerivations.Foundations.GeneratedModels.GraphCover

/-! # Finite covers for the signed Voronoi coefficients

The covering table and the rows chosen in it may vary from unit to
unit. The small graph and its reader are common to all units. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open LeanProofs.IPRA.Foundations.BoundedClasses (graphCovered subst_graphBound)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_imp_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic (representative subst_representative)

variable {D : PRAModel} {x : D.V} {V G : PTm 2} {M m v a w : PTm 1}

theorem graphTests_of_cover (F : ZB)
    (cover : ∀ i : PTm 1, lt i M ∈ theory D x → (gcd i M ≐ one) ∈ theory D x →
      graphCovered D x V m w (inst2 G i a) (rem (representative m (F.val i v)) m)) :
    graphTests V G F M m v a w ∈ theory D x := by
  unfold graphTests
  refine (bounded_iff D x _ ?_ M).mpr ?_
  · exact ⟨trivial,trivial⟩
  intro i hi
  simp only [Fm.subst_imp,Fm.subst_eq,↓Gcd.subst_gcd,subst_graphBound,subst_inst2,
    rem,subst_ap2,subst_representative,ZB.subst_val,Syn.subst_inst_shift,Syn.subst_var,
    Syn.inst_zero]
  refine mem_imp_iff.mpr fun unit => ?_
  simp only [one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] at unit
  exact (cover i hi unit).bound

#print axioms graphTests_of_cover

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
