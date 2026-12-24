import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDigitLine
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormCutoff
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormOnLine
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTranslatedLine
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDigitBox

/-! # The norm cutoff on a translated digit box

Subtract an integral center before testing the absolute determinant
of the multiplication matrix. Each coordinate line has an integral
affine continuation to the extra endpoint required by the grid
comparison. Its variation is at most twice the dimension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalMinimum (choose subst_choose)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalStarAlgebraTraceForm (regRep subst_regRep stdCol)

def gridTest (E C A d t : PTm 1) : PTm 2 :=
  let y := (var 1 : PTm 2)
  let m := inst1 d y
  let X := RationalDigitColumns.column m (inst1 A y) (var 0)
  let v := matSub X (inst1 C y) m one
  choose (weight (regRep (inst1 E y) m v) m) (inst1 t y)

theorem gridTest_at (E C A d t v : PTm 1) :
    inst2 (gridTest E C A d t) v (var 0) =
      choose (weight (regRep E d (matSub (RationalDigitColumns.column d A v) C d one)) d) t := by
  simp only [gridTest,inst2,subst_choose,subst_weight,subst_regRep,subst_matSub,
    RationalDigitColumns.subst_column,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

theorem grid_regular {M : PRAModel} {x : M.V} {E C A d : PTm 1} (t : PTm 1)
    (basis : integerBasis E d ∈ theory M x) (hc : integerRect C d one ∈ theory M x)
    (ha : le one A ∈ theory M x) :
    ResidueGrid.regular M x (gridTest E C A d t) A d (d+d) := by
  intro i hi u _
  let P := matSub (base A d i u) C d one
  have hp : integerRect P d one ∈ theory M x := by
    ipra_derive [hc]
    exact integer_translate (RationalDigitColumns.integer _ _ _) hc
  have hq := ipra_fact [hi] => RationalNegacyclic.integer_standard hi
  refine ⟨normCutoff E P (stdCol d i) d t,norm_variation t A basis hp hq,?_⟩
  intro v _ same
  rw [gridTest_at,normCutoff_at]
  ipra_derive [basis,hp,hq,hc,line := digit_line ha hi same]
  have eq := translate C line
  have norm := norm_on_line basis hp hq (integer_translate (RationalDigitColumns.integer _ _ _) hc) eq
  exact Common.congrEqb (congrMonus norm (.eqRefl _)) (.eqRefl _)

#print axioms gridTest_at
#print axioms grid_regular

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
