import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineSumVariation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularAffineNorm

/-! # Variation of a multiplication-matrix norm cutoff on a line

Count a coordinate vector when the absolute determinant of its
multiplication matrix is at most t. The number of changes along
any integral line is bounded by twice the dimension. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAffineDeterminant

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalMinimum (choose subst_choose)
open RuntimePermutationWords (count)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (regRep subst_regRep)
open RowVariation (boundedIndicator)

def normCutoff (E P Q d t : PTm 1) : PTm 2 :=
  let y := (var 1 : PTm 2)
  let m := inst1 d y
  let u := column (inst1 P y) (inst1 Q y) m (var 0)
  choose (weight (regRep (inst1 E y) m u) m) (inst1 t y)

theorem normCutoff_at (E P Q d t i : PTm 1) :
    inst2 (normCutoff E P Q d t) i (var 0) =
      choose (weight (regRep E d (column P Q d i)) d) t := by
  simp only [inst2,normCutoff,subst_choose,subst_weight,subst_regRep,subst_column,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem norm_variation {M : PRAModel} {x : M.V} {E P Q d : PTm 1} (t N : PTm 1)
    (basis : integerBasis E d ∈ theory M x)
    (hp : integerRect P d one ∈ theory M x) (hq : integerRect Q d one ∈ theory M x) :
    boundedIndicator M x (normCutoff E P Q d t) N (d+d) := by
  refine AffineDifference.absolute_variation (coeff (regRep E d P) d) (coeff (regRep E d Q) d)
    (orientation d) d (count d) t N ?_
  intro i _
  rw [normCutoff_at]
  ipra_derive [basis,hp,hq]
  exact Common.congrEqb (congrMonus (regular_weight i basis hp hq) (.eqRefl _)) (.eqRefl _)

#print axioms normCutoff_at
#print axioms norm_variation

end LeanProofs.IPRA.Analysis.RationalAffineDeterminant
