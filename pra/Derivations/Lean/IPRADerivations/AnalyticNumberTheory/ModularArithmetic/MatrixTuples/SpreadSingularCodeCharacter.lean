import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeFactor
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleCharacter

/-! # Testing simultaneous model characters in survivor order

The trace is read on the identity fiber of the inactive prime.
The resulting bound uses exactly the survivor count and the reverse
conjugation action of the active prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open Simultaneous (args total factor factorModulus factorRank factorSize subst_factorModulus
  subst_factorRank coordinate subst_coordinate conjugates conjugatesAt subst_conjugatesAt)
open RationalArgmin (rationalEq rationalLE subst_rationalEq subst_rationalLE)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalProjectedEnergy (ProjectionData)
open RationalProjectedEnergy.ProjectionData (traceRestriction)
open RationalSignedPairing (correlations subst_correlations)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open SpreadSplit (parameters subst_parameters reverseConjugate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool}
    {q p d f s x y : PTm n} {B H : PTm 2}

theorem coordinate_eq (side : Bool) (q p d f i : PTm n) :
    let w := Tuple.args (factorModulus side q p) d f
    Γ ⊢[PRAAx] coordinate side toGroupBody q p d f w i ≐ groupFactor side q p d f i :=
  toGroup_at _ _ _ _

theorem factor_conjugates (side : Bool) (f y : PTm n)
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d) :
    let m := factorModulus side q p
    Γ ⊢[PRAAx] conjugates side toGroupBody reverseConjugate q p d f (Tuple.args m d f)
      (pairT (parameters m d f) y) := by
  dsimp only
  unfold conjugates
  ipra_enter [hg] with [hq,hp] using
    [subst_field,subst_conjugatesAt,subst_factorModulus,subst_parameters,Tuple.subst_args]
  unfold conjugatesAt
  ipra_enter [hi] with [hq,hp,hg] using
    [subst_field,subst_coordinate,subst_factorModulus,subst_parameters,Tuple.subst_args,
      Simultaneous.subst_args,Simultaneous.subst_total,subst_inst2]
  ipra_rw [coordinate_eq,coordinate_eq,coordinate_eq] using [subst_inst2]
  exact groupFactor_conjugation side _ hq hp hg hi

def tracesOn (side : Bool) (B H : PTm 2) (q p d f s x y : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    (factorRank (!side) (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0) ≐ zero) ⟶
    rationalEq (inst2 H (groupFactor side (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (var 0)) (Syn.shift y)) (matTrace (inst2 B (var 0) (Syn.shift x)) (Syn.shift s)))

ipra_subst tracesOn [subst_factorRank,subst_groupFactor,subst_inst2,subst_matTrace,subst_rationalEq,
  Syn.shift_subst,Syn.subst_shift]

theorem trace_restriction (read : Γ ⊢[PRAAx] tracesOn side B H q p d f s x y) :
    Γ ⊢[PRAAx] traceRestriction side B H toGroupBody q p d f s x y
      (Tuple.args (factorModulus side q p) d f) := by
  unfold traceRestriction
  ipra_enter [hi,hit] using [subst_factorRank,subst_coordinate,subst_factorModulus,Tuple.subst_args,
    subst_inst2,subst_matTrace,subst_rationalEq]
  ipra_rw [coordinate_eq] using [subst_inst2,subst_rationalEq]
  exact (read.allOpen.wk.wk.impE hi).impE hit

theorem character_by_factor (D : ProjectionData n) (z : PTm n)
    (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (read : Γ ⊢[PRAAx] tracesOn side D.model H q p d f s D.modelArg y)
    (bound : let m := factorModulus side q p
      let G := survivors m d f
      Γ ⊢[PRAAx] rationalLE (correlations reverseConjugate H G G (pairT (parameters m d f) z) y)
        (natCode (G*(two*(s*s))))) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] (D.onFiber (factor (!side)) u zero s).characterTest s N u := by
  have h := factor_field side hq hp
  refine D.characterTest_factor hq.andE₁ hp.andE₁ (tuple_permutation f h)
    (factor_conjugates side f z hq hp) (trace_restriction read) ?_
  dsimp only [factorSize]
  ipra_rw [tuple_total f h] using [subst_rationalLE,subst_correlations,subst_natCode]
  exact bound

#print axioms factor_conjugates
#print axioms character_by_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
