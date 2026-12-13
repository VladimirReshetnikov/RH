import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernaryEntry

/-! Successive integral powers of the matrix giving the divided
difference of a transition. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadCodedKroneckerDeterminant (isIntCell isIntCell_congr integerCells integerRow integerCells_at
  subst_integerCells subst_integerRow subst_isIntCell isIntCell_signed eq_signed_of_isIntCell)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr subst_signed)
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)

variable {A B D N X Y U V i j a b : PTm n}
local notation "triple" => signed (num 3) zero


def powBase : PTm 1 := matId (sndT (var 0))
def powBody : PTm 3 :=
  let N := sndT (var 2)
  rightMap (var 1) (fstT (var 2)) N N N

def iter (D N j : PTm n) := ap2 (rec2 powBase powBody) j (pairT D N)
ipra_subst iter

theorem iter_zero (D N : PTm n) : Γ ⊢[PRAAx] iter D N zero ≐ matId N := by
  refine (rec2_zero powBase powBody (pairT D N)).eqTrans ?_
  simp only [powBase,subst_matId,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [snd_pair] using [subst_matId]

theorem iter_step (D N j : PTm n) :
    Γ ⊢[PRAAx] iter D N (succ j) ≐ rightMap (iter D N j) D N N N := by
  refine (rec2_succ powBase powBody j (pairT D N)).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 powBody j (iter D N j) (pairT D N) ≐ _
  ipra_eval [powBody,subst_rightMap]

private def intSyntax (A N : PTm n) : BFm n :=
  let x := cell (Syn.shift (Syn.shift A)) (var 1) (var 0)
  .all N (.all (Syn.shift N) (.and (.eq (RationalSupMetric.denominatorOf (fstT x)) one)
    (.eq x (RationalGaussianEmbedding.embed (fstT x)))))

theorem iter_integer (j : PTm n) (h : Γ ⊢[PRAAx] integerCells D N) :
    Γ ⊢[PRAAx] integerCells (iter D N j) N := by
  ipra_binduct j (intSyntax (iter (Syn.shift D) (Syn.shift N) (var 0)) (Syn.shift N))
    using [subst_integerCells,subst_iter]
  · ipra_rw [iter_zero] using [subst_integerCells]
    exact SpreadNeighborSplitChart.id_integer _
  · ipra_step [ih] with [h] using [subst_integerCells,subst_iter]
    ipra_rw [iter_step] using [subst_integerCells]
    exact integerCells_rightMap ih h

#print axioms iter_zero
#print axioms iter_step
#print axioms iter_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
