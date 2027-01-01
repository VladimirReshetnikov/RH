import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelUpdate
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectionPairing
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianMultinomialKernel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalBlockSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianVariableBlocks

/-! # The inner product of flattened labels

The variables for a square matrix occupy a consecutive block, one
column at a time. The inner product on such a block is the Frobenius
pairing, and the full sum uses the individual sizes of the groups. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.VariableBlocks (subst_start)
open GaussianMultinomial (pairsBody)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalBlockSums (block_body_at sum_blocks)
open GaussianRationalConjugation (point subst_point point_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadMatrixTrace (diagonal_at)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadProjectionPairing (pairing subst_pairing)
open TerminalFillingProductAction (dimension subst_dimension)
open TerminalNullFrame.MinorSubst (evaluation_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E M p i j : PTm n}

theorem groupEvaluations_cell (w : PTm n) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry E p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry E p))) :
    Γ ⊢[PRAAx] cell (entry (groupEvaluations E w M) p) i j ≐ entry w (coordinateIndex E p i j) := by
  ipra_rw [groupEvaluations_at E w hp] using [subst_cell]
  refine (evaluation_at _ _ _ _ _ hi hj).eqTrans (entry_congr (.eqRefl _) ?_)
  simpa only [inst2,Syn.subst_var,Matrix.cons_val_zero] using
    read_coordinate (matrices_read (var 0) E M zero) hp hi hj

private theorem pair_at (X Y i : PTm n) :
    Γ ⊢[PRAAx] inst2 pairsBody i (pairT X Y) ≐ qmul (point (entry X i)) (entry Y i) := by
  ipra_eval [pairsBody,subst_qmul,subst_point,subst_entry]

private theorem pair_cell (X Y : PTm n) (hp : Γ ⊢[PRAAx] lt p M)
    (hi : Γ ⊢[PRAAx] lt i (dimension (entry E p))) (hj : Γ ⊢[PRAAx] lt j (dimension (entry E p))) :
    let m := dimension (entry E p)
    let U := entry (groupEvaluations E X M) p
    let V := entry (groupEvaluations E Y M) p
    Γ ⊢[PRAAx] qmul (cell (adjoint U m m) j i) (cell V i j) ≐
      inst2 pairsBody (coordinateIndex E p i j) (pairT X Y) := by
  dsimp only
  exact ipra_chain [qmul_congr ((adjoint_at _ _ _ _ _ hi hj).eqTrans
    (point_congr (groupEvaluations_cell X hp hi hj))) (groupEvaluations_cell Y hp hi hj),
    ← pair_at _ _ _]

theorem group_pairing (X Y : PTm n) (hp : Γ ⊢[PRAAx] lt p M) (E : PTm n) :
    let m := dimension (entry E p)
    let U := entry (groupEvaluations E X M) p
    let V := entry (groupEvaluations E Y M) p
    Γ ⊢[PRAAx] pairing U V m m ≐ sum (offB pairsBody) (m*m) (pairT (coordinateCount E p) (pairT X Y)) := by
  dsimp only
  refine Prf.eqTrans ?_ (sum_blocks _ _ _ _).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hp] using [subst_rightMap,subst_adjoint,subst_entry,subst_groupEvaluations,
    subst_dimension,subst_coordinateCount]
  rw [diagonal_at]
  refine (right_map_cell _ _ _ _ _ _ _ hj hj).eqTrans (Prf.eqTrans ?_ (block_body_at _ _ _ _).eqSymm)
  refine Prf.eqTrans ?_ (sum_index_congr _ (.eqRefl _) (congrPairT (mul_comm _ _) (.eqRefl _)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hj] using [subst_scalarData,subst_adjoint,subst_entry,subst_groupEvaluations,
    subst_dimension,subst_coordinateCount]
  exact ipra_chain [scalar_body_at _ _ _ _ _,pair_cell _ _ hp hi hj,← offset_at _ _ _ _,← offset_at _ _ _ _]

def groupPairingBody : PTm 2 :=
  let m := dimension (entry (fstT (var 1)) (var 0))
  let u := sndT (var 1)
  pairing (entry (fstT u) (var 0)) (entry (sndT u) (var 0)) m m

def groupPairing (E U V M : PTm n) := sum groupPairingBody M (pairT E (pairT U V))

ipra_subst groupPairing

theorem groupPairingBody_at (E U V p : PTm n) :
    let m := dimension (entry E p)
    Γ ⊢[PRAAx] inst2 groupPairingBody p (pairT E (pairT U V)) ≐ pairing (entry U p) (entry V p) m m := by
  dsimp only
  ipra_eval! [groupPairingBody,subst_pairing,subst_entry,subst_dimension]

theorem label_pairing (E X Y M : PTm n) :
    Γ ⊢[PRAAx] groupPairing E (groupEvaluations E X M) (groupEvaluations E Y M) M ≐
      sum pairsBody (coordinateCount E M) (pairT X Y) := by
  refine GaussianVariableBlocks.flatten coordinateLength groupPairingBody pairsBody M E _ _ ?_
  unfold GaussianVariableBlocks.rows
  ipra_enter [hp] using [subst_sum,subst_start,subst_groupEvaluations]
  rw [coordinateLength_at]
  exact (groupPairingBody_at _ _ _ _).eqTrans (group_pairing _ _ hp _)

#print axioms groupEvaluations_cell
#print axioms group_pairing
#print axioms subst_groupPairing
#print axioms groupPairingBody_at
#print axioms label_pairing

end LeanProofs.IPRA.Analysis.GaussianFillingAction
