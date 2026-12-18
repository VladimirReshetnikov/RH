import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisFillingGram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSimultaneous

/-! # The intrinsic source metric as a Euclidean Gram matrix

Use the very same inverse lists as in the local tests. All colours
have unit inputs, including unequal row sizes and empty fibres. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_decode)
open LeanProofs.IPRA.Foundations.RepeatedTables (repeatEach subst_repeatEach repeat_at)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowIndependence (subst_transpose)
open RationalBlockTriangular (transpose_identityMat)
open RationalDeterminantFamily (orthogonal subst_orthogonal units orthogonal_units)
open RationalFillingAction (orthogonalInputs subst_orthogonalInputs subst_size)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalSourceFamilyTable (columns subst_columns familyAt tableSize)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S q c k f z B s r L : PTm n}

theorem colour_orthogonal (S q c : PTm n) :
    Γ ⊢[PRAAx] orthogonalInputs (cellDiagram S q c) (byColour S (colourUnits S q)) (columns S) := by
  unfold orthogonalInputs
  ipra_enter [hj] using [subst_cellDiagram,subst_byColour,subst_colourUnits,subst_columns,
    subst_size,subst_entry,subst_matEq,subst_matMul,subst_identityMat,subst_transpose]
  ipra_scope j sh Δ shifting [S,q,c]
  ipra_rw [colour_unit S' q' c' j hj] using [subst_matEq,subst_matMul,subst_transpose]
  exact matEq_trans (matMul_congr_left _ _ _ _ (transpose_identityMat _)) (matMul_id_left _ _ _)

theorem partner_orthogonal (S q c k f B : PTm n) :
    Γ ⊢[PRAAx] orthogonalLists (cellDiagram S q c) (columns S)
      (fillingPartners S q c (unitClasses S q B) B) (determinantPartners (unitFactors k f B) k f B)
      k f B := by
  unfold orthogonalLists
  ipra_enter [hi] using [subst_cellDiagram,subst_columns,subst_fillingPartners,subst_unitClasses,
    subst_determinantPartners,subst_unitFactors,subst_orthogonalInputs,subst_orthogonal,subst_entry]
  ipra_scope i sh Δ shifting [S,q,c,k,f,B]
  have a : Δ ⊢[PRAAx] entry (unitClasses S' q' B') i ≐ colourUnits S' q' :=
    sequence_decode (var 1) (x := colourUnits S' q') hi
  have x : Δ ⊢[PRAAx] entry (unitFactors k' f' B') i ≐ units k' f' :=
    sequence_decode (var 1) (x := units k' f') hi
  ipra_rw [fillingPartners_at S' q' c' (unitClasses S' q' B') hi,
    determinantPartners_at (unitFactors k' f' B') k' f' hi,a,x] using
    [subst_orthogonalInputs,subst_orthogonal,subst_partner,RationalDeterminantFamily.subst_inverse]
  exact .andI (RationalFillingAction.inverse_orthogonal (colour_orthogonal _ _ _))
    (RationalDeterminantFamily.inverse_orthogonal (orthogonal_units _ _))

theorem repeat_orthogonal {D d C Q : PTm n} (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] orthogonalLists D d C Q k f B) :
    Γ ⊢[PRAAx] orthogonalLists D d (repeatEach C L B) (repeatEach Q L B) k f (L*B) := by
  unfold orthogonalLists
  ipra_enter [hi] with [hL,h] using [subst_orthogonalLists,subst_orthogonalInputs,subst_orthogonal,
    subst_repeatEach,subst_entry]
  ipra_scope i sh Δ shifting [C,Q]
  ipra_rw [repeat_at C' hi,repeat_at Q' hi] using [subst_orthogonalInputs,subst_orthogonal]
  exact orthogonal_at h (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hL) hi)

def unitReadout (S q c k f z B : PTm n) :=
  let L := pw (succ z) f
  let C := fillingPartners S q c (unitClasses S q B) B
  let Q := determinantPartners (unitFactors k f B) k f B
  readout (cellDiagram S q c) (columns S) (repeatEach C L B) (repeatEach Q L B) k f (L*B)

def readoutRows (S q c f z B : PTm n) :=
  pw (succ z) f * B * retainedFillingCount (cellDiagram S q c) (columns S)

ipra_subst unitReadout [subst_readout,subst_cellDiagram,subst_columns,subst_repeatEach,
  subst_fillingPartners,subst_determinantPartners,subst_unitClasses,subst_unitFactors]
ipra_subst readoutRows [subst_retainedFillingCount,subst_cellDiagram,subst_columns]

theorem unit_gram (k : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B)) :
    let b := readoutRows S q c f z B
    Γ ⊢[PRAAx] matEq (metricGram (identityMat b) (unitReadout S q c k f z B) b s)
      (sumMetric S q c (pw (succ z) f * B)) s s := by
  intro b
  ipra_rw [dim] using [subst_matEq,subst_metricGram]
  exact readout_gram (occupied_valid S q c hc ht)
    (repeat_orthogonal (pw_one_le (Common.one_le_succ z) f) (partner_orthogonal S q c k f B))

#print axioms colour_orthogonal
#print axioms partner_orthogonal
#print axioms unit_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
