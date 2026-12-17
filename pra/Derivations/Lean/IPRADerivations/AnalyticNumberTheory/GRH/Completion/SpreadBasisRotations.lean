import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRepeated
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTransitionFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationBases

/-! # Source classes indexed by scalar residues

Use one representative at the enlarged level and attach the complete
box of scalar residues to it. In these coordinates rotating a residue
does not change the marked fibre. The short bases and the local frames
are copied from the enlarged level. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.RepeatedTables (repeatEach subst_repeatEach)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open RationalBlockProjection (constantOnBoxes constantRow rotations rotation_laws
  rotations_invariant rotations_gauges)
open RationalCyclicAction (commuting periodic traceBound invariantFamily integralGauges
  subst_commuting subst_periodic subst_traceBound subst_invariantFamily subst_integralGauges)
open RationalFullRankSolver (fullColumns)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open SourceCoefficientReductionCellDiagram (cellDiagram)
open TerminalReferenceGram (count)
open TerminalSourceFamilyTable (familyAt tableSize columns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalarMoves (S q c z f B : PTm n) :=
  rotations (succ z) f B (count (cellDiagram S q c) (columns S))

def scalarTest (p S q c C Q k f z B : PTm n) :=
  let L := pw (succ z) f
  sumTest p S q c (repeatEach C L B) (repeatEach Q L B) k f (L*B)

def scalarBasis (S q c Y X k f z B : PTm n) :=
  let L := pw (succ z) f
  sumBasis S q c (repeatEach Y L B) (repeatEach X L B) k f (L*B)

theorem constant_metric (D d L B : PTm n) :
    Γ ⊢[PRAAx] constantOnBoxes (metricList D d (L*B)) L B := by
  unfold constantOnBoxes constantRow
  ipra_enter [hi,hj,_eq] using [subst_metricList,subst_entry,quo]
  ipra_scope [i,j] sh Δ shifting [D,d]
  exact (metricList_at D' d' hi).eqTrans (metricList_at D' d' hj).eqSymm

theorem constant_test (p D d C Q k f L B : PTm n) :
    Γ ⊢[PRAAx] constantOnBoxes
      (testList p D d (repeatEach C L B) (repeatEach Q L B) k f (L*B)) L B := by
  unfold constantOnBoxes constantRow
  ipra_enter [hi,hj,eq] using [subst_testList,subst_entry,subst_repeatEach,quo]
  exact repeated_test_eq _ _ _ _ _ _ _ hi hj eq

variable {p S q c k f z B G Z m s Y X C Q J T : PTm n}

theorem scalar_laws (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (code : Γ ⊢[PRAAx] T ≐ scalarMoves S q c z f B)
    (form : Γ ⊢[PRAAx] matEq (sumMetric S q c (pw (succ z) f * B)) (metricGram G Z m s) s s) :
    Γ ⊢[PRAAx] commuting T s f ⋏ periodic T s (succ z) f ⋏ traceBound T s (succ z) f s ⋏
      invariantFamily G Z T m s f := by
  ipra_rw [code] using [subst_commuting,subst_periodic,subst_traceBound,subst_invariantFamily]
  have laws := rotation_laws z f B (count (cellDiagram S q c) (columns S)) dim
  ipra_rcases laws as ⟨comm,period,trace⟩
  exact .andI comm (.andI period (.andI trace (rotations_invariant dim form (constant_metric _ _ _ _))))

theorem scalar_gauges (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S q c (pw (succ z) f * B))
    (code : Γ ⊢[PRAAx] T ≐ scalarMoves S q c z f B)
    (inputs : Γ ⊢[PRAAx] listInputs p S q c Y X C Q k f J B) :
    let H := scalarTest p S q c C Q k f z B
    Γ ⊢[PRAAx] fullColumns H s s ⋏ integralGauges p H T s f := by
  dsimp only
  have hd := Common.one_le_succ (Γ := Γ) z
  have h := ranks_of_inputs (repeated_inputs (pw_one_le hd f) inputs)
  refine .andI (full_sum_test hp hc ht dim h) ?_
  ipra_rw [code] using [subst_integralGauges]
  exact rotations_gauges hp hd dim (regular_tests hp hc ht h) (constant_test _ _ _ _ _ _ _ _ _)

#print axioms scalar_laws
#print axioms scalar_gauges

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
