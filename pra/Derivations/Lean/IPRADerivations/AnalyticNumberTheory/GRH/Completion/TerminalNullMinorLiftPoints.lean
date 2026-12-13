import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftEntries

/-! Use the digits of a grid word as independent evaluation points for
the polynomial family at each site. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pointBody : PTm 2 := gridPoint (digit (fstT (var 1)) (sndT (var 1)) (var 0))

def points (m Q u : PTm n) := sequence pointBody Q (pairT m u)
ipra_subst points

theorem point_at (m Q u s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (points m Q u) s ≐ gridPoint (digit m u s) := by
  refine (sequence_decode pointBody hs).eqTrans ?_
  ipra_eval [pointBody,subst_gridPoint,subst_digit]

theorem values (D B v m Q u : PTm n) :
    Γ ⊢[PRAAx] choiceProduct valueBody m Q u (right D B v) ≐
      MinorSite.wordValue D (points m Q u) Q B v := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_choiceData,subst_right,subst_points,subst_pairT]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  refine (choice_body_at _ _ _ _ _).eqTrans ((value_at _ _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((choice_body_at _ _ _ _ _).eqTrans (MinorSite.eval_body_at _ _ _ _)).eqSymm
  exact GaussianRationalMonicReduction.evaluate_congr (.eqRefl _) (point_at _ _ _ _ hs).eqSymm

#print axioms point_at
#print axioms values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
