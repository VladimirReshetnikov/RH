import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteTuple
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteProduct

/-! Separate all live summands, and prove every nonzero summand has a valid retained digit at every site. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalFubini (row row_entry row_sum_at)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open TerminalFillingProductAction (fillingValid subst_fillingValid subst_compactActionData subst_retainedFillingCount)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at subst_choiceData
  tupleBody tupleData tuple_body_at subst_tupleData subst_choiceProduct)
open GaussianRationalProductAlgebra (multiplyBody product_multiply product_zero_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem live_word (X D Z Q B w : PTm n) (ok : Γ ⊢[PRAAx] retainedFits Q B D w) :
    let t := programData X D Z
    Γ ⊢[PRAAx] inst2 (GaussianRationalTupleExpansion.tupleBody termBody) w (GaussianRationalTupleExpansion.tupleData B Q t) ≐
      qmul (choiceProduct leftBody B Q w t) (choiceProduct rightBody B Q w t) := by
  intro t
  refine (GaussianRationalTupleExpansion.tuple_body_at _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (product_multiply (choiceBody leftBody) (choiceBody rightBody) Q
    (choiceData B w t))
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] with [ok] using [t,subst_programData,subst_choiceData,subst_retainedFits]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry,
    ← GaussianRationalTupleExpansion.choice_entry]
  exact live_digit _ _ _ _ _ _ (retained_digit _ _ _ _ _ ok hs)

theorem nonzero_fits (X D Z Q B w : PTm n)
    (live : Γ ⊢[PRAAx] neg (inst2 (GaussianRationalTupleExpansion.tupleBody termBody) w (GaussianRationalTupleExpansion.tupleData B Q (programData X D Z)) ≐ qzero)) :
    Γ ⊢[PRAAx] retainedFits Q B D w := by
  unfold retainedFits
  ipra_enter [hs] with [live] using [GaussianRationalTupleExpansion.subst_tupleData,subst_programData,subst_qzero,subst_digit,subst_retainedSize]
  ipra_scope s sh Δ shifting [X,D,Z,Q,B,w]
  ipra_cases (lt_or_le (digit B' w' s) (retainedSize D' s)) as [yes,no] with [live,hs]
  · exact yes
  · exact .botE _ (.impE live (dead_word _ _ _ _ _ _ _ hs no))

#print axioms live_word
#print axioms nonzero_fits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
