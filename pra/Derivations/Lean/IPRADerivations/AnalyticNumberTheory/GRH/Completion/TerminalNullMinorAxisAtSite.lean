import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisCanonical
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisDetection

/-! At a site of the same network, the parameters used by the direction
product give the two coefficient identities and the actual retained sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalWeylCoefficientSplit (coefficientAgreement fillingCoordinates)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def expansion (a : Family n) (t b z : PTm n) :=
  let N := nField t
  let m := mField t
  let S := sField t
  let V := vField t
  let L := succ (bound a b N m S V)
  let M := matrix a (eField t) b (qField t) N m S V
  let B := projected a b N m S V
  direction t a.radix z a.count ≐ qmul (factor t a.count)
    (sum (action t a.count) a.diagram a.radix z a.count a.retained) ⋏
  coefficientAgreement M (rightMap B a.coefficients L a.size a.extent) L a.extent ⋏
    coefficientAgreement B (fillingCoordinates M a.coefficients L a.size a.extent) L a.size

theorem site_expansion (T D Z Q s b : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (ok : Γ ⊢[PRAAx] (tupleFamily D s).valid) :
    Γ ⊢[PRAAx] expansion (tupleFamily D s) (entry T s) b (entry Z s) := by
  have lay := setup_at T D Q s h hs
  exact .andI (source_sum (tupleFamily D s) _ _ _ _ _ _ _ _ _ _ lay.andE₁ lay.andE₂ ok)
    (source_coefficients (tupleFamily D s) _ b _ _ _ _ _ lay.andE₁ lay.andE₂ ok)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem expansion_in_model (ok : a.valid (theory M x)) (T Z s b : PTm 1)
    (h : setup T a.records a.Q ∈ theory M x) (hs : lt s a.Q ∈ theory M x) :
    expansion (a.family s) (entry T s) b (entry Z s) ∈ theory M x := by
  have ctx := prepend h (prepend hs (prepend (ok s hs).1 (by simp [Uses] : Uses (theory M x) [])))
  exact close (maximal M x) ctx
    (site_expansion T a.records Z a.Q s b (item ctx 0) (item ctx 1) (item ctx 2))

#print axioms site_expansion
#print axioms expansion_in_model

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
