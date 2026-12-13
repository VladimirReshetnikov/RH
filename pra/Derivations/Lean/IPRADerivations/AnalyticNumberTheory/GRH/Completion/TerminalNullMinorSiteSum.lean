import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteMarked

/-! A single iPRA derivation of the expansion over the family network's retained words at all sites. -/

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

def sumData (X D Z Q : PTm n) := pairT (pairT X D) (pairT Z Q)
ipra_subst sumData

def sumTerm (X D Z Q w : PTm n) :=
  qmul (wordWeight X D Q (retainedBase D Q) w) (wordValue D Z Q (retainedBase D Q) w)
ipra_subst sumTerm

def sumBody : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  sumTerm (fstT p) (sndT p) (fstT q) (sndT q) (var 0)

def sumWords (X D Z Q : PTm n) :=
  GaussianRationalFiniteSum.sum sumBody (pw (retainedBase D Q) Q) (sumData X D Z Q)
ipra_subst sumWords [GaussianRationalFiniteSum.subst_sum]

theorem sum_body_at (X D Z Q w : PTm n) :
    Γ ⊢[PRAAx] inst2 sumBody w (sumData X D Z Q) ≐ sumTerm X D Z Q w := by
  ipra_eval [sumBody,sumData,subst_sumTerm]

theorem product_eq_sum (X D Z Q : PTm n) (hd : Γ ⊢[PRAAx] valid D Q) :
    Γ ⊢[PRAAx] product X D Z Q ≐ sumWords X D Z Q := by
  refine (product_expansion _ _ _ _ hd).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hw] using [subst_sumData,GaussianRationalTupleExpansion.subst_tupleData,
    subst_retainedBase,subst_programData]
  exact (split_word _ _ _ _ _ _).eqTrans (sum_body_at _ _ _ _ _).eqSymm

theorem product_eq_sum_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (valid (var 1) (var 3) ⟶ product (var 0) (var 1) (var 2) (var 3) ≐
      sumWords (var 0) (var 1) (var 2) (var 3)) :=
  closeUniv 4 (.impI (product_eq_sum _ _ _ _ Prf.hyp0))

#print axioms sum_body_at
#print axioms product_eq_sum
#print axioms product_eq_sum_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
