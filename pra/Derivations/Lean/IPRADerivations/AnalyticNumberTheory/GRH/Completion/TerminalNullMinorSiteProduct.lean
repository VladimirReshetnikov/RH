import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteRow

/-! The site product expands into a sum over precisely the word space used by network straightening. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valid (D Q : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶
    fillingValid (diagram (Syn.shift D) (var 0)) (count (Syn.shift D) (var 0)))
ipra_subst valid [Syn.subst_shift,Syn.shift_subst]

theorem valid_at (D Q s : PTm n) (h : Γ ⊢[PRAAx] valid D Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] fillingValid (diagram D s) (count D s) := by
  ipra_elim h at s with [hs] using [valid,subst_fillingValid,subst_diagram,subst_count]

def product (X D Z Q : PTm n) := qprod valueBody Q (programData X D Z)
ipra_subst product

def expansion (X D Z Q : PTm n) :=
  GaussianRationalTupleExpansion.tupleSum termBody (retainedBase D Q) Q (programData X D Z)
ipra_subst expansion [GaussianRationalTupleExpansion.subst_tupleSum]

theorem product_expansion (X D Z Q : PTm n) (hd : Γ ⊢[PRAAx] valid D Q) :
    Γ ⊢[PRAAx] product X D Z Q ≐ expansion X D Z Q := by
  refine Prf.eqTrans ?_ (GaussianRationalTupleExpansion.expansion_total _ _ _ _)
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] with [hd] using [subst_valid,subst_programData,subst_retainedBase,subst_pairT]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (value_body_at _ _ _ _).eqTrans
    ((local_sum _ _ _ _ _ hs (valid_at _ _ _ hd hs)).eqTrans (row_sum_at _ _ _ _).eqSymm)

#print axioms valid_at
#print axioms product_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
