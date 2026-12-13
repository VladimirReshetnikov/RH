import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotMonomial

/-! Accumulate one monomial per source term in the sparse row. The
buffer length stays fixed through all partial sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearPiece (M i b H a : PTm n) :=
  let c := cell M i a
  linearMonomial (sndT c) (pw b (fstT c)) H
ipra_subst linearPiece [subst_cell,subst_linearMonomial]

def linearBufferData (M i b H : PTm n) := pairT (pairT M i) (pairT b H)
ipra_subst linearBufferData

def linearBufferStart : PTm 1 := zeros (succ (sndT (sndT (var 0))))

def linearBufferStep : PTm 3 :=
  let u := fstT (var 2)
  let v := sndT (var 2)
  added (var 1) (linearPiece (fstT u) (sndT u) (fstT v) (sndT v) (var 0)) (succ (sndT v))

def linearPolynomial (M m i b H : PTm n) :=
  ap2 (rec2 linearBufferStart linearBufferStep) m (linearBufferData M i b H)
ipra_subst linearPolynomial

theorem linear_polynomial_zero (M i b H : PTm n) :
    Γ ⊢[PRAAx] linearPolynomial M zero i b H ≐ zeros (succ H) := by
  refine (rec2_zero linearBufferStart linearBufferStep (linearBufferData M i b H)).eqTrans ?_
  ipra_eval [linearBufferStart,linearBufferData,subst_zeros]

theorem linear_polynomial_step (M m i b H : PTm n) :
    Γ ⊢[PRAAx] linearPolynomial M (succ m) i b H ≐
      added (linearPolynomial M m i b H) (linearPiece M i b H m) (succ H) := by
  refine (rec2_succ linearBufferStart linearBufferStep m (linearBufferData M i b H)).eqTrans ?_
  ipra_eval [linearBufferStep,linearBufferData,linearPolynomial,subst_added,subst_linearPiece]

theorem linear_polynomial_length (M m i b H : PTm n) :
    Γ ⊢[PRAAx] length (linearPolynomial M m i b H) ≐ succ H := by
  ipra_induct_upto m using [subst_length,subst_linearPolynomial]
  · exact (congrFst (linear_polynomial_zero _ _ _ _)).eqTrans (zeros_length _)
  · ipra_step [_ih,_ha] using [subst_length,subst_linearPolynomial]
    exact (congrFst (linear_polynomial_step _ _ _ _ _)).eqTrans (added_length _ _ _)

#print axioms linear_polynomial_zero
#print axioms linear_polynomial_step
#print axioms linear_polynomial_length

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
