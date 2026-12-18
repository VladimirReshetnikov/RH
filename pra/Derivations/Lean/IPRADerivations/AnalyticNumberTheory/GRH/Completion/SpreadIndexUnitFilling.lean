import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide

/-! # Decoding a reference table with identity filling

An identity filling retains every class coordinate exactly, since both
kinds of reference entries are canonical sums. For one coordinate the
stacked row is just the class index. -/

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSide

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianMatrixEnergy (embedded_identity)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (canonical canonical_congr)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open RationalArithmetic (select_one select_zero)
open RationalMatrixAlgebra (identityMat)
open RationalRowSpanGaussianEmbedding (matrix)
open SpreadCodedMatrixAlgebra (rightMap_id_left_at)
open SpreadMatrixTrace (post read)
open TerminalGeneratorReference (referenceClasses at_reference)
open TerminalSourceShortNorm (stacked_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c y N j k : PTm n}

theorem reference_canonical (U m i y G X r j : PTm n) :
    Γ ⊢[PRAAx] canonical (TerminalGeneratorReference.reference U m i y G X r j) := by
  unfold TerminalGeneratorReference.reference
  ipra_cases Common.sg_zero_or_one (monus r j) as [late,early]
  · exact canonical_congr (select_zero _ _ _ late) (sum_canonical _ _ _)
  · exact canonical_congr (select_one _ _ _ early) (sum_canonical _ _ _)

theorem reference_identity (P m i G X r : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hy : Γ ⊢[PRAAx] lt y N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (reference (identityMat N) P m i c N N k G X r) (N*p+y) j ≐
      TerminalGeneratorReference.reference (cell P p j) m i y G X r j := by
  let T := referenceClasses P m i c N k G X r
  have h := at_reference P m i c N k G X r p y j hp hy hj
  have e := read (post (entry T p) k (embedded_identity N)) hy hj
  refine (stacked_row_at (matrix (identityMat N) N N) T c N N k p y j
    (le_trans (Common.one_le_succ _) hy) hp hy hj).eqTrans ?_
  exact e.eqTrans ((rightMap_id_left_at _ _ _ _ _ hy hj).eqTrans
    ((recode_congr h).eqTrans (recode_eq _ (reference_canonical _ _ _ _ _ _ _ _))))

theorem reference_one (P m i G X r : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (reference (identityMat one) P m i c one one k G X r) p j ≐
      TerminalGeneratorReference.reference (cell P p j) m i zero G X r j :=
  (cell_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] p ≐ one*p+zero) (.eqRefl _)).eqTrans
    (reference_identity P m i G X r hp (le_refl one) hj)

#print axioms reference_identity
#print axioms reference_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSide
