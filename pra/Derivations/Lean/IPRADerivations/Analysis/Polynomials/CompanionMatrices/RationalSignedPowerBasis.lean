import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegerRows
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarRows
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusSyntax
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedColumn
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal

/-! # A rational power-basis polynomial from a signed integer program

The constructor stores its coefficients in descending degree, as
width-one rows. Reading them by exponent recovers the original order. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalSignedPowerBasis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsIntegerScalars (denominator_congr)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_pred slot_range slot_complement)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at data subst_data)
open GaussianSignedScalar (code_denominator signed)
open RationalGaussianEmbedding (embed_congr)
open RationalMonicAction (integer_singleton)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalScalarRows (rows subst_rows read_cell)
open RationalSignedSquares (encode encode_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vector (b : ZB) (m y : PTm n) := sequence (reverseBody (encode b)) m (data m y)
def polynomial (b : ZB) (m y : PTm n) := rows (vector b m y) m

ipra_subst vector [subst_sequence,subst_data]
ipra_subst polynomial [subst_rows,subst_vector]

theorem size (b : ZB) (m y : PTm n) :
    Γ ⊢[PRAAx] length (polynomial b m y) ≐ m :=
  sequence_length _ _ _

theorem shaped (b : ZB) (m y : PTm n) :
    Γ ⊢[PRAAx] rowShape (polynomial b m y) m zero :=
  RationalScalarRows.shaped _ _

theorem cell_code (b : ZB) (m y i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (polynomial b m y) i zero ≐ inst2 (encode b) (slot m i) y :=
  (RationalScalarRows.cell_at (vector b m y) m i hi).eqTrans
    ((sequence_decode (reverseBody (encode b)) (x := data m y) hi).eqTrans
      (reverse_body_at (encode b) i m y))

theorem integer (b : ZB) (m y : PTm n) :
    Γ ⊢[PRAAx] integerRows (polynomial b m y) m zero := by
  unfold integerRows
  ipra_enter [hi] using [subst_polynomial]
  ipra_scope i sh Δ
  have e := cell_code b (sh m) (sh y) i hi
  rw [encode_at] at e
  exact integer_singleton ((denominator_congr e).eqTrans (code_denominator _))

theorem coefficient_signed (b : ZB) (m y i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] coefficient (scalarRows (polynomial b m y) m) (pred m) i ≐
      signed (b.val i y).pos (b.val i y).neg := by
  have hm := le_trans (Common.one_le_succ i) hi
  have r := slot_range m i hi
  have e := (cell_code b m y _ r).eqTrans
    (congrInst2 (encode b) (slot_complement m i hi) (.eqRefl y))
  rw [encode_at] at e
  exact (entry_congr (.eqRefl _) (slot_pred m i hm).eqSymm).eqTrans
    ((read_cell _ _ _ r).eqTrans (embed_congr e))

#print axioms size
#print axioms shaped
#print axioms cell_code
#print axioms integer
#print axioms coefficient_signed

end LeanProofs.IPRA.Analysis.RationalSignedPowerBasis
