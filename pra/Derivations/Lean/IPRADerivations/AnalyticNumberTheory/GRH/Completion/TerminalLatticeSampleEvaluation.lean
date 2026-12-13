import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSparseSizes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDomainProducer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseRank

/-! Over the quotient domain one nonzero evaluation already
detects a nonzero remainder. The evaluation point is arbitrary and
need not be an exact or approximate root of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open GaussianRationalHorner (hornerF horner_succ horner_zero horner_congr_entries qzero evaluate)
open GaussianRationalPolynomialBuffers (zeros zeros_lookup zeros_prefix)
open GaussianPolynomialMonicCompanion (rowShape values_lookup values_length)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open RationalGaussianEmbedding (embed scalarZero embed_canonical)
open RationalBivariateGaussianEmbedding (embedded_row_length)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at)
open TerminalQuotientKernel (zeroAt subst_zeroAt at_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_value (G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (scalarRows G m) i ≐ embed (GaussianPolynomialDeterminantTerms.cell G i zero) := by
  let M := RationalRowSpanGaussianEmbedding.matrix G m one
  let z : PTm n := embed scalarZero
  have h := embedded_row_length G m one i hi
  have start := (qmul_congr (horner_zero (entry M i) z (Γ := Γ)) (.eqRefl z)).eqTrans (qmul_zero_left _)
  exact (values_lookup M m z i hi).eqTrans
    ((congrAp3 hornerF h (.eqRefl _) (.eqRefl _)).eqTrans
      ((horner_succ _ _ _).eqTrans ((qadd_congr start (matrix_lookup G m one i zero hi (le_refl one))).eqTrans
        (qzero_add _ (embed_canonical _)))))

theorem evaluation_zero (G m z : PTm n) (h : Γ ⊢[PRAAx] zeroAt G m) :
    Γ ⊢[PRAAx] evaluate (scalarRows G m) z ≐ qzero := by
  refine (congrAp3 hornerF (values_length (RationalRowSpanGaussianEmbedding.matrix G m one) m (embed scalarZero)) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_congr_entries (scalarRows G m) (zeros m) z m m ?_ (le_refl _)).eqTrans
      (zeros_prefix m z m (le_refl _)))
  ipra_enter [hi] with [h] using [subst_zeroAt,subst_scalarRows]
  exact (row_value _ _ _ hi).eqTrans ((at_cell _ _ _ h hi).eqTrans (zeros_lookup _ _ hi).eqSymm)

theorem sample_detects (G m L i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] neg (entry (sampledValues G m L) i ≐ qzero)) :
    Γ ⊢[PRAAx] neg (zeroAt G m) := by
  exact .impI (h.wk.impE ((sampled_value_at G m L i hi.wk).eqTrans
    (evaluation_zero G m (entry L i) Prf.hyp0)))

#print axioms row_value
#print axioms evaluation_zero
#print axioms sample_detects

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
