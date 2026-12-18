import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicKernel
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingDiagonal

/-! Over the quotient domain one nonzero evaluation already
detects a nonzero remainder. The evaluation point is arbitrary and
need not be an exact or approximate root of the modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (hornerF horner_congr_entries qzero evaluate)
open GaussianRationalPolynomialBuffers (zeros zeros_lookup zeros_prefix)
open GaussianPolynomialMonicCompanion (values_length)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at)
open RationalMonicKernel (zeroAt subst_zeroAt at_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalScalarRows (row_value)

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

namespace LeanProofs.IPRA.Analysis.RationalMonicEvaluation

export LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
  (evaluation_zero sample_detects)

end LeanProofs.IPRA.Analysis.RationalMonicEvaluation
