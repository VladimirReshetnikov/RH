import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTablesProduct

/-! The terminal index of a constant matrix can use any declared entry
degree. Its raw determinant agrees at every argument with the constant
polynomial of the desired reduction width. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate)
open GaussianRationalMonicReduction (constant constant_evaluation)
open GaussianTranslatedNonconstant (recode_eq)
open RationalConstantMatrix (padded determinant_evaluation)
open RationalGaussianEmbedding (embed embed_canonical)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem raw_constant (A r d z : PTm n) :
    Γ ⊢[PRAAx] evaluate (raw (padded A r d) r d) z ≐ embed (determinant A r) :=
  determinant_evaluation A r d z

theorem raw_constant_at (A r d m z : PTm n) : Γ ⊢[PRAAx]
    evaluate (raw (padded A r d) r d) z ≐ evaluate (constant (embed (determinant A r)) m) z :=
  (raw_constant A r d z).eqTrans
    ((constant_evaluation _ _ _).eqTrans (recode_eq _ (embed_canonical _))).eqSymm

#print axioms raw_constant_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
