import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramColumnBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramLogBound

/-! # Logarithmic bounds from per-column Gram caps

Bridge between general per-column Hadamard bounds in `RationalGramColumnBound`
and GRH `under` completion statements. Gives logarithmic `under` estimates for
`Q = det(Yᵀ H Y)` from a single logarithmic bound on the product
`(∏_{i < m} a(i, y)) / (∏_{i < m} d(i, y))` of per-column rational caps, for
any framed, certified (`Lᵀ D₀ L`), or cellwise-certified metric `H`. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianScalarDeterminant (scalarDet)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalGaussianEmbedding (embed)
open RationalGramCertificate (sameCells factored_frame factored_nonzero)
open RationalGramColumnBound (ratioBody positiveDens natProd framed_column_bounded)
open RationalGramDiagonal (positiveWeights certified certified_frame certified_nonzero)
open RationalGramFrame (framed)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open RowGramColumnHadamard (columnCaps)
open TerminalDeterminantGramCap (under_weaken rational_under)
open TerminalRateCeiling (under)
open TerminalRowWeightedGram (weightedGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Framed logarithmic size bound from per-column rational caps `a(i, y) / d(i, y)`
whose product `(∏ a) / (∏ d)` satisfies `D·log((∏ a)/(∏ d)) ≤ α`. -/
theorem framed_column_under (w a d : PTm 2) (A H Y b m x y D : PTm n) (α : ZT n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hH : Γ ⊢[PRAAx] embed (determinant H m) ≐ scalarDet (weightedGram w A b m x) m)
    (hQ : Γ ⊢[PRAAx] nonzero (determinant (gramMatrix H Y m) m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed A Y b m) b m x y)
    (rate : Γ ⊢[PRAAx] under (natProd a m y) (natProd d m y) D α) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) D α :=
  RationalGramLogBound.framed_column_under w a d A H Y b m x y D α hb hH hQ hd hCaps rate

/-- Certified logarithmic size bound for `Q = det(Yᵀ (Lᵀ D₀ L) Y)` from per-column
caps bounding the columns of `L Y`. -/
theorem certified_column_under (w a d : PTm 2) (L Y m x y D : PTm n) (α γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (rate : Γ ⊢[PRAAx] under (natProd a m y) (natProd d m y) D α)
    (hγ : Γ ⊢[PRAAx] zle α γ) :
    let Q := determinant (gramMatrix (certified w L m x) Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ :=
  RationalGramLogBound.certified_column_under w a d L Y m x y D α γ hm hD pos hL hY hd hCaps rate hγ

/-- Factored logarithmic size bound for `Q = det(Yᵀ H Y)` with cellwise
certificate `H = Lᵀ D₀ L`. -/
theorem factored_column_under (w a d : PTm 2) (H L Y m x y D : PTm n) (α γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (hd : Γ ⊢[PRAAx] positiveDens d m y)
    (hCaps : Γ ⊢[PRAAx] columnCaps w (ratioBody a d) (framed (matrix L m m) Y m m) m m x y)
    (rate : Γ ⊢[PRAAx] under (natProd a m y) (natProd d m y) D α)
    (hγ : Γ ⊢[PRAAx] zle α γ) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ :=
  RationalGramLogBound.factored_column_under w a d H L Y m x y D α γ hm hD cert pos hL hY hd hCaps rate hγ

#print axioms framed_column_under
#print axioms certified_column_under
#print axioms factored_column_under

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramColumn
