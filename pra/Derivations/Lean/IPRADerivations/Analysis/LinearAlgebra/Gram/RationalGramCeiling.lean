import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalEmbeddedBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCertificate

/-! # A product test for a rational Gram determinant

Hadamard's bound gives `|Q| ≤ U/V` for the determinant `Q` of
`Yᵀ H Y`, where `U/V` is the product of the column caps. If
`U·bot ≤ top·V` for natural terms `bot` and `top`, then
`|num Q|·bot ≤ top·den Q`. The test compares natural numbers and takes
no logarithm of the caps. The metric is `Lᵀ D₀ L` with positive
weights, or a table of its own with a cellwise certificate against
`Lᵀ D₀ L`. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalGramCeiling

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalEmbeddedBound (cross_bound)
open RationalGramBound (ratio)
open RationalGramCertificate (sameCells factored_nonzero factored_bounded)
open RationalGramDiagonal (positiveWeights certified certified_nonzero certified_bounded)
open RationalGramFrame (framed)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem caps_positive (b e s k : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le one (pw b s*pw e k) :=
  Common.one_le_mul _ _ (pw_one_le hb _) (pw_one_le he _)

/-- The metric `Lᵀ D₀ L` with positive weights: the determinant `Q` of
`Yᵀ (Lᵀ D₀ L) Y` is not zero, and it passes the product test whenever
the product of the column caps does. The caps bound the columns of
`L Y`. -/
theorem certified_ceiling (w : PTm 2) (L Y m s x a b c e bot top : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le s m)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m s x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m s x (ratio c e))
    (cross : Γ ⊢[PRAAx] le (pw a s*pw c (monus m s)*bot) (top*(pw b s*pw e (monus m s)))) :
    let Q := determinant (gramMatrix (certified w L m x) Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q)*bot) (top*denominatorOf Q) := by
  intro Q
  have hH := certified_nonzero w L m x pos hL
  have hQ := (gram_matrix_value two (certified w L m x) Y m
    AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (cross_bound Q _ _ bot top (caps_positive b e s (monus m s) hb he)
    (certified_bounded w L Y m s x a b c e hm hs hb he short aux) cross)

/-- A metric given by its own table with a certificate: the determinant
`Q` of `Yᵀ H Y` is not zero, and it passes the product test whenever
the product of the column caps does. The code of `H` is not changed. -/
theorem factored_ceiling (w : PTm 2) (H L Y m s x a b c e bot top : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le s m)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] le one e)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m s x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m s x (ratio c e))
    (cross : Γ ⊢[PRAAx] le (pw a s*pw c (monus m s)*bot) (top*(pw b s*pw e (monus m s)))) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ le (zabs (numeratorOf Q)*bot) (top*denominatorOf Q) := by
  intro Q
  have hH := factored_nonzero w H L m x cert pos hL
  have hQ := (gram_matrix_value two H Y m AnalyticNumberTheory.PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (cross_bound Q _ _ bot top (caps_positive b e s (monus m s) hb he)
    (factored_bounded w H L Y m s x a b c e hm cert hs hb he short aux) cross)

#print axioms certified_ceiling
#print axioms factored_ceiling

end LeanProofs.IPRA.Analysis.RationalGramCeiling
