import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramCap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantGramCeiling
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramCertificate

/-! The two size steps for a metric given by a table of its own. The
metric `H` has a certificate when each of its cells equals the
corresponding cell of `Lᵀ D₀ L`. Then the determinant `Q` of `Yᵀ H Y` is
not zero, and it has the logarithmic bound and the product comparison
that hold for the metric `Lᵀ D₀ L` itself. The code of `H` is not
changed. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramFactored

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalGramBound (ratio)
open RationalGramCertificate (sameCells factored_frame factored_nonzero factored_bounded)
open RationalGramDiagonal (positiveWeights certified)
open RationalGramFrame (framed)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalDeterminantGramCap (under_weaken framed_under)
open TerminalDeterminantGramCeiling (cross_ceiling)
open TerminalRateCeiling (under)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A metric with a certificate: `Q = det(Yᵀ H Y)` is not zero, and
`D·log|Q| ≤ γ` for every `γ` above the sum of the column prices. The
caps bound the columns of `L Y`. -/
theorem factored_under (w : PTm 2) (H L Y m s x a b c e D : PTm n) (α β γ : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] le s m)
    (cert : Γ ⊢[PRAAx] sameCells H (certified w L m x) m)
    (pos : Γ ⊢[PRAAx] positiveWeights w m x)
    (hL : Γ ⊢[PRAAx] nonzero (determinant L m)) (hY : Γ ⊢[PRAAx] nonzero (determinant Y m))
    (short : Γ ⊢[PRAAx] shortColumns w (framed (matrix L m m) Y m m) m s x (ratio a b))
    (aux : Γ ⊢[PRAAx] auxiliaryColumns w (framed (matrix L m m) Y m m) m m s x (ratio c e))
    (left : Γ ⊢[PRAAx] under a b D α) (right : Γ ⊢[PRAAx] under c e D β)
    (sum : Γ ⊢[PRAAx] zle (ZT.ofNat s*α+ZT.ofNat (monus m s)*β) γ) :
    let Q := determinant (gramMatrix H Y m) m
    Γ ⊢[PRAAx] nonzero Q ⋏ under (zabs (numeratorOf Q)) (denominatorOf Q) D γ := by
  intro Q
  have hH := factored_nonzero w H L m x cert pos hL
  have hQ := (gram_matrix_value two H Y m PhiLower.prime_two hH hY).andE₁
  exact .andI hQ (under_weaken hD (framed_under w (matrix L m m) H Y m m s x
    a b c e D α β hm hD (factored_frame w H L m x cert) hs hQ short aux left right) sum)

/-- A metric with a certificate: `Q = det(Yᵀ H Y)` is not zero, and it
passes the product test whenever the product of the column caps does. -/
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
  have hQ := (gram_matrix_value two H Y m PhiLower.prime_two hH hY).andE₁
  have hV : Γ ⊢[PRAAx] le one (pw b s*pw e (monus m s)) :=
    Common.one_le_mul _ _ (pw_one_le hb _) (pw_one_le he _)
  exact .andI hQ (cross_ceiling Q _ _ bot top hV
    (factored_bounded w H L Y m s x a b c e hm cert hs hb he short aux) cross)

#print axioms factored_under
#print axioms factored_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramFactored
