import IPRADerivations.AnalyticNumberTheory.GRH.Completion.DeterminantTenRootCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramDiagonal

/-! Test a Gram determinant against a height by one product of natural
numbers. Hadamard's bound gives `|Q| ≤ U/V`, where `U/V` is the product
of the column caps. If `U·bot ≤ top·V`, then `|num Q|·bot ≤ top·den Q`.
This is the form of the comparison in `ceilingNorms`, where `top` and
`bottom` are computed from the height. No logarithm of the caps is
taken. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (bounded)
open RationalDeterminantGramMatrix (gramMatrix gram_matrix_value)
open RationalGaussianEmbedding (embed)
open RationalGramBound (ratio)
open RationalGramDiagonal (positiveWeights certified certified_nonzero certified_bounded)
open RationalGramFrame (framed)
open RationalPrimeValuation (nonzero)
open RationalRowSpanGaussianEmbedding (matrix)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRowGramMixedHadamard (shortColumns auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A rational bounded by `U/V` passes every product test that `U/V`
passes. -/
theorem cross_ceiling (q U V bot top : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (cap : Γ ⊢[PRAAx] bounded (embed q) U V)
    (cross : Γ ⊢[PRAAx] le (U*bot) (top*V)) :
    Γ ⊢[PRAAx] le (zabs (numeratorOf q)*bot) (top*denominatorOf q) := by
  have e := DeterminantTenRootCap.cleared_bound q U V hV cap
  have s₁ := Common.mul_le_mul e (le_refl bot)
  have s₂ := Common.mul_le_mul cross (le_refl (denominatorOf q))
  have e₁ : Γ ⊢[PRAAx] V*zabs (numeratorOf q)*bot ≐ V*(zabs (numeratorOf q)*bot) := by
    ipra_ring
  have e₂ : Γ ⊢[PRAAx] U*denominatorOf q*bot ≐ U*bot*denominatorOf q := by ipra_ring
  have e₃ : Γ ⊢[PRAAx] top*V*denominatorOf q ≐ V*(top*denominatorOf q) := by ipra_ring
  exact Common.mul_cancel_le hV (le_trans (le_congr e₁ e₂ s₁) (le_congr (.eqRefl _) e₃ s₂))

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
  have hQ := (gram_matrix_value two (certified w L m x) Y m PhiLower.prime_two hH hY).andE₁
  have hV : Γ ⊢[PRAAx] le one (pw b s*pw e (monus m s)) :=
    Common.one_le_mul _ _ (pw_one_le hb _) (pw_one_le he _)
  exact .andI hQ (cross_ceiling Q _ _ bot top hV
    (certified_bounded w L Y m s x a b c e hm hs hb he short aux) cross)

#print axioms cross_ceiling
#print axioms certified_ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantGramCeiling
