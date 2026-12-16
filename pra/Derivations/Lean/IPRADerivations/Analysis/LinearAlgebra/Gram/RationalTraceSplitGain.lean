import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplementaryGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaledPairLower
import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeTraceGain

/-! # Complementary discriminants with a common trace factor

Keeping the lower bound on the integer pairing determinant lets its
square cancel the two occurrences of the trace factor in the gauges. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossGramCauchySchwarz (cross_gram_cleared)
open RationalArgmin (transitive eq_le)
open RationalMatrixTraceAndProjectors (matSub)
open RationalMetricPairing (columns gram_value difference_upper scaled_lower_at scaled_pairing_pivots)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots pivotWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D G F T I J τ σ A B K L z δ : PTm n} {H X Y V Z b M u : PTm n}

theorem trace_complementary_gain (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (sg : Γ ⊢[PRAAx] symmetric H b) (pg : Γ ⊢[PRAAx] positivePivots H b)
    (first : Γ ⊢[PRAAx] indexBound I σ)
    (second : Γ ⊢[PRAAx] indexBound J τ)
    (hδ : Γ ⊢[PRAAx] le one δ)
    (left : Γ ⊢[PRAAx] splitBound D (δ*G) T z I τ A K)
    (right : Γ ⊢[PRAAx] splitBound D (δ*F) T z J σ B L)
    (data : Γ ⊢[PRAAx] complements H X Y V Z b (two*u) M A K B L)
    (floor : Γ ⊢[PRAAx] le δ (magnitude (determinant Z (two*u)))) :
    Γ ⊢[PRAAx] gain D G F T (pw M u*z) (pw two u) := by
  unfold complements at data
  ipra_rcases data as ⟨py,iso,int,nz,eq,hx,hy⟩
  let W := matSub Y V b (two*u)
  have pd := scaled_pairing_pivots H X W b (two*u) M Z sg pg hm nz eq
  have pair := cross_gram_cleared pivotWeight (columns H X b (two*u)) (columns H W b (two*u))
    b (two*u) (pairT H b) A K (pw (pw two u) (num 4)*B) L
    ((pw M (two*u)*δ)*(pw M (two*u)*δ)) one hb left.andE₁ right.andE₁ (le_refl one)
    (transitive (eq_le (gram_value _ _ hb sg pg)) hx)
    (difference_upper Y V u B L hb sg pg py pd iso right.andE₁ hy)
    (scaled_lower_at X W u M Z sg pg int floor eq)
  exact trace_gain first.andE₁ second.andE₁ second.andE₂ first.andE₂ hδ left right
    (le_congr (by ipra_pow_eq) (by ipra_ring) pair)

#print axioms trace_complementary_gain

end LeanProofs.IPRA.Analysis.PairedDiscriminants
