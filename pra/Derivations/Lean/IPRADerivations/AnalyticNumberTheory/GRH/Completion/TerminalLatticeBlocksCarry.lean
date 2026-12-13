import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeThree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksColumns

/-! Transfer a rational lattice action without any well-formedness
hypothesis on the coordinate table. Reducing a fraction whose
denominator is prime to p preserves that property. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open RationalDeterminantPrimeIntegral (integral integralMatrix subst_integralMatrix integral_normalize)
open RationalArgmin (denominator_positive)
open RationalArithmetic (recode_guard)
open RationalGaussianEmbedding (embed embed_recode)
open RationalRowSpanGaussianEmbedding (matrix_lookup matrix_shape)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeMap (carries)
open SpreadCodedPAdicIntegrality (qIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_entry (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integral p x) : Γ ⊢[PRAAx] qIntegral p (embed x) :=
  qDivisible_congr _ _ (embed_recode x)
    (TerminalLatticeApprox.embedded _ _ hp (recode_guard x)
      (integral_normalize _ _ _ hp (denominator_positive x) h))

theorem integral_lift (p X s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p X s) :
    Γ ⊢[PRAAx] matIntegral p (lift X s) s s := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,h] using [Fermat.subst_prime,subst_lift,subst_integralMatrix]
  exact qDivisible_congr _ _ (matrix_lookup _ _ _ _ _ hi hj).eqSymm
    (integral_entry _ _ hp (TerminalIndexedLattice.at_cell _ _ _ _ _ h hi hj))

theorem of_carries {p B A U s : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] carries p A B B U s) :
    Γ ⊢[PRAAx] stable p (lift B s) A s :=
  preserve (integral_lift _ _ _ hp h.andE₁) h.andE₂

#print axioms integral_entry
#print axioms integral_lift
#print axioms of_carries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
