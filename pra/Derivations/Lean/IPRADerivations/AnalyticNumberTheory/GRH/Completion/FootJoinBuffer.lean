import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLaplaceCoefficientBufferEquality

/-! The moment at each exponent is independent of the requested degree.
These table identities also apply before a turn to the vertical chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinTruncation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open LeanProofs.IPRA.Foundations.SequenceEquality (agree sequence_equal)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (column)
open GaussianRationalHorner (canonical_congr)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open PrimeRemainderLaplaceCoefficientBuffer (data subst_data coefficientBody buffer subst_buffer
  buffer_length)
open PrimeRemainderLaplaceCoefficientBufferEquality (body_at)
open AnchorGermTruncation (truncatedTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The entries of the buffer -/

/-- The entry `i ≤ d` of the buffer is the moment of the exponent `d ∸ i`. -/
theorem buffer_entry (w a : PTm 2) (d N x i : PTm n) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] entry (buffer w a d N x) i ≐ column (matrix w a) (monus d i) N x :=
  (sequence_decode (coefficientBody w a) (x := data d N x) (Common.lt_succ_of_le hi)).eqTrans
    (body_at w a d N x i)

/-- The entries of the buffer are canonical. -/
theorem buffer_entries_canonical (w a : PTm 2) (d N x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalSyntheticDivision.canonicalCoefficients (buffer w a d N x) := by
  unfold GaussianRationalSyntheticDivision.canonicalCoefficients; ipra_enter [hi] using [subst_buffer, subst_length]
  exact canonical_congr (buffer_entry w a _ _ _ (var 0)
    (Order.le_of_lt_succ (lt_congr (.eqRefl _) (buffer_length w a _ _ _) hi))) (sum_canonical _ _ _)

/-! ### The polynomial of a lower degree is the truncation -/

/-- **The quadrature polynomial of the degree `K ≤ d` is the truncation of the polynomial of the
degree `d`**, as a coefficient list. -/
theorem truncated_buffer (w a : PTm 2) (d K N x : PTm n) (hK : Γ ⊢[PRAAx] le K d) :
    Γ ⊢[PRAAx] truncatedTable (buffer w a d N x) d K ≐ buffer w a K N x := by
  show Γ ⊢[PRAAx] sequence GaussianPolynomialLowPrefix.body (succ K)
      (GaussianPolynomialLowPrefix.data (buffer w a d N x) d K) ≐
    sequence (coefficientBody w a) (succ K) (data K N x)
  refine sequence_equal _ _ _ _ _ ?_; unfold agree
  ipra_enter [_hi] with [hK] using [GaussianPolynomialLowPrefix.subst_data, subst_data, subst_buffer]
  refine (GaussianPolynomialLowPrefix.body_at _ _ _ (var 0)).eqTrans
    ((buffer_entry w a _ _ _ _ (Common.monus_le_self _ _)).eqTrans (.eqTrans ?_ (body_at w a _ _ _ (var 0)).eqSymm))
  ipra_congr (column (matrix w a) (var 0) (var 1) (var 2) : PTm 3)
    with [GaussianRationalMonicReconstruction.complement _ _ (le_trans (Common.monus_le_self _ (var 0)) hK), .eqRefl _, .eqRefl _]

#print axioms buffer_entries_canonical
#print axioms truncated_buffer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinTruncation
