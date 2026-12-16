import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalIntegerDeterminantSquare

/-! # Lower bound from a nonzero integral minor of the pairing -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardReal
  (weighted_gram_real_nonnegative)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_represents natCode_nonnegative)
open GaussianRationalL1 (nonnegative_of_lower nonnegative_of_representation)
open RationalArgmin (rationalLE denominator_positive transitive eq_le)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integerMatrix integer_det_square)
open RationalGramFactors (disc)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalMetricPairing (pairing gram_value)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem disc_nonnegative {H b : PTm n} (Y q : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (disc H Y b q) :=
  transitive (weighted_gram_real_nonnegative _ _ _ _ _ hb).andE₂
    (eq_le (gram_value Y q hb sh ph))

/-- If the product is at least one, an upper bound for one factor
gives a lower bound for the magnitude of the other. -/
theorem lower_of_product {X Y A P : PTm n}
    (hp : Γ ⊢[PRAAx] le one P)
    (prod : Γ ⊢[PRAAx] rationalLE (natCode one) (multiply X Y))
    (hy : Γ ⊢[PRAAx] rationalLE (natCode zero) Y)
    (cap : Γ ⊢[PRAAx] rationalLE X (normalize (ZT.ofNat A) P)) :
    Γ ⊢[PRAAx] le (P*denominatorOf Y) (magnitude Y*A) := by
  have rep := normalize_preserves_value (ZT.ofNat A) P hp
  have sy := nonnegative_of_lower _ _ (natCode_nonnegative zero) hy
  have bound := transitive prod (RationalAlgebra.multiply_monotone₂ _ _ _ _ sy
    (nonnegative_of_representation _ A P hp rep) cap (RationalAbsoluteProduct.le_abs Y))
  refine le_congr (by ipra_ring) (by ipra_ring)
    (comparison_to_cleared _ _ one (A*magnitude Y) one (P*denominatorOf Y)
      (natCode_represents one) ?_ bound)
  refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ rep
      (normalize_preserves_value (ZT.ofNat (magnitude Y)) _ (denominator_positive Y)))
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]

theorem minor_bound (H E Y b q x d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (int : Γ ⊢[PRAAx] integerMatrix (pairing H E Y b q) q)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (pairing H E Y b q) q))
    (hd : Γ ⊢[PRAAx] le one d)
    (hE : Γ ⊢[PRAAx] rationalLE (disc H E b q) (normalize (ZT.ofNat (pw x two)) (pw d two))) :
    Γ ⊢[PRAAx] le (pw (one*d) two*denominatorOf (disc H Y b q))
      (magnitude (disc H Y b q)*pw x two) := by
  have prod := transitive (integer_det_square _ _ int nz)
    (RationalMetricPairing.cauchy_schwarz E Y q hb sh ph)
  ipra_rw [one_mul d]
  exact lower_of_product (pw_one_le hd two) prod (disc_nonnegative Y q hb sh ph) hE

#print axioms minor_bound

end LeanProofs.IPRA.Analysis.PairedDiscriminants
