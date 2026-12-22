import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicInterval
import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName

/-! A natural numerator for an ordered harmonic interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalHarmonicInterval

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On a common factorial denominator, the difference of the two sums
is nonnegative whenever the endpoints are ordered. -/
theorem nonnegative_interval_fraction (a b M L : PTm n)
    (hab : Γ ⊢[PRAAx] le b a) (hL : Γ ⊢[PRAAx] le (horizon a b M) L) :
    let F := fact L
    let d := monus (S (M*a) F) (S (M*b) F)
    Γ ⊢[PRAAx] interval a b M ≐ fraction d F := by
  intro F d
  have split := eq_add_of_le (S_mono F (mul_le_mul_left M hab))
  have num : Γ ⊢[PRAAx] ZT.eq (numerator a b M L) (ZT.ofNat d) :=
    (add_zero _).eqTrans (split.eqTrans (add_comm _ _))
  apply (at_common _ _ _ _ hL).eqSymm.eqTrans
  have hf : Γ ⊢[PRAAx] le one F := factorial_positive L
  refine RationalFiniteSum.canonical_equal _ _ _ _ F F (common_canonical _ _ _ _)
    (RationalNormalForm.normalize_well_formed _ _ hf)
    (common_value _ _ _ _) (fraction_represents d F hf) hf hf ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  rw [ZT.toZ_eq num, ZT.toZ_ofNat]

#print axioms nonnegative_interval_fraction

end LeanProofs.IPRA.Analysis.RationalHarmonicInterval

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicEntryReadback

export LeanProofs.IPRA.Analysis.RationalHarmonicInterval (nonnegative_interval_fraction)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicEntryReadback
