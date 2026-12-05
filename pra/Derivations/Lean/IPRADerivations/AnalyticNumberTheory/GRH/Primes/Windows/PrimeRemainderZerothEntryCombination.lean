import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderNormalizedGeometricEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothRateFactor

/-! The two normalized geometric entry observations use the same
Euler prefix. The varying negative mass coefficient yields the
exact positive strict-right factor after subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothEntryCombination

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerBetaPrimitivePascal (right_product_difference)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (ofGaussian_canonical qmul)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (qone)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qmul_congr qsub_congr)
open GaussianRationalTravelScaling (diagonal_point)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianReconstructionRoots (distance_triangle)
open PrimeRemainderZerothRateFactor (negativeMassFactor negative_mass_factor_bounded negative_mass_factor_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subtract_factor (X E : PTm n) (hX : Γ ⊢[PRAAx] GaussianRationalHorner.canonical X) :
    Γ ⊢[PRAAx] qsub X (qmul (radiusPoint one (succ E)) X) ≐ qmul (radiusPoint E (succ E)) X := by
  let B := succ E
  let P := radiusPoint one B
  let C := radiusPoint E B
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ E
  have e : Γ ⊢[PRAAx] qone ≐ GaussianRationalHorner.qadd P C :=
    ((radius_add_same one E B hB).eqTrans ((GaussianDominantPairAlgebra.radius_congr
      ((add_comm one E).eqTrans (succ_eq_add_one E).eqSymm) (.eqRefl B)).eqTrans (diagonal_point B hB))).eqSymm
  have diff : Γ ⊢[PRAAx] qsub qone P ≐ C :=
    (qsub_congr e (.eqRefl _)).eqTrans (qadd_sub_cancel _ _ (ofGaussian_canonical _ _ hB))
  have base : Γ ⊢[PRAAx] qmul qone X ≐ X :=
    (qmul_commutative qone X).eqTrans (qmul_one_right X hX)
  exact (qsub_congr base.eqSymm (.eqRefl _)).eqTrans
    ((right_product_difference qone P X).eqSymm.eqTrans (qmul_congr diff (.eqRefl _)))

/-- The exact finite negative factor is paid by the original grid
denominator, while the two entry observations keep their own clock. -/
theorem combined_entries_distance (P N X M S E D : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hX : Γ ⊢[PRAAx] GaussianRationalHorner.canonical X) (hM : Γ ⊢[PRAAx] bounded X M one)
    (hp : Γ ⊢[PRAAx] distanceBounded P X one D)
    (hn : Γ ⊢[PRAAx] distanceBounded N X two D) :
    Γ ⊢[PRAAx] distanceBounded (qsub P (qmul (negativeMassFactor S E) N))
      (qmul (radiusPoint E (succ E)) X)
      (num 3*succ S+M*E*D) (D*succ S) := by
  let C := negativeMassFactor S E
  let K := radiusPoint one (succ E)
  let A := succ S
  have hA : Γ ⊢[PRAAx] le one A := Common.one_le_succ S
  have atN := distance_mul_left_one hD (negative_mass_factor_bounded S E) hn
  have atN' : Γ ⊢[PRAAx] distanceBounded (qmul C N) (qmul C X) two D :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul two) (.eqRefl _) atN
  have first := difference_distance P X (qmul C N) (qmul C X) one two D hD hp atN'
  have term := distance_congr (qmul_commutative X C) (qmul_commutative X K) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hA hM (negative_mass_factor_distance S E hE))
  have second := difference_distance X X (qmul C X) (qmul K X) zero (M*E) A hA
    (GaussianRationalPowerDifference.distance_refl_zero X A hA) term
  have all := distance_triangle _ _ _ _ _ _ _ hD hA first second
  exact distance_congr (.eqRefl _) (subtract_factor X E hX) (by dsimp only [A]; ipra_ring) (.eqRefl _) all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothEntryCombination
