import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPrefixStep
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalQuotientPerturbation

/-! Exact product and quotient rules for the finite principal pole factor. -/

set_option autoImplicit false
set_option maxHeartbeats 775000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPoleAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusNumerator radius_numerator_norm radiusPoint radius_represents)
open GaussianInverseBinomialRows (negative_product)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalHorner (canonical ofGaussian_canonical positive_product qadd qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (inverse_bound lower lower_congr lower_from_representation product_lower
  reciprocal_identity_of_lower)
open GaussianRationalMetric (qnegative qsub)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalPowerDifference (product_difference)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrincipalRightRawDifference (adjacentQuotient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Differentiate the literal product across the same exact independent
positive real step used for the two raw prefixes. -/
theorem pole_product_step (D x w W : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hW : Γ ⊢[PRAAx] canonical W) :
    Γ ⊢[PRAAx] adjacentQuotient (qmul x w) (qmul (qadd x (radiusPoint one D)) W) D ≐
      qadd W (qmul x (adjacentQuotient w W D)) := by
  let h := radiusPoint one D
  let a := radiusPoint D one
  let v := qsub W w
  have start := (product_difference (Γ := Γ) (qadd x h) x W w).eqTrans
    (qadd_congr (qmul_congr (qadd_sub_cancel x h (ofGaussian_canonical _ _ hD)) (.eqRefl _)) (.eqRefl _))
  have split := (qmul_congr (.eqRefl a) start).eqTrans (qmul_add a (qmul h W) (qmul x v))
  have first := qmul_roundtrip a h W (inverse_radius one D (le_refl _) hD) hW
  have second : Γ ⊢[PRAAx] qmul a (qmul x v) ≐ qmul x (qmul a v) :=
    (qmul_associative a x v).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative a x) (.eqRefl v)).eqTrans (qmul_associative x a v))
  exact split.eqTrans (qadd_congr first second)

private theorem pole_floor (g b : PTm n) (hg : Γ ⊢[PRAAx] le one g) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] lower (radiusPoint g b) one b := by
  exact lower_from_representation (radiusPoint g b) (radiusNumerator g) b one b hb hb (radius_represents g b hb)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] (b*b)*(one*one) ≐ one*one*(b*b))
      (congrMul (.eqRefl (b*b)) (radius_numerator_norm g).eqSymm)
      (mul_le_mul_left (b*b) (Common.mul_le_mul hg hg)))

/-- Under the original raw Dirichlet floor, the product with the physical
pole factor has a displayed strictly positive floor as well. -/
theorem pole_product_floor (g b W F : PTm n)
    (hg : Γ ⊢[PRAAx] le one g) (hb : Γ ⊢[PRAAx] le one b) (hF : Γ ⊢[PRAAx] le one F)
    (hW : Γ ⊢[PRAAx] lower W one F) :
    Γ ⊢[PRAAx] lower (qmul (radiusPoint g b) W) one (b*F) :=
  lower_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (product_lower _ _ one b one F hb hF (pole_floor g b hg hb) hW)

/-- For the exact finite corrected numerator, cancel the pole factor
inside the logarithmic quotient. The first raw moment has its positive
logarithmic-weight convention. -/
theorem logarithmic_pole_split (g b W M F : PTm n)
    (hg : Γ ⊢[PRAAx] le one g) (hb : Γ ⊢[PRAAx] le one b) (hF : Γ ⊢[PRAAx] le one F)
    (hW : Γ ⊢[PRAAx] lower W one F) :
    let x := radiusPoint g b
    Γ ⊢[PRAAx] quotient (qadd W (qmul x (qnegative M))) (qmul x W) ≐
      qsub (radiusPoint b g) (quotient M W) := by
  intro x
  let v := radiusPoint b g
  let w := reciprocal W
  let z := qmul x W
  let P := qmul v w
  let m := qnegative M
  have vw : Γ ⊢[PRAAx] qmul W w ≐ qone := reciprocal_identity_of_lower W one F (le_refl _) hF hW
  have xv : Γ ⊢[PRAAx] qmul x v ≐ qone :=
    (qmul_commutative x v).eqTrans (inverse_radius g b hg hb)
  have hZ := positive_product (Γ := Γ) _ _ hb hF
  have wz : Γ ⊢[PRAAx] qmul (reciprocal z) z ≐ qone :=
    (qmul_commutative (reciprocal z) z).eqTrans
      (reciprocal_identity_of_lower z one (b*F) (le_refl _) hZ (pole_product_floor g b W F hg hb hF hW))
  have inv : Γ ⊢[PRAAx] qmul z P ≐ qone :=
    (qmul_shuffle x W v w).eqTrans ((qmul_congr xv vw).eqTrans (qmul_one_right _ GaussianRationalSyntheticDivision.qone_canonical))
  have zInv : Γ ⊢[PRAAx] reciprocal z ≐ P := by
    exact ((qmul_one_right (reciprocal z) (reciprocal_canonical z)).eqSymm.eqTrans
      (qmul_congr (.eqRefl _) inv.eqSymm)).eqTrans (qmul_roundtrip _ _ _ wz (qmul_canonical _ _))
  have first : Γ ⊢[PRAAx] qmul P W ≐ v :=
    (qmul_commutative P W).eqTrans ((qmul_congr (.eqRefl _) (qmul_commutative v w)).eqTrans
      (qmul_roundtrip W w v vw (ofGaussian_canonical _ _ hg)))
  have second : Γ ⊢[PRAAx] qmul P (qmul x m) ≐ qnegative (quotient M W) := by
    refine ((qmul_commutative P (qmul x m)).eqTrans ((qmul_shuffle x m v w).eqTrans
      (qmul_congr xv (.eqRefl _)))).eqTrans ?_
    exact ((qmul_commutative qone (qmul m w)).eqTrans (qmul_one_right _ (qmul_canonical _ _))).eqTrans
      (negative_product M w).eqSymm
  exact ((qmul_congr (.eqRefl _) zInv).eqTrans
    ((qmul_commutative (qadd W (qmul x m)) P).eqTrans (qmul_add P W (qmul x m)))).eqTrans
    (qadd_congr first second)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPoleAlgebra
