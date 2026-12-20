import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.HarmonicCommonScale
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicIntervalVariation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic

/-! # Harmonic logarithm increments at a fixed positive mesh

The actual reciprocal block is positive and lies between the two
endpoint reciprocals. The logarithm identity works even at mesh zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Analysis.HarmonicLogIncrement

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open GammaMeshRobinLogBridge (harmonicLog)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_represents)
open GaussianNaturalFraction (radius_add_same radius_rescale)
open GaussianPositiveRealArithmetic (positive positive_congr positive_from_representation)
open GaussianRationalHorner (ofGaussian_canonical positive_product qadd)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open HarmonicCommonScale (interval_at_factorial log_at_factorial)
open RationalGaussianEmbedding (embed)
open RationalHarmonicInterval (common)
open RationalHarmonicIntervalVariation (harmonic_increment)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- The literal block of Q reciprocal terms between N and N+1. -/
def increment (N Q : PTm n) : PTm n := embed (common (succ N) N Q (Q*succ N))

theorem increment_at_radius (N Q : PTm n) :
    let F := fact (Q*succ N)
    Γ ⊢[PRAAx] increment N Q ≐ radiusPoint (monus (S (Q*succ N) F) (S (Q*N) F)) F :=
  interval_at_factorial (succ N) N Q (Q*succ N) (le_succ_self N)

/-- The logarithm at a later endpoint splits into the initial logarithm
and the intervening block, all on the same factorial scale. -/
theorem log_add_interval (N M Q L : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hNM : Γ ⊢[PRAAx] le N M) (hL : Γ ⊢[PRAAx] le (Q*M) L) :
    Γ ⊢[PRAAx] embed (harmonicLog M Q) ≐
      qadd (embed (harmonicLog N Q)) (embed (common M N Q L)) := by
  let F := fact L
  have hQN : Γ ⊢[PRAAx] le Q (Q*N) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have hQM := mul_le_mul_left Q hNM
  have lower := eq_add_of_le (S_mono F hQN)
  have upper := eq_add_of_le (S_mono F hQM)
  have split := Common.monus_of_eq
    (upper.eqTrans ((congrAdd lower (.eqRefl _)).eqTrans (add_assoc _ _ _)))
  exact (log_at_factorial M Q L (le_trans hN hNM) hL).eqTrans
    ((radius_congr split (.eqRefl F)).eqTrans
      ((radius_add_same _ _ F (GammaEulerMesh.factorial_positive L)).eqSymm.eqTrans
        (qadd_congr (log_at_factorial N Q L hN (le_trans hQM hL)).eqSymm
          (interval_at_factorial M N Q L hNM).eqSymm)))

/-- Exact addition by the literal consecutive-index harmonic block. -/
theorem log_succ (N Q : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] embed (harmonicLog (succ N) Q) ≐ qadd (embed (harmonicLog N Q)) (increment N Q) :=
  log_add_interval N (succ N) Q (Q*succ N) hN (le_succ_self N) (le_refl _)

theorem increment_cleared_bound (N Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := Q*succ N
    let V := Q*N
    let F := fact U
    let C := monus (S U F) (S V F)
    Γ ⊢[PRAAx] le (N*C) F := by
  intro U V F C
  have hVU : Γ ⊢[PRAAx] le V U := mul_le_mul_left Q (le_succ_self N)
  have he : Γ ⊢[PRAAx] U ≐ V+Q := mul_succ Q N
  have hd := Common.monus_of_eq he
  have hstep := le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul hd (.eqRefl _)))
    (harmonic_increment U V F hVU)
  have e := natEq (eq_add_of_le (S_mono F hVU))
  have cap : Γ ⊢[PRAAx] le (V*C) (Q*F) := by
    ipra_le sl hstep with 𝔞 V*e
  exact Common.mul_cancel_le hQ (le_congr (mul_assoc Q N C) (.eqRefl _) cap)

theorem increment_cleared_lower (N Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    let U := Q*succ N
    let V := Q*N
    let F := fact U
    let C := monus (S U F) (S V F)
    Γ ⊢[PRAAx] le F (succ N*C) := by
  intro U V F C
  have hU : Γ ⊢[PRAAx] le one U := positive_product _ _ hQ (Common.one_le_succ N)
  have hVU : Γ ⊢[PRAAx] le V U := mul_le_mul_left Q (le_succ_self N)
  have he : Γ ⊢[PRAAx] U ≐ V+Q := mul_succ Q N
  have fac := (GammaEulerMesh.factorial_quotient U U hU (le_refl U)).eqSymm.eqTrans (congrMul he (.eqRefl _))
  have low := LeanProofs.IPRA.AnalyticNumberTheory.LogElementary.log_lower V Q fac
  have align : Γ ⊢[PRAAx] S (V+Q) F ≐ S U F := congrAp2 (sumF hB) he.eqSymm (.eqRefl _)
  have ordered : Γ ⊢[PRAAx] le (U*S V F+F*Q) (U*S U F) :=
    le_congr (congrAdd (congrMul he.eqSymm (.eqRefl _)) (.eqRefl _))
      (congrMul he.eqSymm align) low
  have split := natEq (eq_add_of_le (S_mono (Γ := Γ) F hVU))
  have clear : Γ ⊢[PRAAx] le (F*Q) (U*C) := by
    ipra_le sl ordered with 𝔞 U*split
  exact Common.mul_cancel_le hQ
    (le_congr (mul_comm F Q) (mul_assoc Q (succ N) C) clear)

/-- The consecutive-index log increment is positive real and bounded
by the reciprocal of the smaller integer index. -/
theorem increment_properties (N Q : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] positive (increment N Q) ⋏ bounded (increment N Q) one N := by
  let U := Q*succ N
  let V := Q*N
  let F := fact U
  let C := monus (S U F) (S V F)
  have hf : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive U
  have hc := increment_cleared_bound N Q hQ
  have point := increment_at_radius (Γ := Γ) N Q
  have pos := positive_from_representation (radiusPoint C F) C F
    (ofGaussian_canonical _ _ hf) hf (radius_represents C F hf)
  exact .andI (positive_congr point.eqSymm pos)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hf hN
      (le_congr (mul_comm N C) (one_mul F).eqSymm hc)
      (bound_congr point.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded C F hf)))

/-- The original harmonic rectangle increment differs from 1/N by at
most 1/(N(N+1)), at every positive mesh. -/
theorem increment_against_inverse (N Q : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint one N)
      (increment N Q) one (N*succ N) := by
  let U := Q*succ N
  let V := Q*N
  let F := fact U
  let C := monus (S U F) (S V F)
  let E := monus F (N*C)
  let D := N*F
  let P := N*succ N
  have hf : Γ ⊢[PRAAx] le one F := GammaEulerMesh.factorial_positive U
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ hN hf
  have hp : Γ ⊢[PRAAx] le one P := positive_product _ _ hN (Common.one_le_succ N)
  have upper : Γ ⊢[PRAAx] le (N*C) F := increment_cleared_bound N Q hQ
  have later : Γ ⊢[PRAAx] le F (succ N*C) := increment_cleared_lower N Q hQ
  have pay : Γ ⊢[PRAAx] le (E*P) (one*D) := by
    dsimp only [P,D]
    have split := natEq (eq_add_of_le upper)
    ipra_le 𝔞 N * 𝔞 N * sl later with 𝔞 N * (𝔞 N + 1) * split
  have left : Γ ⊢[PRAAx] radiusPoint one N ≐ radiusPoint F D :=
    (radius_rescale one N F hN hf).eqSymm.eqTrans (radius_congr (one_mul F) (.eqRefl D))
  have right : Γ ⊢[PRAAx] increment N Q ≐ radiusPoint (N*C) D :=
    (increment_at_radius N Q).eqTrans ((radius_rescale C F N hf hN).eqSymm.eqTrans
      (radius_congr (mul_comm C N) (mul_comm F N)))
  have diff := (qsub_congr left right).eqTrans
    (GaussianRadiusBounds.radius_sub_of_le F (N*C) D upper hd)
  exact bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hd hp pay (radius_bounded E D hd))

end LeanProofs.IPRA.Analysis.HarmonicLogIncrement
