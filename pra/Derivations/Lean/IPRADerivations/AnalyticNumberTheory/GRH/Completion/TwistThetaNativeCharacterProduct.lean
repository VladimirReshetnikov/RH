import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaResidueClasses
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelSampleProduct

/-! Multiplication of the actual quadratic twist coefficient, with only
the error of the sampled primitive factor. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCharacterProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (cop_left)
open LeanProofs.IPRA.Analysis.GaussianCoefficientNameBounds (unit unit_positive)
open LeanProofs.IPRA.Analysis.GaussianRationalDistanceOrder (distance_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (distanceBounded)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_shuffle)
open LeanProofs.IPRA.Analysis.GaussianRationalRoundedPower (multiply_distance_bound)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr)
open ChangedLevelCharacterSamples renaming sample → observedCharacter
open ChangedLevelSampleProduct (sample_product)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count)
open JacobiCharacter (positive negative prime_parts remainder_parts)
open TwistThetaCandidateReadback (primeCharacter)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaPairExpansion (signedPoint signed_mul subst_signedPoint)
open TwistThetaResidueClasses (nativeTwist)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual odd-prime twist multiplies exactly, including zero rows. -/
theorem prime_character_mul (d a b : PTm n)
    (hd : Γ ⊢[PRAAx] Primes.prime d) (ho : Γ ⊢[PRAAx] par d ≐ one) :
    Γ ⊢[PRAAx] qmul (primeCharacter d a) (primeCharacter d b) ≐ primeCharacter d (a*b) := by
  let r := rem (a*b) d
  have h1 := prime_parts d a hd
  have h2 := prime_parts d b hd
  have rem := remainder_parts d (a*b) (Common.pos_of_two_le hd.andE₁)
  have h3 := prime_parts d r hd
  have hpos := qc_quad_mul_atP (x := a) (y := b) hd ho
  have hneg := qc_quad_mul_atM (x := a) (y := b) hd ho
  have plus := rem.andE₁.eqSymm.eqTrans (h3.andE₁.eqTrans (hpos.eqTrans
    (congrAdd (congrMul h1.andE₁.eqSymm h2.andE₁.eqSymm) (congrMul h1.andE₂.eqSymm h2.andE₂.eqSymm))))
  have minus := rem.andE₂.eqSymm.eqTrans (h3.andE₂.eqTrans (hneg.eqTrans
    (congrAdd (congrMul h1.andE₁.eqSymm h2.andE₂.eqSymm) (congrMul h1.andE₂.eqSymm h2.andE₁.eqSymm))))
  unfold primeCharacter
  refine (signed_mul _ _ _ _).eqTrans ?_
  ipra_congr (signedPoint (var 0) (var 1) : PTm 2) with [plus.eqSymm, minus.eqSymm]

/-- A unit of the full twist modulus multiplies the literal character
rows to the same precision as the original sample product. -/
theorem native_twist_product (q o d c a b s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one)
    (ha : Γ ⊢[PRAAx] gcd a (q*d) ≐ one) (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) :
    Γ ⊢[PRAAx] distanceBounded (qmul (nativeTwist q o d c a) (nativeTwist q o d c b))
      (nativeTwist q o d c (a*b)) cyclicProductBudget (unit s) := by
  have base := sample_product q o c a b s hq ho (cop_left hq ha) hc
  have transported := multiply_distance_bound _ _ _ _ _ (unit_positive s) (character_unit d (a*b)) base
  unfold nativeTwist
  have rearrange := (qmul_shuffle (Γ := Γ) (primeCharacter d a) (observedCharacter q o c a)
    (primeCharacter d b) (observedCharacter q o c b)).eqTrans
    (qmul_congr (prime_character_mul d a b hd hodd) (.eqRefl _))
  exact distance_congr rearrange.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) transported

#print axioms prime_character_mul
#print axioms native_twist_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeCharacterProduct
