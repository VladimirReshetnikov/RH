import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussFourierIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativeParitySign

/-! Uniform reflection at a negative integer for the literal native
character and its finite Fourier transform. Both use the parity of
the selected inducing packet and the actual quadratic twist. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeClassParity

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_mul_congr2)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open ChangedLevelSampleProduct (sample_radius)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalConjugation (point point_mul point_congr point_one point_negative point_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMatrixFiniteSums (minusOne)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_negative qone_bounded)
open GaussianRationalRoundedPower (distance_mul_left_one multiply_distance_bound)
open GaussianRationalSyntheticDivision (qone qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GeneratedExponentTables (count)
open RawExponentTableProgram (totientT)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open TwistPrimeResidues (half_at_class)
open TwistThetaClassReflection (reflect_multiply minus_one_unit)
open TwistThetaGaussFrequency (native_twist_reduce frequencySum)
open TwistThetaGaussFourierIdentity (fourierBudget native_fourier_identity)
open TwistThetaGaussUnitEnergy (sampleRadius transformRadius gaussSum gauss_sum_bounded)
open TwistThetaNativeCharacterProduct (native_twist_product)
open TwistThetaNativeParitySign (parityBit paritySign selected_parity native_minus_one_sign)
open TwistThetaOriginalTruncation (character_unit)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)
open TwistThetaRetainedPrimitiveData (thetaParity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A natural representative of the negative integer modulo `P`. -/
def negativeIndex (P a : PTm n) : PTm n := monus P (rem a P)
ipra_subst negativeIndex [rem, subst_ap2]

def reflectionBudget : PTm n := cyclicProductBudget+sampleRadius

theorem sign_bounded (j : PTm n) (h : Γ ⊢[PRAAx] (j ≐ zero) ⋎ (j ≐ one)) :
    Γ ⊢[PRAAx] bounded (paritySign j) one one := by
  ipra_rcases h as even | odd
  · exact bound_congr (sel_zero even).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded
  · exact bound_congr (sel_one odd).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative qone one one (le_refl one) qone_bounded)

theorem sign_real (j : PTm n) (h : Γ ⊢[PRAAx] (j ≐ zero) ⋎ (j ≐ one)) :
    Γ ⊢[PRAAx] point (paritySign j) ≐ paritySign j := by
  ipra_rcases h as even | odd
  · have sign : (j ≐ zero) :: Γ ⊢[PRAAx] paritySign j ≐ qone := sel_zero even
    exact (point_congr sign).eqTrans (point_one.eqTrans sign.eqSymm)
  · have sign : (j ≐ one) :: Γ ⊢[PRAAx] paritySign j ≐ minusOne := sel_one odd
    have real : (j ≐ one) :: Γ ⊢[PRAAx] point (minusOne : PTm n) ≐ minusOne :=
      (point_negative qone).eqTrans (MetricTactics.qnegative_congr point_one)
    exact (point_congr sign).eqTrans (real.eqTrans sign.eqSymm)

private theorem negative_remainder (P a : PTm n) (hP : Γ ⊢[PRAAx] P ≐ succ (pred P)) :
    Γ ⊢[PRAAx] rem (monus P one*a) P ≐ rem (negativeIndex P a) P := by
  exact (rem_mul_congr2 hP (.eqRefl _) (Division.rem_idempotent hP).eqSymm).eqTrans
    (reflect_multiply P (rem a P) hP (le_of_lt (rem_lt' hP a)))

private theorem native_reflection_radius (q o d c a : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] bounded (nativeTwist q o d c a) sampleRadius one :=
  bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
    (bounded_product_one_left (le_refl one) (character_unit d a) (sample_radius q o c a hq ho))

/-- The negative coefficient is the signed positive coefficient up to a
uniform dyadic error, at every integer represented by a natural index. -/
theorem native_class_parity (q o d c a s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c) (hHalf : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) :
    Γ ⊢[PRAAx] distanceBounded (nativeTwist q o d c (negativeIndex (q*d) a))
      (qmul (paritySign (parityBit q o)) (nativeTwist q o d c a)) reflectionBudget (unit s) := by
  let P := q*d
  let u := monus P one
  let F := nativeTwist q o d c a
  let O := nativeTwist q o d c u
  let S := paritySign (parityBit q o)
  let T := nativeTwist q o d c (negativeIndex P a)
  have dp := Common.pos_of_two_le hd.andE₁
  have pos := Common.pos_of_one_le (Common.one_le_mul q d (Common.one_le_of_pos hq) (Common.one_le_of_pos dp))
  have read : Γ ⊢[PRAAx] nativeTwist q o d c (u*a) ≐ T := by
    refine (native_twist_reduce q o d c (u*a) hq dp).eqTrans (Prf.eqTrans ?_
      (native_twist_reduce q o d c (negativeIndex P a) hq dp).eqSymm)
    ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl q, .eqRefl o, .eqRefl d, .eqRefl c, negative_remainder P a pos] using [subst_nativeTwist]
  have product := native_twist_product q o d c u a s hq ho hd (half_at_class d hr).andE₂
    (minus_one_unit P pos) hc
  have reflected := distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) product
  have sign := native_minus_one_sign q o d c s hq ho hd hr hHalf
  have scaled := distance_mul_left_one (unit_positive s) (native_reflection_radius q o d c a hq ho) sign
  have right : Γ ⊢[PRAAx] distanceBounded (qmul O F) (qmul S F) sampleRadius (unit s) :=
    distance_congr (qmul_commutative F O) (qmul_commutative F S) (Common.mul_one_right sampleRadius) (.eqRefl _) scaled
  exact distance_triangle_same T _ _ _ _ _ (unit_positive s)
    (distance_symmetric _ _ _ _ (unit_positive s) reflected) right

def fourierReflectionBudget (q d : PTm n) : PTm n :=
  fourierBudget q d+transformRadius (q*d)*reflectionBudget+fourierBudget q d

/-- A negative frequency obeys the same parity at the original finite
Fourier clock, with an error budget independent of the frequency. -/
theorem native_fourier_parity (Q target d c p a s : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ht : Γ ⊢[PRAAx] lt target (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hcop : Γ ⊢[PRAAx] gcd (conductor Q target) d ≐ one)
    (hs : Γ ⊢[PRAAx] le (separationPrecision (totientT (conductor Q target))) s)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor s) c)
    (hHalf : Γ ⊢[PRAAx] le (halfTurnClock (totientT (conductor Q target)) s) c) :
    let q := conductor Q target
    let o := primitiveOrdinal Q target
    Γ ⊢[PRAAx] distanceBounded (frequencySum q o d c p (negativeIndex (q*d) a))
      (qmul (paritySign (thetaParity Q target)) (frequencySum q o d c p a)) (fourierReflectionBudget q d) (unit s) := by
  intro q o
  let b := parityBit q o
  let S := paritySign b
  let τ := gaussSum q o d c p
  let r := negativeIndex (q*d) a
  let B := unit s
  let F := nativeTwist q o d c a
  let R := nativeTwist q o d c r
  let Y := qmul (point F) τ
  let L := qmul (point R) τ
  have hB := unit_positive (Γ := Γ) s
  have hb : Γ ⊢[PRAAx] (b ≐ zero) ⋎ (b ≐ one) := Common.eqb_zero_or_one _ _
  have packet := selected_induces Q target hQ ht
  have qpos := Common.pos_of_one_le packet.andE₁
  have ho := packet.andE₂.andE₂.andE₁
  have hp := Common.one_le_mul q d packet.andE₁ (le_trans (le_succ_self one) hd.andE₁)
  have hodd := (half_at_class d hr).andE₂
  have right := native_fourier_identity Q target d c p a s hQ ht hd hodd hcop hs hc
  have left := native_fourier_identity Q target d c p r s hQ ht hd hodd hcop hs hc
  have raw := native_class_parity q o d c a s qpos ho hd hr hc hHalf
  have conj := point_distance _ _ _ _ hB raw
  have scaled := distance_mul_left_one hB (gauss_sum_bounded q o d c p qpos ho hp) conj
  have reshape : Γ ⊢[PRAAx] qmul τ (point (qmul S F)) ≐ qmul S Y :=
    (qmul_commutative τ _).eqTrans ((qmul_congr ((point_mul S F).eqTrans
      (qmul_congr (sign_real b hb) (.eqRefl _))) (.eqRefl τ)).eqTrans (qmul_associative _ _ _))
  have middle := distance_congr (qmul_commutative τ (point R)) reshape (.eqRefl _) (.eqRefl _) scaled
  have endNear := multiply_distance_bound S _ _ _ _ hB (sign_bounded b hb)
    (distance_symmetric _ _ _ _ hB right)
  exact distance_triangle_same _ _ _ _ _ B hB (distance_triangle_same _ L _ _ _ B hB left middle) endNear

#print axioms native_class_parity
#print axioms native_fourier_parity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeClassParity
