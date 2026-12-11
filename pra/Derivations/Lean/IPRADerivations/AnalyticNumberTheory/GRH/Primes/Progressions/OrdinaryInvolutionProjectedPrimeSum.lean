import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryEulerPrimeCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPrimeSignSum

/-! Separate the principal correction from the signed retained corrections
in the projected character sum. -/

set_option autoImplicit false
set_option maxRecDepth 1024

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionProjectedPrimeSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open GaussianRationalHorner (canonical qadd qmul qzero qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative)
open GaussianRationalReciprocal (qone bound_congr bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qzero_add qadd_sub_cancel)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_succ sum_canonical)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right qadd_commutative)
open CountedDiskMercatorLogCell (real_twice_distance)
open GeneratedExponentTables (count subst_count)
open GeneratedRealCharacterSample (signedPoint)
open RetainedCharacterInvolutionPhase (ordinary_sample_near_sign)
open RetainedInvolutionWeightedSum (parameters subst_parameters)
open CharacterHalfTurnReadback (halfTurnClock)
open RawExponentTableProgram (totientT)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionExactSignSum (sign)
open OrdinaryEulerPrimeProjection
  (negativeRealTwice projectBody project_at project_add project_zero project_congr sum_project
    primeWeightData subst_primeWeightData)
open OrdinaryEulerPrimeCutoff (primeLinearSum prime_sum_project)
open OrdinaryInvolutionPrimeSignSum (primeCutoff exactPrimeBody exactPrimeSum exact_prime_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem project_canonical (z : PTm n) : Γ ⊢[PRAAx] canonical (negativeRealTwice z) :=
  qmul_canonical _ _

private theorem project_negative (z : PTm n) :
    Γ ⊢[PRAAx] negativeRealTwice (qnegative z) ≐ qnegative (negativeRealTwice z) := by
  let x := negativeRealTwice z
  let y := negativeRealTwice (qnegative z)
  have vanish : Γ ⊢[PRAAx] qadd x y ≐ qzero := (project_add z (qnegative z)).eqSymm.eqTrans
    ((project_congr (GaussianCoefficientNormOrder.qsub_self z)).eqTrans project_zero)
  exact (qadd_sub_cancel x y (project_canonical _)).eqSymm.eqTrans
    ((qsub_congr vanish (.eqRefl x)).eqTrans
      (qzero_add (qnegative x) (GaussianRationalMetric.qnegative_canonical x)))

private theorem project_sign_bound (S z A B : PTm n) (hz : Γ ⊢[PRAAx] canonical z)
    (hB : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] bounded (negativeRealTwice z) A B)
    (hs : Γ ⊢[PRAAx] S ≐ qone ⋎ S ≐ qnegative qone) :
    Γ ⊢[PRAAx] bounded (negativeRealTwice (qmul S z)) A B := by
  ipra_rcases hs as pos | neg with [hz, hB, h]
  · have keep := (qmul_congr pos (.eqRefl z)).eqTrans
      ((qmul_commutative qone z).eqTrans (qmul_one_right z hz))
    exact bound_congr (project_congr keep).eqSymm (.eqRefl _) (.eqRefl _) h
  · have flip := (qmul_congr neg (.eqRefl z)).eqTrans (negative_as_minusOne z).eqSymm
    exact bound_congr ((project_congr flip).eqTrans (project_negative z)).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ hB h)

private def data (M L a b c : PTm n) := pairT M (parameters modulus residue c (primeWeightData L a b))
ipra_subst data [modulus, residue, subst_parameters, subst_primeWeightData]

def projectedRetainedSum (M L a b c : PTm n) : PTm n :=
  sum (projectBody exactPrimeBody) (count modulus) (data M L a b c)

ipra_subst projectedRetainedSum [modulus, subst_count, subst_data, GaussianRationalFiniteSum.subst_sum]

theorem project_distance (z v A B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded z v A B) :
    Γ ⊢[PRAAx] distanceBounded (negativeRealTwice z) (negativeRealTwice v) (two*A) B :=
  real_twice_distance _ _ _ _ hB (GaussianNamedDifference.negative_distance z v A B hB h)

private theorem projected_row (M L a b c o : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectBody exactPrimeBody) o (data M L a b c) ≐
      negativeRealTwice (qmul (sign o) (primeCutoff M L a b c o)) :=
  (project_at _ _ _).eqTrans (project_congr (exact_prime_at M L a b c o))

/-- The appended principal term has exact sign one. -/
theorem principal_split (M L a b c : PTm n) :
    Γ ⊢[PRAAx] negativeRealTwice (exactPrimeSum M L a b c) ≐
      qadd (projectedRetainedSum M L a b c) (primeLinearSum modulus (count modulus) c L a b M) := by
  let o : PTm n := count modulus
  let z := primeCutoff M L a b c o
  have signOne : Γ ⊢[PRAAx] sign o ≐ qone := sel_one (eqb_of_eq (.eqRefl o))
  have read := (projected_row M L a b c o).eqTrans (project_congr
    ((qmul_congr signOne (.eqRefl z)).eqTrans
      ((qmul_commutative qone z).eqTrans (qmul_one_right z (sum_canonical _ _ _)))))
  exact (sum_project exactPrimeBody (succ o) (data M L a b c)).eqSymm.eqTrans
    ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans (qadd_congr (.eqRefl _)
      (read.eqTrans (prime_sum_project modulus o c L a b M residue).eqSymm)))

private theorem retained_row_bound (M L a b c t o A B : PTm n)
    (ho : Γ ⊢[PRAAx] lt o (count modulus)) (hB : Γ ⊢[PRAAx] le one B)
    (ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c)
    (h : Γ ⊢[PRAAx] bounded (primeLinearSum modulus o c L a b M) A B) :
    Γ ⊢[PRAAx] bounded (inst2 (projectBody exactPrimeBody) o (data M L a b c)) A B := by
  let z := primeCutoff M L a b c o
  have near := (ordinary_sample_near_sign o c t ho ht).andE₁
  have choice : Γ ⊢[PRAAx] sign o ≐ signedPoint modulus o residue := sel_zero (eqb_zero_of_lt ho)
  have h' := bound_congr (prime_sum_project modulus o c L a b M residue) (.eqRefl A) (.eqRefl B) h
  have res := project_sign_bound (signedPoint modulus o residue) z A B (sum_canonical _ _ _) hB h' near
  exact bound_congr ((projected_row M L a b c o).eqTrans
    (project_congr (qmul_congr choice (.eqRefl z)))).eqSymm (.eqRefl _) (.eqRefl _) res

/-- Only the retained real correction bounds are needed for the retained
portion of the signed character sum. -/
theorem retained_projection_bound (M L a b c t A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ht : Γ ⊢[PRAAx] le (halfTurnClock (totientT modulus) t) c)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (count modulus)) ⟶
      bounded (primeLinearSum modulus (var 0) (Syn.shift c) (Syn.shift L) (Syn.shift a)
        (Syn.shift b) (Syn.shift M)) (Syn.shift A) (Syn.shift B))) :
    Γ ⊢[PRAAx] bounded (projectedRetainedSum M L a b c) (count modulus*A) B := by
  unfold projectedRetainedSum
  ipra_qsum_bound A B [ho] with [hB, ht] using [modulus, residue, subst_count, subst_data, halfTurnClock,
    RawExponentTableProgram.subst_totientT, GaussianRootSchedule.subst_binaryLength,
    CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterSeparation.halfTurnPrecision,
    CharacterRootQuarterFactors.separationFactor, CharacterRootQuarterProduct.fourthPowerBudget,
    CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
    CharacterRootPhaseCutoffs.productBudget]
  let i : PTm (n+1) := var 0
  let Δ := lt i (count (modulus : PTm (n+1))) :: Γ.map Fm.shift
  have index : Δ ⊢[PRAAx] lt i (count (modulus : PTm (n+1))) := by
    simpa only [Δ, i, modulus, Syn.shift, subst_count, PTm.subst_num] using ho
  have shifted : Δ ⊢[PRAAx] lt i (Syn.shift (count (modulus : PTm n))) := by
    simpa only [Syn.shift, subst_count, modulus, PTm.subst_num] using index
  have hi := h.allOpen.wk.impE shifted
  have numBound : Δ ⊢[PRAAx] le one (Syn.shift B) := by
    simpa only [Δ, i, Syn.shift, subst_count, modulus, PTm.subst_num, PTm.subst_succ, PTm.subst_zero] using hB
  have timeBound : Δ ⊢[PRAAx] le (halfTurnClock (totientT modulus) (Syn.shift t)) (Syn.shift c) := by
    simpa only [Δ, i, Syn.shift, subst_count, modulus, PTm.subst_num, halfTurnClock,
      RawExponentTableProgram.subst_totientT, GaussianRootSchedule.subst_binaryLength,
      CharacterRootQuarterSeparation.halfTurnDenominator, CharacterRootQuarterSeparation.halfTurnPrecision,
      CharacterRootQuarterFactors.separationFactor, CharacterRootQuarterProduct.fourthPowerBudget,
      CharacterCyclicRootMultiplication.cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
      CharacterRootPhaseCutoffs.productBudget, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
      pw, subst_ap2, PTm.subst_succ, PTm.subst_add, PTm.subst_mul, PTm.subst_zero] using ht
  have bound := retained_row_bound (Γ := Δ) (Syn.shift M) (Syn.shift L) (Syn.shift a) (Syn.shift b) (Syn.shift c)
    (Syn.shift t) i (Syn.shift A) (Syn.shift B) index numBound timeBound hi
  simpa only [Δ, i, Syn.shift, subst_count, modulus, PTm.subst_num, subst_data] using bound

#print axioms principal_split
#print axioms retained_projection_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionProjectedPrimeSum
