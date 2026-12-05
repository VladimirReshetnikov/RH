import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerPrefixReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistColumnFold
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalMeanFreeTable

/-! A common integral comparison for the signed quadratic term at the
product modulus and the original progression term at its own modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedEulerProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul ofGaussian_canonical)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit_positive)
open GeneratedExponentTables (count)
open StandardGaussianFiniteFolds (naturalPoint)
open PrimeRemainderEulerWeightReadback (natural_congr)
open PrimeRemainderHarmonicBound (twistedResidue)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open RetainedCharacterColumn (characterColumn)
open RetainedCharacterProgressionColumn (progressionValue residueBit residue_iff_identity
  column_against_progression_relative)
open PrimeRemainderTwistColumnFold (columnInput observedBody signed_coefficient_projection)
open PrimeRemainderTwistColumnGuards (twisted_residue_signed_split)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem point_bridge (a : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalNaturalScale.naturalPoint a ≐ naturalPoint a :=
  PrincipalMeanFreeTable.natural_radius a

private theorem natural_product (a b : PTm n) : Γ ⊢[PRAAx]
    qmul (naturalPoint a) (naturalPoint b) ≐ naturalPoint (a*b) :=
  (qmul_congr (point_bridge a).eqSymm (point_bridge b).eqSymm).eqTrans
    ((GaussianRationalNaturalScale.natural_point_mul a b).eqTrans (point_bridge (a*b)))

private theorem natural_add (a b : PTm n) : Γ ⊢[PRAAx]
    qadd (naturalPoint a) (naturalPoint b) ≐ naturalPoint (a+b) :=
  (qadd_congr (point_bridge a).eqSymm (point_bridge b).eqSymm).eqTrans
    ((GaussianRationalNaturalScale.natural_point_add a b).eqTrans (point_bridge (a+b)))

private def on (q t : PTm n) : PTm n := eqb (rem t q) (rem one q)

private theorem exact_on (q t : PTm n) (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] residueBit t q ≐ on q t := by
  refine (eq_or_ne (rem t q) (rem one q)).orE ?_ ?_
  · exact (eqb_of_eq ((residue_iff_identity t q ht.wk hq.wk).iffMpr Prf.hyp0)).eqTrans
      (eqb_of_eq Prf.hyp0).eqSymm
  · have absent : neg (rem t q ≐ rem one q)::Γ ⊢[PRAAx] neg (rem (monus t one) q ≐ zero) :=
      .impI (.impE Prf.hyp0.wk ((residue_iff_identity t q ht.wk.wk hq.wk.wk).iffMp Prf.hyp0))
    exact (eqb_of_ne absent).eqTrans (eqb_of_ne Prf.hyp0).eqSymm

/-- The product of the two augmented counts is used to clear the
character averages. -/
def clearingCount (q d : PTm n) : PTm n := succ (count q)*succ (count (q*d))

/-- The ordinary character column is at q, including integers divisible
by the quadratic conductor. Only the quadratic terms use q*d. -/
def projectedSelector (q d p t : PTm n) : PTm n :=
  let Q := q*d
  let B := naturalPoint (succ (count Q))
  let C := naturalPoint (succ (count q))
  let y := columnInput t q d p
  qsub
    (qadd (qmul B (characterColumn q p t)) (qmul C (sum (observedBody false) Q y)))
    (qmul C (sum (observedBody true) Q y))

private theorem base_reference (q d t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] qmul (naturalPoint (succ (count (q*d)))) (progressionValue q t) ≐
      naturalPoint (clearingCount q d*on q t) :=
  (natural_product _ _).eqTrans (natural_congr
    ((congrMul (.eqRefl _) (congrMul (.eqRefl _) (exact_on q t hq ht))).eqTrans
      (by unfold clearingCount; ipra_ring)))

private theorem quadratic_reference (q d w : PTm n) : Γ ⊢[PRAAx]
    qmul (naturalPoint (succ (count q))) (qmul (naturalPoint w) (naturalPoint (succ (count (q*d))))) ≐
      naturalPoint (clearingCount q d*w) :=
  (qmul_congr (.eqRefl _) (natural_product _ _)).eqTrans
    ((natural_product _ _).eqTrans (natural_congr (by unfold clearingCount; ipra_ring)))

private theorem recombine (q d t : PTm n) :
    let D := clearingCount q d
    let P := on q t * inst2 quadP t d
    let M := on q t * inst2 quadM t d
    Γ ⊢[PRAAx] qsub (qadd (naturalPoint (D*on q t)) (naturalPoint (D*M))) (naturalPoint (D*P)) ≐
      naturalPoint (D*twistedResidue d q t) := by
  intro D P M
  have split : Γ ⊢[PRAAx] D*on q t+D*M ≐ D*twistedResidue d q t+D*P :=
    (by ipra_ring : Γ ⊢[PRAAx] D*on q t+D*M ≐ D*(on q t+M)).eqTrans
      ((congrMul (.eqRefl _) (twisted_residue_signed_split d q t).eqSymm).eqTrans (by dsimp only [P,on]; ipra_ring))
  have add := (natural_add (D*on q t) (D*M)).eqTrans
    ((natural_congr split).eqTrans (natural_add (D*twistedResidue d q t) (D*P)).eqSymm)
  exact (qsub_congr add (.eqRefl _)).eqTrans
    (GaussianReciprocalHorner.qsub_add_cancel _ _ (ofGaussian_canonical _ _ (le_refl _)))

/-- The combined columns approximate exactly the original signed
selector times the common cleared count. The quadratic price uses
the product modulus twice, once for each sign. -/
theorem selector_projection (q d p s t : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hQ : Γ ⊢[PRAAx] le two (q*d))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q s)) p)
    (hP : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (q*d) s)) p) :
    Γ ⊢[PRAAx] distanceBounded (projectedSelector q d p t)
      (naturalPoint (clearingCount q d*twistedResidue d q t))
      (clearingCount q d*(one+two*(q*d))) (pw two s) := by
  let Q := q*d
  let B := succ (count Q)
  let C := succ (count q)
  let D := clearingCount q d
  let Y := columnInput t q d p
  let base := qmul (naturalPoint B) (characterColumn q p t)
  let minus := qmul (naturalPoint C) (sum (observedBody false) Q Y)
  let plus := qmul (naturalPoint C) (sum (observedBody true) Q Y)
  let baseRef := naturalPoint (D*on q t)
  let minusRef := naturalPoint (D*(on q t*inst2 quadM t d))
  let plusRef := naturalPoint (D*(on q t*inst2 quadP t d))
  let E := pw two s
  have hE : Γ ⊢[PRAAx] le one E := unit_positive s
  have baseBound : Γ ⊢[PRAAx] distanceBounded base baseRef D E :=
    distance_congr (.eqRefl _) (base_reference q d t hq ht) (mul_comm B C) (.eqRefl _)
      (distance_mul_left_one hE (CharacterPiRadius.natural_point_bounded B)
        (column_against_progression_relative q p t s hq ht hp))
  have signedBound (positive : Bool) :
      Γ ⊢[PRAAx] distanceBounded (qmul (naturalPoint C) (sum (observedBody positive) Q Y))
        (naturalPoint (D*(on q t*inst2 (if positive then quadP else quadM) t d))) (D*Q) E :=
    distance_congr (.eqRefl _) (quadratic_reference q d _) (by dsimp only [D,B,C,Q,clearingCount]; ipra_ring) (.eqRefl _)
      (distance_mul_left_one hE (CharacterPiRadius.natural_point_bounded C)
        (signed_coefficient_projection positive t q d p s ht hq hd hQ hP))
  have added : Γ ⊢[PRAAx] distanceBounded (qadd base minus) (qadd baseRef minusRef) (D+D*Q) E :=
    GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hE baseBound (signedBound false)
  have final := GaussianFastValueCut.distance_difference_same _ _ _ _ _ _ _ hE added (signedBound true)
  exact distance_congr (.eqRefl _) (recombine q d t) (by dsimp only [D,Q]; ipra_ring) (.eqRefl _) final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderSignedEulerProjection
