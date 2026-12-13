import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimMass

/-! Restrict the arithmetic grid to any initial segment of the
Smith ranks. This can discard all full-rank similitudes. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open Denominator (rankOf total targetArgs targetCounts target_spec subst_targetArgs subst_total)
open LeanProofs.IPRA.Foundations.DisjointSums (Sp prefix_mono owner_le)
open LeanProofs.IPRA.Signum (sg sg_succ)
open SpreadResidueInjection (count_lower)

def subtotal (s e p q r : PTm n) :=
  Sp targetCounts r (targetArgs s e p zero q)

def shortTest (s e q r w : PTm n) :=
  hit s e q w * sg (monus r (label s e q w))

def shortBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  shortTest (fstT a) (sndT a) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

def shortCount (s e q r : PTm n) :=
  ap2 (sumF shortBody) (volume q (halfRank s e)) (pairT (data s e q) r)

ipra_subst subtotal [Sp,subst_ap2,subst_targetArgs]
ipra_subst shortCount [subst_ap2,subst_volume,subst_halfRank,subst_data]
ipra_subst shortTest [subst_hit,sg,subst_label]

theorem short_at (s e q r i : PTm n) :
    Γ ⊢[PRAAx] inst2 shortBody i (pairT (data s e q) r) ≐ shortTest s e q r i := by
  ipra_eval [shortBody,data,subst_shortTest]

theorem earlier (s e : PTm n) (h : Γ ⊢[PRAAx] lt i (subtotal s e p q r)) :
    Γ ⊢[PRAAx] lt (rankOf s e p zero q i) r := by
  refine .orE (lt_or_le _ _) Prf.hyp0 ?_
  have g := owner_le (Γ := Γ) (B := targetCounts) (N := sampleSize s e)
    (z := i) (x := targetArgs s e p zero q)
  exact le_lt_absurd _ (le_trans (prefix_mono _ _ Prf.hyp0) g.wk) h.wk

theorem in_total (s e : PTm n) (hr : Γ ⊢[PRAAx] le r (sampleSize s e))
    (h : Γ ⊢[PRAAx] lt i (subtotal s e p q r)) : Γ ⊢[PRAAx] lt i (total s e p zero q) :=
  lt_of_lt_of_le h (prefix_mono _ _ hr)

private theorem marked (d : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] sg (monus r i) ≐ one := by
  ipra_rw [Common.pos_of_one_le (Common.one_le_monus_of_lt i r d),sg_succ] using [sg]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
  (hr : Γ ⊢[PRAAx] le r (sampleSize s e))
include hp hq hr

theorem short_pass (hi : Γ ⊢[PRAAx] lt i (subtotal s e p q r)) :
    Γ ⊢[PRAAx] shortTest s e q r (joint s e p q i) ≐ one := by
  have u := in_total s e hr hi
  have a := target_spec s e u
  have d := lt_congr (code_label s e hp hq a.andE₁ a.andE₂).eqSymm (.eqRefl _) (earlier s e hi)
  exact (congrMul (joint_hit s e hp hq u) (marked d)).eqTrans (one_mul _)

theorem short_bound : Γ ⊢[PRAAx] le (subtotal s e p q r) (shortCount s e q r) := by
  refine le_congr (Common.mul_one_right _) (.eqRefl _)
    (count_lower encode decode shortBody _ _ (matchData s e p q) (pairT (data s e q) r) one ?_)
  ipra_enter [hi] with [hp,hq,hr] using [subst_prime,subst_matchData,subst_subtotal,subst_volume,
    subst_halfRank,subst_data,subst_sampleSize]
  refine .andI (lt_congr (encode_at _ _ _ _ _).eqSymm (.eqRefl _) (joint_lt _ _ _ _ _)) (.andI ?_ ?_)
  · exact (congrInst2 decode (encode_at _ _ _ _ _) (.eqRefl _)).eqTrans
      (decode_encode _ _ hp hq (in_total _ _ hr hi))
  · exact le_congr (.eqRefl _) ((congrInst2 shortBody (encode_at _ _ _ _ _) (.eqRefl _)).eqTrans
      ((short_at _ _ _ _ _).eqTrans (short_pass _ _ hp hq hr hi))).eqSymm (le_refl _)

#print axioms short_at
#print axioms earlier
#print axioms in_total
#print axioms short_pass
#print axioms short_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
