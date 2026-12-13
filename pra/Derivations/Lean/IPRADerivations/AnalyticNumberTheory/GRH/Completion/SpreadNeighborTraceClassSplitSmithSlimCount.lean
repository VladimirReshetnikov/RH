import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimJoint

/-! Bound the sum of isometry counts from rank zero by a single
reduced grid of prefix-supported similitudes at scale q. -/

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





open Denominator (total subst_total)
open SpreadResidueInjection (count_lower)

def body : PTm 2 :=
  let a := fstT (var 1)
  hit (fstT a) (sndT a) (sndT (var 1)) (var 0)

def gridCount (s e q : PTm n) :=
  ap2 (sumF body) (volume q (halfRank s e)) (data s e q)

ipra_subst gridCount [subst_ap2,subst_volume,subst_halfRank,subst_data]

def encode : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  joint (fstT a) (sndT a) (fstT b) (sndT b) (var 0)

def test : PTm 2 :=
  monus one (eqb (inst2 encode (var 0) (sndT (var 1))) (fstT (var 1)))

def decode : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  Search.mu test (total (fstT a) (sndT a) (fstT b) zero (sndT b)) (pairT (var 0) (var 1))

theorem body_at (s e q i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data s e q) ≐ hit s e q i := by
  ipra_eval [body,data,subst_hit]

theorem encode_at (s e p q i : PTm n) :
    Γ ⊢[PRAAx] inst2 encode i (matchData s e p q) ≐ joint s e p q i := by
  ipra_eval [encode,matchData,subst_joint]

theorem decode_at (s e p q j : PTm n) :
    Γ ⊢[PRAAx] inst2 decode j (matchData s e p q) ≐
      Search.mu test (total s e p zero q) (pairT j (matchData s e p q)) := by
  ipra_eval [decode,matchData,Search.mu,subst_total]

theorem test_at (s e p q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 test i (pairT j (matchData s e p q)) ≐ monus one (eqb (joint s e p q i) j) := by
  ipra_eval [test,encode,matchData,subst_eqb,subst_joint]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
include hp hq

theorem decode_encode (hi : Γ ⊢[PRAAx] lt i (total s e p zero q)) :
    Γ ⊢[PRAAx] inst2 decode (joint s e p q i) (matchData s e p q) ≐ i := by
  have u := (test_at (Γ := Γ) s e p q i (joint s e p q i)).eqTrans
    ((congrMonus (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (monus_self _))
  have b := Search.search_found (f := test) u hi
  have d := Common.eq_of_eqb_compl_zero ((test_at _ _ _ _ _ _).eqSymm.eqTrans b.andE₂.andE₁)
  exact (decode_at _ _ _ _ _).eqTrans (joint_unique s e hp hq b.andE₁ hi d)

theorem reduced_count : Γ ⊢[PRAAx] le (total s e p zero q) (gridCount s e q) := by
  refine le_congr (Common.mul_one_right _) (.eqRefl _)
    (count_lower encode decode body _ _ (matchData s e p q) (data s e q) one ?_)
  ipra_enter [hi] with [hp,hq] using [subst_prime,subst_matchData,subst_total,subst_volume,
    subst_halfRank,subst_data]
  refine .andI (lt_congr (encode_at _ _ _ _ _).eqSymm (.eqRefl _) (joint_lt _ _ _ _ _)) (.andI ?_ ?_)
  · exact (congrInst2 decode (encode_at _ _ _ _ _) (.eqRefl _)).eqTrans (decode_encode _ _ hp hq hi)
  · exact le_congr (.eqRefl _) ((congrInst2 body (encode_at _ _ _ _ _) (.eqRefl _)).eqTrans
      ((body_at _ _ _ _).eqTrans (joint_hit _ _ hp hq hi))).eqSymm (le_refl _)

#print axioms body_at
#print axioms encode_at
#print axioms decode_at
#print axioms test_at
#print axioms decode_encode
#print axioms reduced_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
