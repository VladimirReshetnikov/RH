import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorDisjoint
import IPRADerivations.Foundations.DisjointSums

/-! Encode all isometries to a target prime as a single disjoint sum. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator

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




open LeanProofs.IPRA.Foundations.DisjointSums (Sp owner owner_found local_lt reconstruct)

def targetArgs (s e p k q : PTm n) := pairT (matchData s e p q) k
def targetCounts : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  isoCount (fstT a) (sndT a) (fstT b) (sndT (var 1)) (sndT b) (var 0)

theorem target_counts (s e p k q l : PTm n) :
    Γ ⊢[PRAAx] inst2 targetCounts l (targetArgs s e p k q) ≐ isoCount s e p k q l := by
  ipra_eval [targetCounts,targetArgs,matchData,subst_isoCount]

def total (s e p k q : PTm n) := Sp targetCounts (sampleSize s e) (targetArgs s e p k q)
def rankOf (s e p k q i : PTm n) :=
  owner targetCounts (sampleSize s e) i (targetArgs s e p k q)
def indexOf (s e p k q i : PTm n) :=
  monus i (Sp targetCounts (rankOf s e p k q i) (targetArgs s e p k q))
def joint (s e p k q i : PTm n) :=
  code s e p k q (rankOf s e p k q i) (indexOf s e p k q i)

ipra_subst targetArgs [subst_matchData]
ipra_subst total [Sp,subst_ap2,subst_sampleSize,subst_targetArgs]
ipra_subst joint [subst_code,rankOf,indexOf,Sp,owner,Search.mu,subst_ap2,subst_sampleSize,subst_targetArgs]

theorem target_spec (s e : PTm n) (h : Γ ⊢[PRAAx] lt i (total s e p k q)) :
    Γ ⊢[PRAAx] le (rankOf s e p k q i) (halfRank s e) ⋏
      lt (indexOf s e p k q i) (isoCount s e p k q (rankOf s e p k q i)) :=
  .andI (Common.le_of_lt_succ (owner_found h).andE₁)
    (lt_congr (.eqRefl _) (target_counts _ _ _ _ _ _) (local_lt h))

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q)
include hp hk hq

theorem joint_lt (h : Γ ⊢[PRAAx] lt i (total s e p k q)) :
    Γ ⊢[PRAAx] lt (joint s e p k q i) (volume (p*q) (halfRank s e)) :=
  code_lt s e hp hk hq (target_spec s e h).andE₁ (target_spec s e h).andE₂

theorem joint_unique (a : Γ ⊢[PRAAx] lt i (total s e p k q))
    (b : Γ ⊢[PRAAx] lt j (total s e p k q))
    (d : Γ ⊢[PRAAx] joint s e p k q i ≐ joint s e p k q j) : Γ ⊢[PRAAx] i ≐ j := by
  have x := target_spec s e a
  have y := target_spec s e b
  have t := code_unique s e hp hk hq x.andE₁ y.andE₁ x.andE₂ y.andE₂ d
  have r (v : PTm n) := reconstruct (Γ := Γ) (B := targetCounts) (N := sampleSize s e)
    (z := v) (x := targetArgs s e p k q)
  exact (r i).eqTrans ((congrAdd (congrAp2 _ t.andE₁ (.eqRefl _)) t.andE₂).eqTrans (r j).eqSymm)

#print axioms target_counts
#print axioms target_spec
#print axioms joint_lt
#print axioms joint_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
