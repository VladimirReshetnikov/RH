import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDenominatorSum

/-! A common CM grid bounds the sum over all target ranks. -/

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




open SpreadResidueInjection (count_lower)

def jointF : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  joint (fstT a) (sndT a) (fstT b) (sndT (var 1)) (sndT b) (var 0)

def jointTest : PTm 2 :=
  monus one (eqb (inst2 jointF (var 0) (sndT (var 1))) (fstT (var 1)))

def jointG : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  Search.mu jointTest (total (fstT a) (sndT a) (fstT b) (sndT (var 1)) (sndT b))
    (pairT (var 0) (var 1))

theorem jointF_at (s e p k q i : PTm n) :
    Γ ⊢[PRAAx] inst2 jointF i (targetArgs s e p k q) ≐ joint s e p k q i := by
  ipra_eval [jointF,targetArgs,matchData,subst_joint]

theorem jointG_at (s e p k q j : PTm n) :
    Γ ⊢[PRAAx] inst2 jointG j (targetArgs s e p k q) ≐
      Search.mu jointTest (total s e p k q) (pairT j (targetArgs s e p k q)) := by
  ipra_eval [jointG,targetArgs,matchData,Search.mu,subst_total]

theorem joint_test (s e p k q i j : PTm n) :
    Γ ⊢[PRAAx] inst2 jointTest i (pairT j (targetArgs s e p k q)) ≐
      monus one (eqb (joint s e p k q i) j) := by
  ipra_eval [jointTest,jointF,targetArgs,matchData,subst_eqb,subst_joint]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le k (halfRank s e))
  (hq : Γ ⊢[PRAAx] prime q)
include hp hk hq

theorem joint_cancel (hi : Γ ⊢[PRAAx] lt i (total s e p k q)) :
    Γ ⊢[PRAAx] inst2 jointG (joint s e p k q i) (targetArgs s e p k q) ≐ i := by
  have u := (joint_test (Γ := Γ) s e p k q i (joint s e p k q i)).eqTrans
    ((congrMonus (.eqRefl _) (eqb_of_eq (.eqRefl _))).eqTrans (monus_self _))
  have b := Search.search_found (f := jointTest) u hi
  have d := Common.eq_of_eqb_compl_zero ((joint_test _ _ _ _ _ _ _).eqSymm.eqTrans b.andE₂.andE₁)
  exact (jointG_at _ _ _ _ _ _).eqTrans (joint_unique s e hp hk hq b.andE₁ hi d)

theorem aggregate : Γ ⊢[PRAAx] le (total s e p k q) (volume (p*q) (halfRank s e)) := by
  refine le_congr (Common.mul_one_right _) (sum_one_body _ zero)
    (count_lower jointF jointG one _ _ (targetArgs s e p k q) zero one ?_)
  ipra_enter [hi] with [hp,hk,hq] using [subst_prime,subst_targetArgs,subst_total,subst_volume,subst_halfRank]
  have t := joint_lt _ _ hp hk hq hi
  refine .andI (lt_congr (jointF_at _ _ _ _ _ _).eqSymm (.eqRefl _) t)
    (.andI ?_ (by simp [inst2]; exact le_refl _))
  exact (congrInst2 jointG (jointF_at _ _ _ _ _ _) (.eqRefl _)).eqTrans (joint_cancel _ _ hp hk hq hi)

#print axioms jointF_at
#print axioms jointG_at
#print axioms joint_test
#print axioms joint_cancel
#print axioms aggregate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Denominator
