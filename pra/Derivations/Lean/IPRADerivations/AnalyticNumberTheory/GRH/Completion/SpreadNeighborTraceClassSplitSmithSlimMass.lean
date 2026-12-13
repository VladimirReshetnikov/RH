import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimCount

/-! A necessary arithmetic cost of the base class. Every rank in it
accounts for a full copy of the base automorphism group among the
prefix-supported CM words at scale q. -/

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





open Denominator (total target_counts targetArgs subst_targetArgs)
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (inst2_mul)

def baseFrequency (s e p : PTm n) := frequency s e p (classIndex s e p zero)
def baseOrder (s e p : PTm n) := isoCount s e p zero p zero

ipra_subst baseFrequency [subst_frequency,subst_classIndex]
ipra_subst baseOrder [subst_isoCount]

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
include hp

theorem base_column : Γ ⊢[PRAAx] total s e p zero p ≐
    inst2 (pB rawIso) zero (pairT (sampleSize s e) (data s e p)) := by
  refine Prf.eqTrans ?_ (pB_at _ _ _ _).eqSymm
  unfold total Foundations.DisjointSums.Sp
  apply sum_congr_bounded
  ipra_enter [hi] with [hp] using [subst_prime,subst_inst2,subst_sampleSize,subst_targetArgs,subst_data]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst3]
  exact (target_counts _ _ _ _ _ _).eqTrans
    ((isoCount_symm _ _ hp (zero_le _) hp (Common.le_of_lt_succ hi)).eqTrans
      (rawIso_at _ _ _ _ _).eqSymm)

theorem total_frequency :
    Γ ⊢[PRAAx] total s e p zero p ≐ baseOrder s e p * baseFrequency s e p := by
  have a := class_complete s e hp (zero_le _)
  have d := same_order s e hp (class_kept s e a.andE₁).andE₁ hp (zero_le _) a.andE₂
  have g := isometry_column s e hp (Common.one_le_succ (halfRank s e))
  rw [inst2_mul orderTable sizes] at g
  exact (base_column s e hp).eqTrans (g.eqTrans
    (congrMul ((order_at _ _ _ _).eqTrans d) (sizes_at _ _ _ _)))

theorem base_charge :
    Γ ⊢[PRAAx] le (baseOrder s e p * baseFrequency s e p) (gridCount s e p) :=
  le_congr (total_frequency s e hp) (.eqRefl _) (reduced_count s e hp hp)

theorem base_mass :
    Γ ⊢[PRAAx] le (common s e p * baseFrequency s e p)
      (rankWeight s e p zero * gridCount s e p) := by
  have d := rankWeight_exact s e hp (zero_le _)
  have g := mul_le_mul_left (rankWeight s e p zero) (base_charge s e hp)
  unfold baseOrder at g
  exact le_congr (Prf.eqTrans (by ipra_ring) (congrMul d (.eqRefl _))) (.eqRefl _) g

#print axioms base_column
#print axioms total_frequency
#print axioms base_charge
#print axioms base_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
