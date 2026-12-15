import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PaddedFraction

/-! # Records for products of integral factors and powers

Keep the integral multiplier separate from the powers and record the
actual grade and value at the final position of each padded block. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalScalarDeterminantGaussianEmbedding (product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesUnits (U i : PTm n) := RationalScalarDeterminantGaussianEmbedding.product degreeBody i U
ipra_subst seriesUnits [RationalScalarDeterminantGaussianEmbedding.subst_product]

theorem series_units_next (U i : PTm n) :
    Γ ⊢[PRAAx] seriesUnits U (succ i) ≐ multiply (seriesUnits U i) (entry U i) := by
  simpa only [seriesUnits,degree_body_at] using product_succ (Γ := Γ) degreeBody i U

def seriesFactor (p W D I g z c a y : PTm n) :=
  integral p a ⋏ le g (W*I + W*D*c) ⋏ y ≐ multiply a (powerMultiple p c z)
ipra_subst seriesFactor

theorem series_budget_next (W D I C i : PTm n) :
    Γ ⊢[PRAAx] seriesBudget W D I (succ i) (totalDegree C (succ i)) ≐
      seriesBudget W D I i (totalDegree C i) + (W*I + W*D*entry C i) := by
  unfold seriesBudget
  ipra_rw [series_degree_succ]
  ipra_ring

theorem series_number_next (p C Z i : PTm n) :
    Γ ⊢[PRAAx] powerMultiple p (totalDegree C (succ i)) (entryProduct Z (succ i)) ≐
      multiply (powerMultiple p (totalDegree C i) (entryProduct Z i))
        (powerMultiple p (entry C i) (entry Z i)) := by
  ipra_rw [series_degree_succ,entry_product_succ] using [subst_powerMultiple]
  exact RationalNaturalFractions.power_multiple_mul _ _ _ _ _

def seriesPack (p W D I J G Z C U i b : PTm n) :=
  packPower J i (endList p J zero G i) (endList p J one Z i)
    (seriesExtra W D I G i (totalDegree C i)) (multiply b (seriesUnits U i))
ipra_subst seriesPack [totalDegree]

theorem series_pack_at (p W D I J G Z C U i b j : PTm n) (hj : Γ ⊢[PRAAx] lt j i) :
    let v := seriesPack p W D I J G Z C U i b
    Γ ⊢[PRAAx] picked p (powerIndices v) (powerGrades v) j ≐ entry G j ⋏
      picked p (powerIndices v) (powerValues v) j ≐ entry Z j := by
  intro v
  unfold v seriesPack
  ipra_rw [pack_indices,pack_grades,pack_values] using [subst_picked]
  exact .andI (end_list_picked _ _ _ _ _ _ hj) (end_list_picked _ _ _ _ _ _ hj)

theorem series_scalar_reorder (b u q s : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply b u) (multiply q s) ≐ multiply s (multiply b (multiply u q)) :=
  (multiply_associative _ _ _).eqSymm.eqTrans ((multiply_commutative _ _).eqTrans
    (multiply_congr (.eqRefl _) (multiply_associative _ _ _)))

#print axioms series_units_next
#print axioms series_budget_next
#print axioms series_number_next
#print axioms series_pack_at
#print axioms series_scalar_reorder

end LeanProofs.IPRA.Analysis.GradedExponential
