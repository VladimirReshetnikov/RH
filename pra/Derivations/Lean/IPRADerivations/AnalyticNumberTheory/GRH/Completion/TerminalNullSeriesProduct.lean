import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.PaddedRecords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerBlockCoefficient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesOrder

/-! Accumulate the integral factors, grade budget and coordinate
product simultaneously over the selected coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

export LeanProofs.IPRA.Foundations.PowerBlocks
  (padEntry subst_padEntry endBlockBody endBlock subst_endBlock end_block_at end_block_last
   end_block_before series_degree_succ end_block_degree end_block_value endListBody endList
   subst_endList end_list_at end_list_picked end_list_degree end_list_input)

export LeanProofs.IPRA.Analysis.GradedExponential
  (seriesBudget subst_seriesBudget seriesExtra subst_seriesExtra series_scale_quotient
   series_power_whole series_power_fraction seriesUnits subst_seriesUnits series_units_next
   seriesFactor subst_seriesFactor series_budget_next series_number_next seriesPack
   subst_seriesPack series_pack_at series_scalar_reorder)

export LeanProofs.IPRA.Analysis.RationalNaturalFractions (powerMultiple subst_powerMultiple)

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open private integral_one integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesFactors (p W D I G Z C U M u x i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    seriesFactor (Syn.shift p) (Syn.shift W) (Syn.shift D) (Syn.shift I)
      (entry (Syn.shift G) (var 0)) (entry (Syn.shift Z) (var 0))
      (entry (Syn.shift C) (var 0)) (entry (Syn.shift U) (var 0))
      (inst3 lastRows (var 0) (digit (Syn.shift M) (Syn.shift u) (var 0)) (Syn.shift x)))
ipra_subst seriesFactors [Syn.subst_shift,Syn.shift_subst]

def seriesPrefix (p W D I G Z C U M u x i : PTm n) :=
  integral p (seriesUnits U i) ⋏
    le (totalDegree G i) (seriesBudget W D I i (totalDegree C i)) ⋏
    pickProduct lastRows M i u x ≐
      multiply (seriesUnits U i) (powerMultiple p (totalDegree C i) (entryProduct Z i))
ipra_subst seriesPrefix [totalDegree]

theorem series_prefix_next (p W D I G Z C U M u x i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ih : Γ ⊢[PRAAx] seriesPrefix p W D I G Z C U M u x i)
    (h : Γ ⊢[PRAAx] seriesFactor p W D I (entry G i) (entry Z i) (entry C i) (entry U i)
      (inst3 lastRows i (digit M u i) x)) :
    Γ ⊢[PRAAx] seriesPrefix p W D I G Z C U M u x (succ i) := by
  refine .andI (integral_congr p (series_units_next _ _)
    (integral_multiply _ _ _ hp ih.andE₁ h.andE₁)) (.andI ?_ ?_)
  · exact le_congr (series_degree_succ _ _).eqSymm (series_budget_next _ _ _ _ _).eqSymm
      (add_le_add₂ ih.andE₂.andE₁ h.andE₂.andE₁)
  · refine (pick_product_next _ _ _ _ _).eqTrans
      ((multiply_congr ih.andE₂.andE₂ h.andE₂.andE₂).eqTrans ?_)
    exact (multiply_pair_swap _ _ _ _).eqTrans
      (multiply_congr (series_units_next _ _).eqSymm (series_number_next _ _ _ _).eqSymm)

theorem series_prefix (p W D I G Z C U M u x i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] seriesFactors p W D I G Z C U M u x i) :
    Γ ⊢[PRAAx] seriesPrefix p W D I G Z C U M u x i := by
  ipra_induct_upto i using [subst_seriesPrefix]
  · refine .andI (integral_congr p (product_zero _ _) (integral_one p hp))
      (.andI (le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)) ?_)
    have e : Γ ⊢[PRAAx] powerMultiple p (totalDegree C zero) (entryProduct Z zero) ≐ scalarOne := by
      unfold totalDegree entryProduct
      ipra_rw [sum_zero,prod_zero] using [subst_powerMultiple]
      exact RationalNaturalFractions.power_multiple_zero _ _
    exact (product_zero _ _).eqTrans
      ((RationalSumConstants.multiply_one_right scalarOne
        (RationalNormalForm.normalize_well_formed _ _ (le_refl one))).eqSymm.eqTrans
          (multiply_congr (product_zero _ _).eqSymm e.eqSymm))
  · ipra_step [ih,hj] with [hp,h] using [subst_seriesPrefix,subst_seriesFactors,Fermat.subst_prime]
    refine series_prefix_next _ _ _ _ _ _ _ _ _ _ _ _ hp ih ?_
    ipra_elim h at (var 0) with [hj] using [seriesFactors,subst_seriesFactor,subst_entry,subst_inst3,subst_digit]

#print axioms series_prefix_next
#print axioms series_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
