import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesTerm

/-! Multiply the selected factorizations over the rationals. Since a
later sample combination can cancel denominators, the running invariant
contains the grade bound and the exact product only. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalGaussianEmbedding (scalarOne)
open TerminalFillingKronecker (totalDegree)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open RationalScalarDeterminantGaussianEmbedding (product_zero)
open Primes (prime)
open TerminalJetExponential (coefficients)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def ratioFactor (p W D I g z c a y : PTm n) :=
  le g (W*I + W*D*c) ⋏ y ≐ multiply a (powerMultiple p c z)
ipra_subst ratioFactor

def ratioFactors (p W D I G Z C U M u x i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift i) ⟶
    ratioFactor (Syn.shift p) (Syn.shift W) (Syn.shift D) (Syn.shift I)
      (entry (Syn.shift G) (var 0)) (entry (Syn.shift Z) (var 0))
      (entry (Syn.shift C) (var 0)) (entry (Syn.shift U) (var 0))
      (inst3 lastRows (var 0) (digit (Syn.shift M) (Syn.shift u) (var 0)) (Syn.shift x)))
ipra_subst ratioFactors [Syn.subst_shift,Syn.shift_subst]

def ratioPrefix (p W D I G Z C U M u x i : PTm n) :=
  le (totalDegree G i) (seriesBudget W D I i (totalDegree C i)) ⋏
    pickProduct lastRows M i u x ≐
      multiply (seriesUnits U i) (powerMultiple p (totalDegree C i) (entryProduct Z i))
ipra_subst ratioPrefix [totalDegree]

theorem ratio_prefix_next (p W D I G Z C U M u x i : PTm n)
    (ih : Γ ⊢[PRAAx] ratioPrefix p W D I G Z C U M u x i)
    (h : Γ ⊢[PRAAx] ratioFactor p W D I (entry G i) (entry Z i) (entry C i) (entry U i)
      (inst3 lastRows i (digit M u i) x)) :
    Γ ⊢[PRAAx] ratioPrefix p W D I G Z C U M u x (succ i) := by
  refine .andI ?_ ?_
  · exact le_congr (series_degree_succ _ _).eqSymm (series_budget_next _ _ _ _ _).eqSymm
      (add_le_add₂ ih.andE₁ h.andE₁)
  · refine (pick_product_next _ _ _ _ _).eqTrans
      ((multiply_congr ih.andE₂ h.andE₂).eqTrans ?_)
    exact (multiply_pair_swap _ _ _ _).eqTrans
      (multiply_congr (series_units_next _ _).eqSymm (series_number_next _ _ _ _).eqSymm)

theorem ratio_prefix (p W D I G Z C U M u x i : PTm n)
    (h : Γ ⊢[PRAAx] ratioFactors p W D I G Z C U M u x i) :
    Γ ⊢[PRAAx] ratioPrefix p W D I G Z C U M u x i := by
  ipra_induct_upto i using [subst_ratioPrefix]
  · refine .andI (le_congr (sum_zero _ _).eqSymm (.eqRefl _) (zero_le _)) ?_
    have e : Γ ⊢[PRAAx] powerMultiple p (totalDegree C zero) (entryProduct Z zero) ≐ scalarOne := by
      unfold totalDegree entryProduct
      ipra_rw [sum_zero,prod_zero] using [subst_powerMultiple]
      exact RationalNaturalFractions.power_multiple_zero _ _
    exact (product_zero _ _).eqTrans
      ((RationalSumConstants.multiply_one_right scalarOne
        (RationalNormalForm.normalize_well_formed _ _ (le_refl one))).eqSymm.eqTrans
          (multiply_congr (product_zero _ _).eqSymm e.eqSymm))
  · ipra_step [ih,hj] with [h] using [subst_ratioPrefix,subst_ratioFactors]
    refine ratio_prefix_next _ _ _ _ _ _ _ _ _ _ _ _ ih ?_
    ipra_elim h at (var 0) with [hj] using [ratioFactors,subst_ratioFactor,subst_entry,subst_inst3,subst_digit]

#print axioms ratio_prefix_next
#print axioms ratio_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
