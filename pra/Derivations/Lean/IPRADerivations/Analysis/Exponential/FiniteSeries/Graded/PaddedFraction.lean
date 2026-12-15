import IPRADerivations.Foundations.PowerBlockPadding
import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockSelection
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples

/-! Match the whole root exponent exactly, including the p-powers
carried by the chosen coordinates. The denominator stays p^i i!
even for blocks containing many occurrences. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GRH.TerminalFillingKronecker (totalDegree)
open Primes (prime)
open ExponentialScales (whole rootExponent)
open ExponentialScalar (divisor divisor_positive subst_divisor)
open RationalNaturalFractions (scale_fraction)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize subst_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesBudget (W D I i c : PTm n) := W*I*i + W*D*c
ipra_subst seriesBudget

def seriesExtra (W D I G i c : PTm n) := monus (seriesBudget W D I i c) (totalDegree G i)
ipra_subst seriesExtra [totalDegree]

theorem series_scale_quotient (p W D I i c : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] quo (W*(p+one)*i + seriesBudget W D I i c) (W*D) ≐ whole p D I i + c := by
  have eq : Γ ⊢[PRAAx] W*(p+one)*i + seriesBudget W D I i c ≐ W*rootExponent p I i + W*D*c := by
    unfold seriesBudget rootExponent
    ipra_ring
  exact (congrAp2 quoF eq (.eqRefl _)).eqTrans
    ((Division.div_mod_add_mul (Common.pos_of_one_le (Common.one_le_mul _ _ hW hD))).andE₁.eqTrans
      (congrAdd (Division.quo_mul_mul (Common.pos_of_one_le hD) (Common.pos_of_one_le hW)) (.eqRefl _)))

theorem series_power_whole (p W D I J G i c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (totalDegree G i) (seriesBudget W D I i c)) :
    Γ ⊢[PRAAx] powerWhole p W D J (endList p J zero G i) i (seriesExtra W D I G i c) ≐ whole p D I i + c := by
  unfold powerWhole exponentialGrade seriesExtra
  ipra_rw [end_list_degree p J G i (le_trans Common.one_le_two hp.andE₁),add_assoc,(eq_add_of_le h).eqSymm]
  exact series_scale_quotient _ _ _ _ _ _ hW hD

export RationalNaturalFractions (powerMultiple subst_powerMultiple)

theorem series_power_fraction (p W D I J G Z i c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (totalDegree G i) (seriesBudget W D I i c)) :
    Γ ⊢[PRAAx] powerFraction p W D J (endList p J zero G i) (endList p J one Z i)
      i (seriesExtra W D I G i c) ≐
      multiply (powerMultiple p c (entryProduct Z i)) (ExponentialScalar.scalar p D I i) := by
  have eq : Γ ⊢[PRAAx] pw p (whole p D I i + c) * entryProduct Z i ≐
      pw p c * entryProduct Z i * pw p (whole p D I i) := by
    ipra_rw [pw_add]
    ipra_ring
  unfold powerFraction
  ipra_rw [series_power_whole p W D I J G i c hp hW hD h,end_list_input p J Z i (le_trans Common.one_le_two hp.andE₁),eq]
    using [subst_normalize,ZT.subst_ofNat]
  exact scale_fraction _ _ _ (divisor_positive p i hp)

#print axioms series_scale_quotient
#print axioms series_power_whole
#print axioms series_power_fraction

end LeanProofs.IPRA.Analysis.GradedExponential
