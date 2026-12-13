import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlocks

/-! Match the whole root exponent exactly, including the p-powers
carried by the chosen coordinates. The denominator stays p^i i!
even for blocks containing many occurrences. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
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
open private input_next from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradedProduct
open TerminalJetExponential (divisor divisor_positive subst_divisor whole rootExponent)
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
  ipra_rw [end_list_degree p J G i hp,add_assoc,(eq_add_of_le h).eqSymm]
  exact series_scale_quotient _ _ _ _ _ _ hW hD

def seriesNumber (p c z : PTm n) := normalize (ZT.ofNat (pw p c*z)) one
ipra_subst seriesNumber [ZT.subst_ofNat]

theorem series_number_one (p : PTm n) : Γ ⊢[PRAAx] seriesNumber p zero one ≐ scalarOne := by
  unfold seriesNumber
  ipra_rw [pw_zero,one_mul] using [subst_normalize,ZT.subst_ofNat]

theorem series_number_mul (p a b x y : PTm n) :
    Γ ⊢[PRAAx] seriesNumber p (a+b) (x*y) ≐ multiply (seriesNumber p a x) (seriesNumber p b y) := by
  have e : Γ ⊢[PRAAx] pw p (a+b)*(x*y) ≐ pw p a*x*(pw p b*y) := by
    ipra_rw [pw_add]
    ipra_ring
  unfold seriesNumber
  ipra_rw [e] using [subst_normalize,ZT.subst_ofNat]
  exact scale_fraction _ _ _ (le_refl _)

theorem series_power_fraction (p W D I J G Z i c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (totalDegree G i) (seriesBudget W D I i c)) :
    Γ ⊢[PRAAx] powerFraction p W D J (endList p J zero G i) (endList p J one Z i)
      i (seriesExtra W D I G i c) ≐
      multiply (seriesNumber p c (gradeInput Z i)) (TerminalJetExponential.scalar p D I i) := by
  have eq : Γ ⊢[PRAAx] pw p (whole p D I i + c) * gradeInput Z i ≐
      pw p c * gradeInput Z i * pw p (whole p D I i) := by
    ipra_rw [pw_add]
    ipra_ring
  unfold powerFraction
  ipra_rw [series_power_whole p W D I J G i c hp hW hD h,end_list_input p J Z i hp,eq]
    using [subst_normalize,ZT.subst_ofNat]
  exact scale_fraction _ _ _ (divisor_positive p i hp)

#print axioms series_scale_quotient
#print axioms series_power_whole
#print axioms series_number_one
#print axioms series_number_mul
#print axioms series_power_fraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
