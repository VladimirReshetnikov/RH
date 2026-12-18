import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCalibratedDeterminants
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingDeterminants
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalEqualPowers

/-! # Realize a scalar product as the volume of a commuting chain

Given tᵢ and a level coefficient z, use diag(tᵢ,1,…,1) at each step.
With all other scalars equal to one, the step determinants are tᵢ
and the terminal volume is z^d ∏ tᵢ. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalCommutingDeterminants

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDividedPowers (one_squared power_rationalEq_congr scalar_one_power)
open RationalDivision (multiply_one_left multiply_one_right multiply_rationalEq_congr
  rationalEq_of_eq rationalEq_recode rationalEq_trans rationalEq_refl)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalLiftChainExchange (detBody inst2_detBody ratProd ratProd_congr_bounded
  triangleRegular triProd triProd_ones)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalPrimeValuationOrder (value_one nonzero_of_rationalEq)
open RationalProductValues (regular)
open RationalPulledMetric (common commuting levelAmount scaledDet scaledDet_at)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm 1} {T : PTm 2} {m x : PTm n}

def sections (T : PTm 2) (d : PTm 1) := sectionMat T (common d)

theorem sections_at (T : PTm 2) (d : PTm 1) (i x : PTm n) :
    inst2 (sections T d) i x = sectionMat (inst2 T i x) (readAt d x) := by
  simp only [sections,common,inst2,subst_sectionMat,subst_readAt,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero]

theorem commuting_sections (T : PTm 2) (m : PTm n) (hd : Γ ⊢[PRAAx] le one (readAt d x)) :
    Γ ⊢[PRAAx] commuting (sections T d) d m x := by
  unfold commuting
  ipra_enter [_hi,_hj] with [hd] using [subst_readAt]
  rw [sections_at,sections_at]
  exact section_commutes _ _ hd

theorem step_section (T : PTm 2) (i : PTm n) (hd : Γ ⊢[PRAAx] le one (readAt d x)) :
    Γ ⊢[PRAAx] rationalEq
      (inst2 (scaledDet scalarOne (sections T d) d scalarOne) i x) (inst2 T i x) := by
  rw [scaledDet_at,inst2_detBody,sections_at,
    show inst2 scalarOne i x = scalarOne from subst_scalarOne _,
    show readAt scalarOne x = scalarOne from subst_scalarOne _]
  ipra_rw [one_squared,scalar_one_power,multiply_one_left] using
    [subst_rationalEq,subst_multiply,subst_power]
  exact rationalEq_trans (rationalEq_recode _) (determinant_section _ hd)

theorem regular_sections (hd : Γ ⊢[PRAAx] le one (readAt d x))
    (h : Γ ⊢[PRAAx] regular T m x) :
    Γ ⊢[PRAAx] regular (scaledDet scalarOne (sections T d) d scalarOne) m x := by
  unfold regular
  ipra_enter [hi] with [hd] using [subst_readAt]
  exact nonzero_of_rationalEq (h.allOpen.wk.impE hi) (step_section T _ hd)

theorem regular_ones (m x : PTm n) : Γ ⊢[PRAAx] regular scalarOne m x := by
  unfold regular
  ipra_enter [_hi]
  simp only [inst2,subst_scalarOne]
  exact (value_one two prime_two).andE₁

theorem triangle_ones (m x : PTm n) : Γ ⊢[PRAAx] triangleRegular scalarOne m x := by
  unfold triangleRegular
  ipra_enter [_hi,_hj]
  simp only [inst3,subst_scalarOne]
  exact (value_one two prime_two).andE₁

theorem product_sections (T : PTm 2) (m : PTm n) (hd : Γ ⊢[PRAAx] le one (readAt d x)) :
    Γ ⊢[PRAAx] rationalEq (ratProd (detBody (sections T d) d) m x) (ratProd T m x) := by
  apply ratProd_congr_bounded
  ipra_enter [_hi] with [hd] using [subst_readAt]
  rw [inst2_detBody,sections_at]
  exact determinant_section _ hd

theorem scalar_sections (z m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply z (triProd scalarOne zero m x)) z :=
  rationalEq_trans (rationalEq_of_eq ((multiply_congr (.eqRefl _) (triProd_ones _ _ _)).eqTrans
    (multiply_one_right z))) (rationalEq_recode z)

theorem amount_sections (T : PTm 2) (Z : PTm 1) (m : PTm n) (hd : Γ ⊢[PRAAx] le one (readAt d x)) :
    Γ ⊢[PRAAx] levelAmount (sections T d) scalarOne d scalarOne Z m x ≐
      multiply (power (readAt Z x) (readAt d x)) (ratProd T m x) := by
  unfold levelAmount
  rw [show readAt scalarOne x = scalarOne from subst_scalarOne _]
  refine multiply_rationalEq_congr (rationalEq_of_eq (power_rationalEq_congr _ ?_))
    (product_sections T m hd)
  ipra_rw [scalar_one_power,multiply_one_right] using [subst_rationalEq,subst_multiply]
  exact rationalEq_trans (rationalEq_recode _) (scalar_sections _ _ _)

#print axioms commuting_sections
#print axioms step_section
#print axioms regular_sections
#print axioms regular_ones
#print axioms triangle_ones
#print axioms product_sections
#print axioms scalar_sections
#print axioms amount_sections

end LeanProofs.IPRA.Analysis.RationalCommutingDeterminants
