import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimePerturbation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScalarInterpolation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FactorialPowerSelector
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.FactorialAvoidance

/-! # Clearing small primes from the complementary determinant factor

For |det L| = t u with t and u positive and coprime, use the matrix
L + t^(C!) (I − L). The square perturbation preserves the factor t
when t ≥ 2. At t = 1 the matrix is the identity. At each prime up to C
outside t, the identity residue guarantees a unit determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalScalarInterpolation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_one)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good good_of_split)
open FactorialAvoidance (avoids clean)
open FactorialPowerSelector (selector subst_selector square_dvd prime_mod)
open Products (fact)
open RationalAbsoluteProduct (abs_congr)
open RationalBlockTriangular (matAdd_congr_matEq matAdd_comm)
open RationalBorderScale (border border_abs)
open RationalCoprimeResidue (coprime_scalar)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalDeterminantTransfer (absolute_weight)
open RationalDivision (rationalEq_symm rationalEq_trans rationalEq_of_eq)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight subst_weight)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans matEq_refl determinant_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalOrthogonalBasis (natCode_inj)
open RationalSignedInteger (natCode_congr)
open RationalSquarePerturbation (retain)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L B m t C : PTm n}

theorem at_one (L m : PTm n) {a : PTm n} (e : Γ ⊢[PRAAx] a ≐ one) :
    Γ ⊢[PRAAx] matEq (blend L m a) (border one m) m m := by
  have unscaled := matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr e))
    (matEq_refl (difference L m) m m)) (scaleMat_one _ _ _)
  exact ipra_chain matEq_trans [
    matAdd_congr_matEq (matEq_refl L m m) unscaled, matAdd_comm _ _ m m,
    matAdd_sub_cancel (border one m) L m m]

theorem selected_one (ib : Γ ⊢[PRAAx] integerMatrix B m)
    (eq : Γ ⊢[PRAAx] matEq B (blend L m (selector t C)) m m)
    (ht : Γ ⊢[PRAAx] t ≐ one) : Γ ⊢[PRAAx] weight B m ≐ one := by
  have e := (congrAp2 powF (.eqRefl (fact C)) ht).eqTrans (Order.pw_one_base _)
  have id := matEq_trans eq (at_one L m e)
  have abs := abs_congr (determinant_congr_matEq _ _ m id)
  exact (natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight ib))
    (rationalEq_trans abs (border_abs one m)))).eqTrans (Order.pw_one_base m)

theorem selected_factor (il : Γ ⊢[PRAAx] integerMatrix L m) (ib : Γ ⊢[PRAAx] integerMatrix B m)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (g : Γ ⊢[PRAAx] good t (weight L m))
    (eq : Γ ⊢[PRAAx] matEq B (blend L m (selector t C)) m m) :
    Γ ⊢[PRAAx] good t (weight B m) := by
  ipra_rcases lt_or_le one t as big | small with [il,ib,hm,hC,g,eq]
  · have shift := matEq_trans eq (multiple L m (square_dvd t hC))
    exact retain il ib (integer_scale _ (integer_difference il)) hm big g.andE₂.andE₁
      g.andE₂.andE₂.andE₁ g.andE₂.andE₂.andE₂ shift
  have h := le_antisymm small g.andE₁
  have unit := (selected_one ib eq h).eqTrans (h.eqSymm.eqTrans (Common.mul_one_right t).eqSymm)
  exact good_of_split g.andE₁ (le_refl one) unit (coprime_one t)

theorem selected_avoids (il : Γ ⊢[PRAAx] integerMatrix L m) (ib : Γ ⊢[PRAAx] integerMatrix B m)
    (eq : Γ ⊢[PRAAx] matEq B (blend L m (selector t C)) m m) :
    Γ ⊢[PRAAx] avoids t (weight B m) C := by
  unfold avoids
  ipra_enter [hp,small,miss] with [il,ib,eq] using
    [subst_integerMatrix,subst_matEq,subst_blend,subst_selector,subst_weight]
  have unit := prime_mod hp small miss
  have id := matEq_trans eq (residue _ _ hp unit)
  exact coprime_scalar (le_trans Common.one_le_two hp.andE₁) ib
    (integer_scale _ (integer_difference il)) (coprime_one _) id

theorem selected (il : Γ ⊢[PRAAx] integerMatrix L m) (ib : Γ ⊢[PRAAx] integerMatrix B m)
    (hm : Γ ⊢[PRAAx] le one m) (hC : Γ ⊢[PRAAx] le two C)
    (g : Γ ⊢[PRAAx] good t (weight L m))
    (eq : Γ ⊢[PRAAx] matEq B (blend L m (selector t C)) m m) :
    Γ ⊢[PRAAx] good t (weight B m) ⋏ gcd (quo (weight B m) t) (fact C) ≐ one := by
  have h := selected_factor il ib hm hC g eq
  exact .andI h (clean h (selected_avoids il ib eq))

#print axioms at_one
#print axioms selected_one
#print axioms selected_factor
#print axioms selected_avoids
#print axioms selected

end LeanProofs.IPRA.Analysis.RationalScalarInterpolation
