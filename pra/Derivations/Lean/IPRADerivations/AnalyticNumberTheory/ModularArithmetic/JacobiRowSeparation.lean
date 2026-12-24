import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowSelector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSplitRows
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveRowSelector

/-! # Separating a split place from the preceding places

The two integral multiplication matrices D and I − D add to the
identity. The new row kills D and every earlier unit row kills I − D.
Thus one witness works for every subset of the preceding rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integerRect integer_identity integer_add integer_neg)
open RationalLevelPrefix (nextRow)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalMatrixValuation (rowSelector subst_rowSelector rowSelector_integer rowSelector_regular
  actsLeft_selector actsLeft_id actsLeft_difference row_kills_factor)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg inRegAlg_id inRegAlg_sub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M u T m H i E e : PTm n}

def placeSelector (q h T m i : PTm n) :=
  rowSelector q T m (pw (primitiveSeed q) (h*i))

ipra_subst placeSelector [subst_rowSelector,pw,subst_primitiveSeed]

theorem selector_pair (q h i : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e m)
    (reg : Γ ⊢[PRAAx] inRegAlg E e m T) (ht : Γ ⊢[PRAAx] integerRect T m m) :
    let D := placeSelector q h T m i
    let F := matSub (identityMat m) D m m
    Γ ⊢[PRAAx] integerRect F m m ⋏ inRegAlg E e m F ⋏ integerRect D m m ⋏
      inRegAlg E e m D ⋏ matEq (matAdd F D m m) (identityMat m) m m := by
  have id := rowSelector_integer q (pw (primitiveSeed q) (h*i)) ht
  have rd := rowSelector_regular q (pw (primitiveSeed q) (h*i)) alg reg
  exact .andI (integer_add (integer_identity m) (integer_neg id))
    (.andI (inRegAlg_sub (inRegAlg_id _ _ _ alg) rd) (.andI id (.andI rd (matAdd_sub_cancel _ _ _ _))))

theorem selector_here (hq : Γ ⊢[PRAAx] prime q) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (hi : Γ ⊢[PRAAx] lt i M) (ui : Γ ⊢[PRAAx] gcd i M ≐ one) :
    Γ ⊢[PRAAx] peDivRect q one (matMul (nextRow H i m) (placeSelector q h T m i) one m m) one m := by
  have row := (split_at rows hi).andE₁.impE ui
  exact row_kills_factor hq row.andE₁
    (actsLeft_selector hq ht row.andE₁ row.andE₂ (selector_zero _ hq)) (rem_zero _)

theorem selector_before (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (rows : Γ ⊢[PRAAx] splitRows q h M T m H)
    (hi : Γ ⊢[PRAAx] lt i M) (hu : Γ ⊢[PRAAx] lt u i) (uu : Γ ⊢[PRAAx] gcd u M ≐ one) :
    Γ ⊢[PRAAx] peDivRect q one (matMul (nextRow H u m)
      (matSub (identityMat m) (placeSelector q h T m i) m m) one m m) one m := by
  have small := lt_of_le_of_lt (le_of_lt hu) hi
  have row := (split_at rows small).andE₁.impE uu
  exact actsLeft_difference hq (actsLeft_id _ _ _ _ hq) (actsLeft_selector hq ht row.andE₁
    row.andE₂ (selector_one hq hh level small hi (Common.ne_of_lt hu)))

#print axioms subst_placeSelector
#print axioms selector_pair
#print axioms selector_here
#print axioms selector_before

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
