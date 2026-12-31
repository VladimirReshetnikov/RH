import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKroneckerAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiSelectorProjection

/-! # Projectors for the unit rows of a split cyclic action

The complementary place selector fixes its own unit row and kills
the others modulo p. This action persists after tensoring each row
with an arbitrary p-integral row of the final factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open ReducedResidues (label subst_label below label_unit label_delta)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (copies subst_copies)
open RationalDoubleCoset (selected_copies)
open RationalIntegralBlocks (integerRect)
open RationalKroneckerProduct (matKron)
open RationalLevelPrefix (nextRow)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt eqAt actsLeft actsLeft_congr actsLeft_id actsLeft_kron_row)
open RationalResidueProjector (complement subst_complement)
open RationalStarAlgebraTraceForm (isRatAlg inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h M T m H X E a r K i j : PTm n}

def slotSelector (p h M T m r i : PTm n) :=
  copies (complement (placeSelector p h T m (label M i)) m) m r

ipra_subst slotSelector [subst_copies,subst_complement,subst_placeSelector,subst_label]

theorem slot_selector (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred p ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (it : Γ ⊢[PRAAx] integerRect T m m) (ix : Γ ⊢[PRAAx] integralRect p X m one)
    (rows : Γ ⊢[PRAAx] splitRows p h M T m H) (norm : Γ ⊢[PRAAx] normalized p M H X m)
    (alg : Γ ⊢[PRAAx] isRatAlg E a (m*r))
    (rt : Γ ⊢[PRAAx] inRegAlg E a (m*r) (copies T m r))
    (hi : Γ ⊢[PRAAx] lt i m) :
    let D := slotSelector p h M T m r i
    Γ ⊢[PRAAx] inRegAlg E a (m*r) D ⋏ integralRect p D (m*r) (m*r) ⋏
      modAt p one (matMul D D (m*r) (m*r) (m*r)) D (m*r) (m*r) := by
  have inv := row_inverse hp hh level size it ix rows norm
  have pr := selector_projects hp hh level (below M i (lt_of_lt_of_le hi size)) it rows
    inv.andE₁ (eqAt hp inv.andE₂)
  exact selected_copies (v := pw (primitiveSeed p) (h * label M i)) hp alg rt it pr

theorem slot_selector_action (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred p ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (it : Γ ⊢[PRAAx] integerRect T m m) (rows : Γ ⊢[PRAAx] splitRows p h M T m H)
    (ik : Γ ⊢[PRAAx] integralRect p K one r)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] actsLeft p one (slotSelector p h M T m r i)
      (matKron (nextRow H (label M j) m) K one m one r) (m*r) one (eqb i j) := by
  have pi := lt_of_lt_of_le hi size
  have pj := lt_of_lt_of_le hj size
  have hjM := below M j pj
  have data := (split_at rows hjM).andE₁.impE (label_unit pj)
  have act := selector_complement hp hh level hjM (below M i pi) it data.andE₁ data.andE₂
  have tens := actsLeft_kron_row hp data.andE₁ ik (integralRect_identityMat p r hp) act
    (actsLeft_id one K r one hp)
  exact actsLeft_congr hp (matEq_refl _ _ _)
    ((Common.mul_one_right _).eqTrans ((label_delta pj pi).eqTrans (eqb_comm j i))) tens

#print axioms subst_slotSelector
#print axioms slot_selector
#print axioms slot_selector_action

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
