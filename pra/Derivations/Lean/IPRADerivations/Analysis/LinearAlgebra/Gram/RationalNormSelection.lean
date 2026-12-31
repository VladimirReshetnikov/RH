import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotLift
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeFactorRows

/-! # Selecting a residue component of a conjugate norm pair

If PQ = QP = kI, then every row KQ kills P at primes dividing k.
Multiplication by Q preserves the eigenvalue of any regular selector D.
This lets us read the same slot on all these rows without choosing a root. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.Algebra.QuadraticPrimitive (inverse)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockRank (regular_comm)
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegerNormalization (normalize normalize_unit_denominator)
open RationalLocalModuleLength (peDivRect peDivRect_congr_matEq peDivRect_matMul_left)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (actsLeft modAt transAt eqAt read_product)
open RationalNormRows (conjugatePair conjugate_scale factor_kills projector_pair
  projector_rows projector_sum)
open RationalStarAlgebraTraceForm (inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normSelection (D Q h s : PTm n) := matMul D (scaleMat s Q h h) h h h

ipra_subst normSelection [subst_matMul,subst_scaleMat]

variable {p E a C h k P Q D K L t : PTm n} {v u err : ZT n}
  (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p k)
  (b : Γ ⊢[PRAAx] traceBasis E a C h)
  (pq : Γ ⊢[PRAAx] RationalNormRows.pair P Q h k)
  (cg : Γ ⊢[PRAAx] conjugatePair E a C h P Q)
  (tr : Γ ⊢[PRAAx] matEq (matAdd P Q h h) (scaleMat (normalize v one) (identityMat h) h h) h h)
  (inv : Γ ⊢[PRAAx] inverse v k u err)
  (rd : Γ ⊢[PRAAx] inRegAlg E a h D) (idp : Γ ⊢[PRAAx] integralRect p D h h)

include hp div b cg tr inv rd idp

include pq in
theorem norm_selection (dd : Γ ⊢[PRAAx] modAt p one (matMul D D h h h) D h h) :
    Γ ⊢[PRAAx] slotProjector p E a C (normSelection D Q h (normalize u one)) h := by
  have pair := projector_pair hp div pq cg tr inv
  dsimp only at pair
  ipra_rcases pair as ⟨_,iq,scaled,_,_,proj,_,orth⟩
  exact slot_product hp b rd idp dd (slot_of_conjugates hp b scaled iq proj orth)

theorem norm_selection_on (il : Γ ⊢[PRAAx] integralRect p L one h)
    (kill : Γ ⊢[PRAAx] peDivRect p one (matMul L P one h h) one h)
    (act : Γ ⊢[PRAAx] actsLeft p one D L h one t) :
    Γ ⊢[PRAAx] slotOn p E C (normSelection D Q h (normalize u one)) h L t := by
  have rows := projector_rows hp (normalize_unit_denominator u) il
    (projector_sum hp div tr inv) kill
  exact slot_product_rows hp b rd idp (conjugate_scale _ cg) rows.andE₁ rows.andE₂ act

include pq in
theorem norm_selection_on_factor (ik : Γ ⊢[PRAAx] integralRect p K one h)
    (act : Γ ⊢[PRAAx] actsLeft p one D K h one t) :
    Γ ⊢[PRAAx] slotOn p E C (normSelection D Q h (normalize u one)) h (matMul K Q one h h) t := by
  have iq := integral_of_integer hp pq.andE₂.andE₁
  have off := factor_kills hp div pq.andE₂.andE₂.andE₂
  refine norm_selection_on hp div b cg tr inv rd idp (integralRect_matMul _ _ _ _ _ _ hp ik iq)
    (peDivRect_congr_matEq hp (matMul_assoc K Q P one h h h) (peDivRect_matMul_left hp ik off)) ?_
  have comm := regular_comm b.andE₂.andE₁.andE₁ cg.andE₂.andE₁ rd
  exact transAt hp (eqAt hp (matEq_trans (matMul_assoc K Q D one h h h)
    (matMul_congr_right K one h h comm))) (read_product hp act iq)

#print axioms subst_normSelection
#print axioms norm_selection
#print axioms norm_selection_on
#print axioms norm_selection_on_factor

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
