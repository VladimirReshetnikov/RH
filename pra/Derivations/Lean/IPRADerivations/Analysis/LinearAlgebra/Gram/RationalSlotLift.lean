import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometryProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSlotProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyPair

/-! # Lift a prescribed matrix on a single residue component

The two regular parameters share a projector. Their isometries
multiply in the order used to factor A. A selected row therefore
reads A itself, including when I+A is singular at the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalLocalCayley (factored parameter sideInverse pivot scalar inverseScalar shiftInv
  regular_transform subst_parameter subst_sideInverse subst_pivot subst_scalar
  subst_inverseScalar subst_shiftInv)
open RationalLocalModuleLength (peDivRect subst_peDivRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_one)
open RationalMatrixTraceAndProjectors (metricAdjoint subst_metricAdjoint matSub_zero_right)
open RationalMatrixValuation (modAt eqAt transAt of_equal bound_of_divisible
  actsLeft subst_actsLeft intertwinesAt intertwines_mul fixesRows fixesRows_mul)
open RationalNaturalScaling (scale_zero)
open RationalSplitColumn (readRow)
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a C S h m A V L B D : PTm n}

def localIsometry (p E a C m h B : PTm n) :=
  isometry E a (basisTraceGram E C h) m h B ⋏ integralRect p B (m*h) (m*h)

def slotOn (p E C S h L t : PTm n) :=
  actsLeft p one S L h one t ⋏
    peDivRect p one (matMul L (metricAdjoint (basisTraceGram E C h) S h) one h h) one h

def slotLift (p E C S h A V m : PTm n) :=
  let u := pivot p A m
  let B := scalar u m
  let W := inverseScalar u m
  let I := identityMat m
  let H := inverseScalar two m
  let F := slotFactor p E C S h (parameter A B (shiftInv p u A m) m)
    (sideInverse A B V H m) (sideInverse A B W H m) m
  let G := slotFactor p E C S h (parameter B I (shiftInv p u I m) m)
    (sideInverse B I W H m) (sideInverse B I I H m) m
  matMul F G (m*h) (m*h) (m*h)

ipra_subst localIsometry [subst_isometry,subst_basisTraceGram,subst_integralRect]
ipra_subst slotOn [subst_actsLeft,subst_peDivRect,subst_matMul,subst_metricAdjoint,subst_basisTraceGram]
ipra_subst slotLift [subst_matMul,subst_slotFactor,subst_parameter,subst_sideInverse,subst_pivot,
  subst_scalar,subst_inverseScalar,subst_shiftInv,subst_identityMat]

theorem local_isometry_mul (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h)
    (l : Γ ⊢[PRAAx] localIsometry p E a C m h B) (r : Γ ⊢[PRAAx] localIsometry p E a C m h D) :
    Γ ⊢[PRAAx] localIsometry p E a C m h (matMul B D (m*h) (m*h) (m*h)) :=
  .andI (isometry_mul b.andE₂.andE₁.andE₁.andE₁ l.andE₁ r.andE₁)
    (integralRect_matMul _ _ _ _ _ _ hp l.andE₂ r.andE₂)

theorem lift_isometry (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (s : Γ ⊢[PRAAx] slotProjector p E a C S h)
    (f : Γ ⊢[PRAAx] factored p A V m) :
    Γ ⊢[PRAAx] localIsometry p E a C m h (slotLift p E C S h A V m) :=
  local_isometry_mul hp b (slot_isometry hp b s f.andE₁) (slot_isometry hp b s f.andE₂.andE₁)

theorem slot_adjoint_zero {t : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] slotOn p E C S h L t) :
    Γ ⊢[PRAAx] modAt p one (matMul L (metricAdjoint (basisTraceGram E C h) S h) one h h)
      (zeroMat one h) one h :=
  of_equal hp (matSub_zero_right _ _ _) (bound_of_divisible hp act.andE₂)

theorem lift_hit (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (s : Γ ⊢[PRAAx] slotProjector p E a C S h)
    (f : Γ ⊢[PRAAx] factored p A V m) (act : Γ ⊢[PRAAx] slotOn p E C S h L one) :
    Γ ⊢[PRAAx] intertwinesAt p one (readRow m h L) A (slotLift p E C S h A V m) m (m*h) := by
  have e := transAt hp act.andE₁ (eqAt hp (scaleMat_one _ _ _))
  have z := slot_adjoint_zero hp act
  have hit := intertwines_mul hp (regular_transform hp f.andE₁).andE₁
    (slot_isometry hp b s f.andE₂.andE₁).andE₂
    (slot_hit hp b s f.andE₁ e z) (slot_hit hp b s f.andE₂.andE₁ e z)
  exact transAt hp hit (eqAt hp (matMul_congr_left _ _ _ _ f.andE₂.andE₂))

theorem lift_miss (hp : Γ ⊢[PRAAx] prime p)
    (b : Γ ⊢[PRAAx] traceBasis E a C h) (s : Γ ⊢[PRAAx] slotProjector p E a C S h)
    (f : Γ ⊢[PRAAx] factored p A V m) (act : Γ ⊢[PRAAx] slotOn p E C S h L zero) :
    Γ ⊢[PRAAx] fixesRows p one (readRow m h L) m (slotLift p E C S h A V m) (m*h) := by
  have e := transAt hp act.andE₁ (eqAt hp (scale_zero _ _ _))
  have z := slot_adjoint_zero hp act
  exact fixesRows_mul hp (slot_isometry hp b s f.andE₂.andE₁).andE₂
    (slot_miss hp b s f.andE₁ e z) (slot_miss hp b s f.andE₂.andE₁ e z)

#print axioms subst_localIsometry
#print axioms subst_slotOn
#print axioms subst_slotLift
#print axioms local_isometry_mul
#print axioms lift_isometry
#print axioms slot_adjoint_zero
#print axioms lift_hit
#print axioms lift_miss

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
