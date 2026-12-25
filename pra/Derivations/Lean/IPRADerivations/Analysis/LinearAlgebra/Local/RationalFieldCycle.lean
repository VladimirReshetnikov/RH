import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldPeriod
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegerOrbit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalExactOrder

/-! # An integral regular action with no intermediate fixed spaces

Keep the period and all the difference determinants in one formula.
This makes the bounds available when a block index is introduced
later in the derivation. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalBlockAlgebraDeterminant (isRatField subst_isRatField)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N E a U d j : PTm n}

def freePowers (U d N : PTm n) :=
  let h := Syn.shift d
  Fm.all (le one (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
    nonzero (determinant (matSub (power (Syn.shift U) h (var 0)) (identityMat h) h h) h))

def integralCycle (E a U d N : PTm n) :=
  inRegAlg E a d U ⋏ integerRect U d d ⋏
    matEq (power U d N) (identityMat d) d d ⋏ freePowers U d N

ipra_subst freePowers [subst_nonzero,subst_determinant,subst_matSub,subst_power,
  subst_identityMat,Syn.subst_shift,Syn.shift_subst]
ipra_subst integralCycle [subst_inRegAlg,subst_integerRect,subst_matEq,subst_power,
  subst_identityMat,subst_freePowers]

theorem freePowers_at (free : Γ ⊢[PRAAx] freePowers U d N)
    (hj : Γ ⊢[PRAAx] le one j) (ltj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] nonzero (determinant (matSub (power U d j) (identityMat d) d d) d) := by
  ipra_elim free at j with [hj,ltj] using [freePowers,subst_nonzero,subst_determinant,
    subst_matSub,subst_power,subst_identityMat]

theorem cycle_of_field (fld : Γ ⊢[PRAAx] isRatField E a d)
    (reg : Γ ⊢[PRAAx] inRegAlg E a d U) (it : Γ ⊢[PRAAx] integerRect U d d)
    (ord : Γ ⊢[PRAAx] exactOrder U d N) :
    Γ ⊢[PRAAx] integralCycle E a U d N := by
  have per := (exactOrder_at N ord).iffMpr (dvd_refl N)
  refine .andI reg (.andI it (.andI per ?_))
  unfold freePowers
  ipra_enter [hj,ltj] with [fld,reg,ord] using [subst_isRatField,subst_inRegAlg,subst_exactOrder]
  exact field_nonfixed fld reg (exactOrder_at _ ord) hj ltj

#print axioms subst_freePowers
#print axioms subst_integralCycle
#print axioms freePowers_at
#print axioms cycle_of_field

end LeanProofs.IPRA.Analysis.RationalCyclicAction
