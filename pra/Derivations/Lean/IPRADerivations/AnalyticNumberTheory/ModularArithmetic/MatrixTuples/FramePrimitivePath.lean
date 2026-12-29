import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FramePrimitiveShift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameLiftedObstruction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedReductionSum

/-! # A primitive linear combination on a positive raising path

It suffices to identify the reduced action with rW + sI and to
know that at least one of r and s survives reduction. W is a lifted
path followed by its closing map. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p Q m i k x r s B C R Y : PTm n} {U : PTm 2}

def linearMatrix (Q m r s W : PTm n) :=
  add Q m m (mul Q m m m (scalarMatrix Q m r) W) (scalarMatrix Q m s)

ipra_subst linearMatrix [subst_add,subst_mul,subst_scalarMatrix]

theorem changeBase_linearMatrix (m r s W : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q) :
    Γ ⊢[PRAAx] changeBase Q p m m (linearMatrix Q m r s W) ≐
      linearMatrix p m r s (changeBase Q p m m W) := by
  have l := le_trans Common.one_le_two hp
  have q := le_trans Common.one_le_two hQ
  exact ipra_chain [changeBase_add _ _ _ _ l q div,
    add_eq _ _ _ ((changeBase_mul _ _ _ _ _ l q div).eqTrans
      (mul_eq _ _ _ _ (changeBase_scalarMatrix _ _ hp hQ div) (.eqRefl _)))
      (changeBase_scalarMatrix _ _ hp hQ div)]

def primitivePath (U : PTm 2) (Q p m i x k B C R r s Y : PTm n) :=
  let Δ := lineScale Q m i p
  let W := mul Q m m m (liftedPath U Q p m i x k) B
  formSteps U p m i x k ⋏ mul Q m m m Δ B ≐ mul Q m m m C Δ ⋏
    mul Q m m m B R ≐ unit Q m ⋏ (le one (rem r p) ⋎ le one (rem s p)) ⋏
    changeBase Q p m m Y ≐ linearMatrix p m r s (changeBase Q p m m W)

ipra_subst primitivePath [subst_formSteps,subst_mul,subst_lineScale,subst_unit,rem,
  subst_changeBase,subst_linearMatrix,subst_liftedPath]

theorem primitivePath_nonzero (j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le two m)
    (hi : Γ ⊢[PRAAx] lt i m) (hQ : Γ ⊢[PRAAx] le two Q) (div : Γ ⊢[PRAAx] dvd p Q)
    (path : Γ ⊢[PRAAx] primitivePath U Q p m i x k B C R r s Y) :
    Γ ⊢[PRAAx] neg (matrixPower p m (changeBase Q p m m Y) j ≐ zero) := by
  ipra_obtain ⟨steps,square,inv,prim,eq⟩ := path
  have l := le_trans Common.one_le_two hp.andE₁
  have q := le_trans Common.one_le_two hQ
  have red := raisingSteps_reduce hp.andE₁ hi q div (formSteps_lift hp.andE₁ hQ div steps)
  have w := (changeBase_mul m m m (liftedPath U Q p m i x k) B l q div).eqTrans
    (mul_eq _ _ _ _ red.andE₂ (.eqRefl _))
  ipra_rw [eq,w] using [subst_matrixPower,subst_linearMatrix]
  exact raisedWord_primitive_shift_ne_zero j hp hm hi red.andE₁
    (lineScale_preserves hp.andE₁ hi hQ div square) (changeBase_right_inverse hp.andE₁ hQ div inv) prim

#print axioms changeBase_linearMatrix
#print axioms primitivePath_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
