import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerIntertwiner

/-! # A companion certificate for a scaled polynomial projector

Check the polynomial identity P² = cP on one Horner companion.
It then holds on every square matrix annihilated by the same
monic polynomial, with no cyclicity or separability assumption. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalCharacteristicVariation (monicAnnihilator subst_monicAnnihilator)
open RationalColumnList (axis subst_axis sameOnAxes)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {A B X m d y c e z : PTm n}

def scaledProjector (c A m : PTm n) :=
  matEq (matMul A A m m m) (scaleMat c A m m) m m

ipra_subst scaledProjector [subst_matEq,subst_matMul,subst_scaleMat]

theorem scaledProjector.on_map (h : Γ ⊢[PRAAx] scaledProjector c B d)
    (g : Γ ⊢[PRAAx] matEq (matMul A X m m d) (matMul X B m d d) m d) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A A m m m) X m m d)
      (matMul (scaleMat c A m m) X m m d) m d := by
  unfold scaledProjector at h
  have step : Γ ⊢[PRAAx] matEq (matMul (matMul A A m m m) X m m d)
      (matMul X (scaleMat c B d d) m d d) m d := by
    ipra_mat_mul [g,h]
  exact ipra_chain matEq_trans with matEq_symm [step,scaleMat_mul_left _ _ _ _ _ _,
    ← scaleMat_congr_matEq (rationalEq_refl c) g,← scaleMat_mul_right _ _ _ _ _ _]

theorem scaledProjector.on_vector (v : PTm n)
    (h : Γ ⊢[PRAAx] scaledProjector c B d)
    (g : Γ ⊢[PRAAx] matEq (matMul A X m m d) (matMul X B m d d) m d)
    (u : Γ ⊢[PRAAx] matEq (matMul X (axis d zero) m d one) v m one) :
    Γ ⊢[PRAAx] matEq (matMul (matMul A A m m m) v m m one)
      (matMul (scaleMat c A m m) v m m one) m one := by
  have l (T : PTm n) := matEq_trans (matMul_congr_right T m m one (matEq_symm u))
    (matEq_symm (matMul_assoc T X (axis d zero) m m d one))
  exact matEq_trans (l _) (matEq_trans (matMul_congr_left (axis d zero) m d one
    (scaledProjector.on_map h g)) (matEq_symm (l _)))

theorem scaledProjector.of_companion (hd : Γ ⊢[PRAAx] le one d)
    (kill : Γ ⊢[PRAAx] monicAnnihilator F A m d y)
    (h : Γ ⊢[PRAAx] scaledProjector c (scalarHorner G (hornerCompanion F d y) d e z (succ e)) d) :
    Γ ⊢[PRAAx] scaledProjector c (scalarHorner G A m e z (succ e)) m := by
  apply sameOnAxes.equal
  unfold sameOnAxes
  ipra_enter [_j] with [hd,kill,h] using [subst_monicAnnihilator,subst_scaledProjector,
    subst_matEq,subst_matMul,subst_axis,subst_scaleMat,subst_scalarHorner,subst_hornerCompanion]
  ipra_scope j _ Δ shifting [m,e,z]
  let v := axis m' j
  have g := scalarHorner_intertwines G z' (le_refl (succ e')) (prefixMap_intertwines v kill)
  exact scaledProjector.on_vector v h g (prefixMap_first v hd kill)

#print axioms scaledProjector.on_map
#print axioms scaledProjector.on_vector
#print axioms scaledProjector.of_companion

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
