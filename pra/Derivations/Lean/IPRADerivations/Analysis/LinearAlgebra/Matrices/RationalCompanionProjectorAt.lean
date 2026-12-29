import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorTransfer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerIntertwinerAt
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralCompanion

/-! # A polynomial projector modulo a prime power

The identity on the companion is exact. A congruence suffices on
the target. The Horner map sends the first axis to an arbitrary
target axis, even when the annihilator has repeated roots. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalColumnList (axis subst_axis axis_integral sameOnAxesAt)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalMatrixValuation (modAt subst_modAt)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {p k c A m d y e z : PTm n}

theorem scaledProjector.of_companionAt (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hg : Γ ⊢[PRAAx] coefficientsIntegral G p e z)
    (kill : Γ ⊢[PRAAx] monicAnnihilatorAt F p k A m d y)
    (h : Γ ⊢[PRAAx] scaledProjector (natCode c)
      (scalarHorner G (hornerCompanion F d y) d e z (succ e)) d) :
    let R := scalarHorner G A m e z (succ e)
    Γ ⊢[PRAAx] modAt p k (matMul R R m m m) (scaleMat (natCode c) R m m) m m := by
  dsimp only
  have ic := hornerCompanion_integral hp hf
  apply sameOnAxesAt.equal hp
  unfold sameOnAxesAt
  ipra_enter [_hj] with [hp,hd,ia,ic,hg,kill,h] using [subst_prime,subst_integralRect,
    subst_coefficientsIntegral,subst_monicAnnihilatorAt,subst_scaledProjector,subst_hornerCompanion,
    subst_modAt,subst_matMul,subst_scaleMat,subst_natCode,subst_scalarHorner,subst_axis]
  ipra_scope j _ _ shifting [m,d,e]
  let v := axis m' j
  have g := scalarHorner_intertwinesAt G hp ia ic hg (le_refl (succ e'))
    (prefixMap_intertwinesAt v hp (axis_integral m' j hp) kill)
  exact scaledProjector.on_vectorAt hp (scalarHorner_integral _ _ hp ia hg)
    (scalarHorner_integral _ _ hp ic hg) (axis_integral d' zero hp) h g (prefixMap_firstAt v hd kill)

#print axioms scaledProjector.of_companionAt

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
