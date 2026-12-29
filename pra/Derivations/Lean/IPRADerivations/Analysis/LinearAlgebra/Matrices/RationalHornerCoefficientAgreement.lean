import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerIntertwinerAt
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScalarCongruence

/-! # Finite precision in the coefficients of a matrix polynomial

Changing all coefficients by multiples of p^k changes every
partial Horner evaluation by a multiple of p^k when the argument
is integral at p. The two coefficient programs may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 20900

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (subst_matAdd)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt subst_modAt eqAt transAt addAt rightAt scalarMat_modAt)
open RationalPrimeDivisibility (agreesAt subst_agreesAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {p k A m d y z i : PTm n}

def coefficientsAgree (F G : PTm 2) (p k d y z : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift d)) ⟶ agreesAt (Syn.shift p) (Syn.shift k)
    (inst2 F (var 0) (Syn.shift y)) (inst2 G (var 0) (Syn.shift z)))

ipra_subst coefficientsAgree [Syn.shift_subst,Syn.subst_shift,subst_agreesAt,subst_inst2]

theorem coefficientsAgree.atIndex (h : Γ ⊢[PRAAx] coefficientsAgree F G p k d y z)
    (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] agreesAt p k (inst2 F i y) (inst2 G i z) := by
  ipra_elim h at i with [Order.lt_succ_of_le hi] using [coefficientsAgree,subst_agreesAt,subst_inst2]

theorem coefficientsAgree.horner (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (h : Γ ⊢[PRAAx] coefficientsAgree F G p k d y z) (hi : Γ ⊢[PRAAx] le i (succ d)) :
    Γ ⊢[PRAAx] modAt p k (scalarHorner F A m d y i) (scalarHorner G A m d z i) m m := by
  ipra_binduct_upto i using [subst_modAt,subst_scalarHorner]
  · apply eqAt hp
    ipra_mat_expr [scalarHorner_zero F A m d y,scalarHorner_zero G A m d z]
  ipra_step [ih,hj] with [hp,ha,h,hi] using [subst_prime,subst_integralRect,
    subst_coefficientsAgree,subst_modAt,subst_scalarHorner]
  ipra_scope j _ _ shifting [A,m,y,z]
  have hd := Order.le_of_lt_succ (lt_of_lt_of_le hj hi)
  ipra_rw [scalarHorner_succ F A' m' y' hd,scalarHorner_succ G A' m' z' hd]
    using [subst_modAt,subst_matAdd]
  exact addAt hp (scalarMat_modAt m' hp (coefficientsAgree.atIndex h hd)) (rightAt hp ih ha)

theorem monicAnnihilatorAt.of_agreement (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (leading : Γ ⊢[PRAAx] inst2 F zero y ≐ RationalGaussianEmbedding.scalarOne)
    (h : Γ ⊢[PRAAx] coefficientsAgree F G p k d y z)
    (kill : Γ ⊢[PRAAx] RationalCharacteristicVariation.monicAnnihilator G A m d z) :
    Γ ⊢[PRAAx] monicAnnihilatorAt F p k A m d y :=
  .andI leading (transAt hp (coefficientsAgree.horner hp ha h (le_refl _)) (eqAt hp kill.andE₂))

#print axioms coefficientsAgree.atIndex
#print axioms coefficientsAgree.horner
#print axioms monicAnnihilatorAt.of_agreement

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
