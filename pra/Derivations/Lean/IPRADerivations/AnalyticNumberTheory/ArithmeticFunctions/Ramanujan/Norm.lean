import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Transform
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusInversion

/-! # Exact arithmetic norm of the Ramanujan sum

The zero frequency equals φ(P). Summing the squares over
one complete period gives P·φ(P), by the elementary divisor
transform and the idempotence of the coprime residue mask. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra exports
open LeanProofs.IPRA.Foundations.SignedGram (square square_at norm_scale norm_congr)
open CoprimeMask (coefficient positiveMobius negativeMobius)
open MobiusInversion (QP QN inst2_QP inst2_QN phi_mobius)
open Totient (phi totBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P : PTm n}

theorem amount_zero (F : PTm n) : Γ ⊢[PRAAx] amount F zero ≐ F := by
  unfold amount
  ipra_cases (zero_or_succ F) as [z,pos]
  · exact (mul_eq_zero_of_left z).eqTrans z.eqSymm
  have e := dvd_of_eq' pos (w := zero) (mul_zero _).eqSymm
  exact (congrMul (.eqRefl _) (eqb_of_eq e)).eqTrans (Common.mul_one_right _)

theorem at_zero (side : Bool) (P : PTm n) :
    Γ ⊢[PRAAx] part side P zero ≐ ap2 (sumF (if side then QP else QN)) (succ P) P := by
  unfold part
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hd]
  refine (part_at _ _ _ _).eqTrans ((congrMul (.eqRefl _) (amount_zero _)).eqTrans ?_)
  cases side
  · simp only [Bool.false_eq_true,if_false,inst2_QN]
    simp [coefficient,mobius,negativeMobius,inst2]
    exact .eqRefl _
  · simp only [if_true,inst2_QP]
    simp [coefficient,mobius,positiveMobius,inst2]
    exact .eqRefl _

theorem signed_zero (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] ZT.eq (signed P zero) (ZT.ofNat (phi P)) := by
  unfold ZT.eq signed ZT.ofNat
  refine (add_zero _).eqTrans ((at_zero true _).eqTrans ?_)
  exact (phi_mobius (Common.pos_of_one_le hp)).eqTrans (congrAdd (.eqRefl _) (at_zero false _).eqSymm)

theorem squares_at (P i : PTm n) :
    (square samples).val i P = ZT.sq (signed P i) := by
  rw [square_at,samples_at]

theorem sum_squares (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] ZT.eq ((square samples).sum P P) (ZT.ofNat (P * phi P)) := by
  let z := pairT (succ P) P
  have dual : Γ ⊢[PRAAx] ZT.eq ((square (rows true)).sum P z) ((square samples).sum P P) := by
    refine norm_congr _ _ ?_
    ipra_enter [_hi] using [z]
    exact dual_value _ _
  have ordinary : Γ ⊢[PRAAx] ZT.eq ((square (rows false)).sum P z) ((square (ZB.ofNat totBody)).sum P P) := by
    refine norm_congr _ _ ?_
    ipra_enter [_hi] with [hp] using [z]
    exact ordinary_value _ hp
  have scale : Γ ⊢[PRAAx] ZT.eq ((square (rows true)).sum P z)
      (ZT.ofNat P * (square (rows false)).sum P z) :=
    norm_scale (fun s => oB (matrix true s)) (fun s => oB (matrix false s))
      (fun l r => paired_folds l r (Common.pos_of_one_le hp))
  apply ZT.derive
  rw [← ZT.toZ_eq dual,ZT.toZ_eq scale,ZT.toZ_mul,ZT.toZ_eq ordinary,ZT.toZ_eq (mask_norm P)]
  simp only [ZT.toZ_ofNat,Q.mk_mul,map_mul]

#print axioms signed_zero
#print axioms sum_squares

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
