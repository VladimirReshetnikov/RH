import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanTrace
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusInversion

/-! The computed cyclotomic trace of the identity equals the totient
degree. This is a check on the size of the complete unit-labelled
trace using the same signed Möbius contributions. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanDegree

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.MobiusInversion (QP QN inst2_QP inst2_QN phi_mobius)
open LeanProofs.IPRA.AnalyticNumberTheory.Mobius (muP muN)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_add subst_naturalPoint)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianReciprocalHorner (qadd_commutative)
open TerminalVacuumRamanujanTrace (mobius contribution part part_at)
open TerminalVacuumRamanujanCycle (amount)
open JacobiCoprimeMobius (coefficient positiveMobius negativeMobius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_amount (F : PTm n) : Γ ⊢[PRAAx] amount F zero ≐ F :=
  (congrMul (.eqRefl F) (eqb_of_eq (rem_zero F))).eqTrans (Common.mul_one_right F)

private def divisorBody (side : Bool) : PTm 2 := if side then QP else QN

private theorem divisor_at (side : Bool) (P d : PTm n) :
    Γ ⊢[PRAAx] inst2 (divisorBody side) d P ≐ coefficient (mobius side) P d*quo P d := by
  cases side
  · rw [show divisorBody false = QN from rfl,inst2_QN]
    simpa [coefficient,mobius,negativeMobius,inst2]
      using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx)
        (((LeanProofs.IPRA.Signum.sg d*eqb (rem P d) zero)*muN (succ P) d)*quo P d))
  · rw [show divisorBody true = QP from rfl,inst2_QP]
    simpa [coefficient,mobius,positiveMobius,inst2]
      using (Prf.eqRefl (Γ := Γ) (Ax := PRAAx)
        (((LeanProofs.IPRA.Signum.sg d*eqb (rem P d) zero)*muP (succ P) d)*quo P d))

private theorem part_zero_read (side : Bool) (P : PTm n) :
    Γ ⊢[PRAAx] part side P zero ≐ ap2 (sumF (divisorBody side)) (succ P) P := by
  unfold part
  apply sum_congr_bounded
  ipra_enter [_hi] using [PTm.subst_zero]
  let S (v : PTm n) := Syn.shift v
  let d : PTm (n+1) := var 0
  exact (part_at side (S P) zero d).eqTrans
    ((congrMul (.eqRefl _) (zero_amount (quo (S P) d))).eqTrans (divisor_at side (S P) d).eqSymm)

/-- The arithmetic trace at exponent zero is the degree of the given
cyclotomic conductor. -/
theorem trace_identity (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] part true P zero ≐ phi P+part false P zero := by
  have pos := Common.pos_of_one_le hP
  exact (part_zero_read true P).eqTrans ((phi_mobius pos).eqTrans
    (congrAdd (.eqRefl (phi P)) (part_zero_read false P).eqSymm))

/-- The actual Gaussian rational code for the trace of the identity
reads as the natural point at that degree. -/
theorem point_identity (P : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] qsub (naturalPoint (part true P zero)) (naturalPoint (part false P zero)) ≐ naturalPoint (phi P) := by
  let M := phi P
  let N := part false P zero
  have value : Γ ⊢[PRAAx] naturalPoint (part true P zero) ≐ naturalPoint (M+N) := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [trace_identity P hP] using [subst_naturalPoint,M,N]
  refine (qsub_congr ((value.eqTrans (natural_point_add M N).eqSymm).eqTrans
    (qadd_commutative _ _)) (.eqRefl _)).eqTrans ?_
  exact qadd_sub_cancel (naturalPoint N) (naturalPoint M) (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))

#print axioms trace_identity
#print axioms point_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanDegree
