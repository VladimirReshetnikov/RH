import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaNativePrefixRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletPayment

/-! Apply Abel summation to the native character of the inducing
conductor times the prime. The conductor loss is absorbed at the
original cubic cutoff without increasing the width exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletCofinal

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (bounded distanceBounded)
open GeneratedExponentTables (count subst_count)
open RetainedCharacterDyadicRadius (phaseClock)
open TwistThetaNativePrefixRadius (cap subst_cap interval_bound)
open TwistThetaNativeProgression (body data subst_data)
open TwistThetaOrdinaryDirichletCofinal (intervalCost arbitrary_of_intervals)
open TwistThetaOrdinaryDirichletPayment (cubic_tail_payment)
open TwistThetaOrdinaryDirichletTail (weightedSumFor intervals fromIndex)
open TwistThetaOrdinaryDirichletTarget (quarterIndex)
open TwistThetaPrimePrefixRadius (radius)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q d R : PTm n) := intervalCost (two*cap q d) R

theorem control (q o d c : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock zero) c) :
    Γ ⊢[PRAAx] intervals body (data q o d c) (two*cap q d) := by
  unfold intervals fromIndex
  ipra_enter [] with [hq, ho, hd, odd, late] using [subst_data, subst_count, subst_cap,
    AnalyticNumberTheory.Fermat.subst_prime, par, phaseClock, CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
    Syn.subst_subst]
  ipra_scope N _ Δ
  let sh (x : PTm n) : PTm (n+2) := Syn.subst (fun i => var i.succ.succ) x
  have cop' : Δ ⊢[PRAAx] gcd (sh q) (sh d) ≐ one := by
    simpa only [sh, Fm.shift, Syn.shift, Fm.subst_eq, AnalyticNumberTheory.SievePairSum.subst_gcd',
      one, PTm.subst_succ, PTm.subst_zero, Syn.subst_subst, Syn.subst_var, List.map_map] using cop.shift.shift
  exact interval_bound (sh q) (sh o) (sh d) (sh c) (var 1) N hq ho hd odd cop' late

theorem cutoff_distance (q o d c A B K p a b tpos tneg den R u v : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q)) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (odd : Γ ⊢[PRAAx] par d ≐ one) (cop : Γ ⊢[PRAAx] gcd q d ≐ one)
    (late : Γ ⊢[PRAAx] le (phaseClock zero) c)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b (two*a)) (hden : Γ ⊢[PRAAx] le one den)
    (hR : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient tpos tneg den) R one)
    (hRs : Γ ⊢[PRAAx] le R (unit (two*u)))
    (aLo : Γ ⊢[PRAAx] le (unit (two*u)) A) (aHi : Γ ⊢[PRAAx] le A (unit (two*succ u)))
    (bLo : Γ ⊢[PRAAx] le (unit (two*v)) B) (bHi : Γ ⊢[PRAAx] le B (unit (two*succ v)))
    (huv : Γ ⊢[PRAAx] le u v) (clock : Γ ⊢[PRAAx] le (two*v) p) :
    let x := data q o d c
    Γ ⊢[PRAAx] distanceBounded (weightedSumFor body B x K p a b tpos tneg den)
      (weightedSumFor body A x K p a b tpos tneg den) (num 4*cost q d R) (unit u) :=
  arbitrary_of_intervals body _ A B _ K p a b tpos tneg den R u v (control q o d c hq ho hd odd cop late)
    hb hab hden hR hRs aLo aHi bLo bHi huv clock

theorem tail_payment (N q d X k h D : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hX : Γ ⊢[PRAAx] le (num 6) X) (hq : Γ ⊢[PRAAx] le q X)
    (hk : Γ ⊢[PRAAx] le (num 16) k) (size : Γ ⊢[PRAAx] le d (pw X (two*k)))
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*h)) X)
    (precision : Γ ⊢[PRAAx] le D (pw X (num 4)))
    (cutoff : Γ ⊢[PRAAx] le (coefficientCutoff (pw X k)) N) :
    Γ ⊢[PRAAx] le ((num 4*cost q d h)*D) (unit (quarterIndex N)) := by
  have prec : Γ ⊢[PRAAx] le (num 6*q*D) (pw X (num 6)) := by
    have power : Γ ⊢[PRAAx] pw X (num 6) ≐ X*X*pw X (num 4) :=
      (congrAp2 powF (by ipra_ring) (.eqRefl X)).eqTrans
        ((pw_add X two (num 4)).eqTrans (congrMul (Common.pw_two X) (.eqRefl _)))
    exact le_congr (.eqRefl _) power.eqSymm (Common.mul_le_mul (Common.mul_le_mul hX hq) precision)
  have paid := cubic_tail_payment N d X k h _ hd (le_trans (by ipra_le!) hX) hk size height prec cutoff
  have hr : Γ ⊢[PRAAx] le one (radius d) := by ipra_pos using [radius]
  have grow : Γ ⊢[PRAAx] le (num 4*radius d+two) (num 6*radius d) := by ipra_le! with [hr]
  refine le_trans ?_ paid
  have scale := mul_le_mul_left q grow
  have step := mul_le_mul_right D (mul_le_mul_left (num 4)
    (mul_le_mul_right (num 6+num 3*(num 3*h+two)) (mul_le_mul_left two scale)))
  exact le_congr (.eqRefl _) (by unfold TwistThetaOrdinaryDirichletCofinal.cost; ipra_ring) step

#print axioms control
#print axioms cutoff_distance
#print axioms tail_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaNativeDirichletCofinal
