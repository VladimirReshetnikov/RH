import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaParityBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindowBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeDecay

/-! Outside the centered square of side T+1 the original sampled products are exponentially small in T², independently of the outer cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRadial

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product_one_right)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open TerminalVacuumJacobiGaugeSamples (denominator denominator_positive)
open TerminalVacuumJacobiIndex (mode)
open TerminalVacuumJacobiSummand (sample phaseIndex wave phaseOrder order_positive)
open TerminalVacuumJacobiWaveRange (lower_argument)
open private sample_bounded from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWindowBound

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
def cap : PTm n := num 3*pw (num 3) (num 8)
def pairCap : PTm n := cap*cap
ipra_subst cap [pw]
ipra_subst pairCap

theorem decay (back : Bool) (p q N c e T j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le one T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (hj : Γ ⊢[PRAAx] lt T j) :
    Γ ⊢[PRAAx] bounded (sample p q N c e a b (mode back N b j)) cap (unit (T*T)) := by
  let P := two*N
  let i := mode back N b j
  let W := zabs (wave N b i)
  let D := denominator N e
  let R := T*T
  have hD := denominator_positive N e hN he
  have j2 : Γ ⊢[PRAAx] le two j := by ipra_le sl hT+sl hj
  have high : Γ ⊢[PRAAx] le T (pred j) := by
    have cut := le_congr (.eqRefl _) (Common.pos_of_one_le' j (le_trans Common.one_le_two j2)) hj
    exact (succ_monus_succ _ _).eqSymm.eqTrans cut
  have x := le_trans (mul_le_mul_right P high) (lower_argument back N j b hN j2)
  have sq : Γ ⊢[PRAAx] le ((T*P)*(T*P)) (W*W) := Common.mul_le_mul x x
  have time : Γ ⊢[PRAAx] le (R*D) (c*(W*W)) := by
    change Γ ⊢[PRAAx] le ((T*T)*(e*(P*P))) (c*(W*W))
    ipra_le 𝔞 c*sl sq+(𝔞 T)^2*(𝔞 P)^2*sl scale
  have obs := decay_at R _ D q hD time
  have hR := unit_positive (Γ := Γ) R
  have paid : Γ ⊢[PRAAx] le ((unit q+two*unit R)*unit R) (num 3*(unit R*unit q)) := by
    ipra_le 2*𝔞(unit R)*sl (unit_monotone late)
  have radial := bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ hR (unit_positive q)) hR paid obs
  have ho := order_positive N hN
  exact bounded_product_one_right hR radial (root_sample_bounded p _ (remainder (phaseIndex N a b i) _)
    ho (le_of_lt (remainder_range _ _ ho)))

def cell (left right : Bool) (p q N c e j k : PTm n) (a b r s : ZT n) :=
  qmul (sample p q N c e a b (mode left N b j)) (sample p q N c e r s (mode right N s k))

theorem product_decay (left right : Bool) (p q N c e T j k : PTm n) (a b r s : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (scale : Γ ⊢[PRAAx] le e c)
    (hT : Γ ⊢[PRAAx] le one T) (late : Γ ⊢[PRAAx] le (T*T) q)
    (h : Γ ⊢[PRAAx] lt T j ⋎ lt T k) :
    Γ ⊢[PRAAx] bounded (cell left right p q N c e j k a b r s) pairCap (unit (T*T)) := by
  refine .orE h ?_ ?_
  · exact bounded_product_one_right (unit_positive _)
      (decay left p q N c e T j a b hN.wk he.wk scale.wk hT.wk late.wk Prf.hyp0)
      (sample_bounded _ _ _ _ _ _ _ _ hN.wk he.wk)
  · exact bounded_product_one_left (unit_positive _)
      (sample_bounded _ _ _ _ _ _ _ _ hN.wk he.wk)
      (decay right p q N c e T k r s hN.wk he.wk scale.wk hT.wk late.wk Prf.hyp0)

#print axioms decay
#print axioms product_decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaParityRadial
