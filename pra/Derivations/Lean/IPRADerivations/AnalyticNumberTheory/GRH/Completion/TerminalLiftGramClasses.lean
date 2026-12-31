import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicGramTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingTraceWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEnergyRadius

/-! # Principal classes computed from short frames at the ordinary level

The data for a maximal label now consist of a single frame Y
and input columns V whose Gram images are integral. The two arrays
are computed, and the uniform frame norm pays for both of them. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.QBody (unitDual subst_unitDual)
open CyclotomicFrame (gramArgs shortFrames gram_table_energy leftActions
  principalCount principalQuotient)
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (metric metric_dual metric_weight)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace)
open RationalProjectedEnergy (gramArray translatedArray)
open RationalSignedInteger (natCode subst_natCode)
open TerminalNullChoice.Stage (liftRank)
open TerminalRateSelected (certified)
open Totient (phi)

namespace TerminalLiftKernel.Program

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramClasses (Y V : PTm 2) (A B : QBody) (F mask : PTm 2) (N H d P U K x X i r : PTm n) :=
  let G := gramArray Y
  let R := translatedArray Y V
  let b := traceRadius P d U
  let z := gramArgs H P U x
  le (principalCount G R A F mask N P U K b z) (classes X) ⋏
    (shortFrames Y V mask N H P U (U*traceEnergy P d U) x ⟶
      leftActions A B F mask N (coefficient d) P U K z ⟶
      principalQuotient G R A B F mask N (coefficient d) P U K b z i r)

theorem gram_classes_of_trace (Y V : PTm 2) (A B : QBody) (F mask : PTm 2)
    (N H d P U K x X i r : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (res : Γ ⊢[PRAAx] rem d (PTm.num 18480) ≐ PTm.num 9239)
    (dual : Γ ⊢[PRAAx] unitDual H (two*phi P))
    (ht : Γ ⊢[PRAAx] matTrace H (two*phi P) ≐ natCode (phi P*phi P*(two+two*coefficient d)))
    (t : Γ ⊢[PRAAx] traceClasses (gramArray Y) (translatedArray Y V) A B F mask
      N H d P U K (gramArgs H P U x) X i r) :
    Γ ⊢[PRAAx] gramClasses Y V A B F mask N H d P U K x X i r := by
  have c := coefficient_spec res
  have cap := energy_radius P d U (coefficient d) hp c.andE₂.andE₁ c.andE₂.andE₂.andE₁
  have hf := AnalyticNumberTheory.Order.phi_positive hp
  refine .andI t.andE₁ (.impI (t.andE₂.wk.impE ?_))
  exact gram_table_energy Y V mask N H P U _ _ _ x dual.wk ht.wk hf.wk cap.wk .hyp0

#print axioms gram_classes_of_trace

end TerminalLiftKernel.Program

namespace TerminalLiftLevel

open TerminalLiftKernel.Program (gramClasses gram_classes_of_trace)

theorem moving_gram_classes {Γ : List (Fm PTm 1)} (s : Inputs) (X t : PTm 1)
    (Y V : PTm 2) (A B : QBody) (F mask : PTm 2) (w D N U x i r : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w D)
    (rank : Γ ⊢[PRAAx] le U (two*liftRank X (nearRank X))) :
    let P := conductor s.leftModulus X
    Γ ⊢[PRAAx] gramClasses Y V A B F mask N (metric s.twist X) s.twist P U
      (modulus s X t D) x X i r := by
  let P := conductor s.leftModulus X
  let H := metric s.twist X
  have hp := (cofinal_cutoff_bounds s X t srcF srcG (le_trans (le_add_right _ _) large)).andE₂.andE₁
  have e : Γ ⊢[PRAAx] P ≐ conductor (num 18480) X := congrMul orig (.eqRefl _)
  refine gram_classes_of_trace Y V A B F mask N H s.twist P U _ x X i r hp res ?_ ?_ ?_
  · ipra_rw [e] using [subst_unitDual,phi]
    exact metric_dual s.twist X res
  · ipra_rw [e] using [subst_matTrace,subst_natCode,phi]
    exact metric_weight s.twist X
  · exact moving_classes s X t _ _ A B F mask w D N U (gramArgs H P U x) i r
      orig res srcF srcG large cert rank

theorem moving_gram_classes_closed (s : Inputs) (X t : PTm 1)
    (Y V : PTm 2) (A B : QBody) (F mask : PTm 2) (w D N U x i r : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w D ⟶
        le U (two*liftRank X (nearRank X)) ⟶
        gramClasses Y V A B F mask N (metric s.twist X) s.twist
          (conductor s.leftModulus X) U (modulus s X t D) x X i r) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,cert,rank]
  exact moving_gram_classes s X t Y V A B F mask w D N U x i r orig res srcF srcG large cert rank

#print axioms moving_gram_classes
#print axioms moving_gram_classes_closed

end TerminalLiftLevel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
