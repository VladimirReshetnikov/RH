import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPrincipalQuotient
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceBox
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTwistParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTraceBudget

/-! # A bounded list of principal classes from a table of frames

The capacity estimate holds on every table. To identify the
index fibres, require the two energy bounds and a left inverse
for the regular action on each retained row. No separation or
entrywise coefficient estimates are assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame (energyPairs leftActions principalCount
  principalQuotient principal_count principal_quotient invertible_of_left short_pairs_of_energy)
open LeanProofs.IPRA.QBody (unitDual)
open OrdinaryTwistParameter (coefficient)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def traceRadius (P d U : PTm n) :=
  let f := phi P
  let c := PTm.num 6*(P*d)*(f*U*(f*U))
  two*f*pw c (PTm.num 3)

def traceClasses (G R A B : QBody) (F mask : PTm 2) (N H d P U K x X i r : PTm n) :=
  let b := traceRadius P d U
  let T := coefficient d
  le (principalCount G R A F mask N P U K b x) (classes X) ⋏
    (energyPairs G R mask N H P U b x ⟶ leftActions A B F mask N T P U K x ⟶
      principalQuotient G R A B F mask N T P U K b x i r)

theorem trace_classes (G R A B : QBody) (F mask : PTm 2) (N H d P U K x X i r : PTm n)
    (hx : Γ ⊢[PRAAx] le (PTm.num 62501) X) (hd : Γ ⊢[PRAAx] le d X)
    (hp : Γ ⊢[PRAAx] le one P) (hf : Γ ⊢[PRAAx] le (phi P) (pw X (PTm.num 12)))
    (hu : Γ ⊢[PRAAx] le U (pw X (PTm.num 7)))
    (hk : Γ ⊢[PRAAx] le one K ⋏ le K (pw two (pw X (PTm.num 3))))
    (metric : Γ ⊢[PRAAx] unitDual H (two*phi P)) :
    Γ ⊢[PRAAx] traceClasses G R A B F mask N H d P U K x X i r := by
  let b := traceRadius P d U
  let T := coefficient d
  have pos := hk.andE₁
  unfold traceClasses
  refine .andI ?_ ?_
  · have budget := trace_budget X P U K d b hx hf hu hk.andE₂ hd (le_refl _)
    exact le_trans (principal_count G R A F mask N P U K b x pos)
      (class_count (succ (b+b)) K (phi P) U X budget)
  ipra_enter [e,l] with [hp,pos,metric]
  exact principal_quotient G R A B F mask N T P U K b x i r hp pos
    (short_pairs_of_energy G R mask N H P U b x metric e)
    (invertible_of_left A B F mask N T P U K x l)

theorem trace_classes_closed (G R A B : QBody) (F mask : PTm 2) :
    let P := succ (var 3 : PTm 10)
    let X := (var 7 : PTm 10)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 10
      (le (PTm.num 62501) X ⟶ le (var 2) X ⟶ le (phi P) (pw X (PTm.num 12)) ⟶
        le (var 4) (pw X (PTm.num 7)) ⟶ le (succ (var 5)) (pw two (pw X (PTm.num 3))) ⟶
        unitDual (var 1) (two*phi P) ⟶
        traceClasses G R A B F mask (var 0) (var 1) (var 2) P (var 4) (succ (var 5))
          (var 6) X (var 8) (var 9)) := by
  intro P X
  refine closeUniv 10 ?_
  ipra_enter [hx,hd,hf,hu,hk,metric]
  exact trace_classes G R A B F mask _ _ _ _ _ _ _ _ _ _ hx hd (Common.one_le_succ _) hf hu
    (.andI (Common.one_le_succ _) hk) metric

#print axioms trace_classes
#print axioms trace_classes_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftKernel.Program
