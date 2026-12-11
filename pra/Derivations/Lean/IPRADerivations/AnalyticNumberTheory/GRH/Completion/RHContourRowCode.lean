import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainTable
import IPRADerivations.Core.EvalTactics

/-! A bounded test for an arbitrary pair of coefficient tables and
a demand schedule with a fixed bound and degree. The centres may
change at each step. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRowCode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon horizon_step horizon_final)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit formula bounded_reflection bit_subst)
open FinitePolePilotIteration (distanceAtom)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit)
open WideTransformPair (pairRows subst_pairRows stepDemand subst_stepDemand)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def template : BFm 4 :=
  let d : PTm 4 := var 2
  .all (succ d) (distanceAtom (coefficient (var 1) (Syn.shift d) (var 0))
    (coefficient (var 2) (Syn.shift d) (var 0)) (unit (num 3*var 0)) (unit (var 4)))

def test (W Q d p : PTm n) := bit template ![W,Q,d,p]

@[simp] theorem subst_test {m : ℕ} (σ : Fin n → PTm m) (W Q d p : PTm n) :
    Syn.subst σ (test W Q d p) =
      test (Syn.subst σ W) (Syn.subst σ Q) (Syn.subst σ d) (Syn.subst σ p) := by
  rw [test,bit_subst,test]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem read (W Q d p : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (test W Q d p ≐ one) (pairRows W Q d p) := by
  have e : formula template = pairRows (var 0) (var 1) (var 2) (var 3) := rfl
  have h := bounded_reflection (Γ := Γ) template ![W,Q,d,p]
  rwa [e,subst_pairRows] at h

def demandBody : PTm 3 := stepDemand (fstT (var 2)) (sndT (var 2)) (var 1)
def demand : PR 3 := PTm.toPR demandBody

theorem demand_at (t k B N : PTm n) :
    Γ ⊢[PRAAx] ap3 demand t k (pairT B N) ≐ stepDemand B N k := by
  ipra_eval [demand,demandBody,subst_stepDemand]

def clock (T K B N t : PTm n) := horizon demand T K t (pairT B N)

ipra_subst clock

theorem clock_step (T K B N t : PTm n) (ht : Γ ⊢[PRAAx] lt t T) :
    Γ ⊢[PRAAx] clock T K B N t ≐ stepDemand B N (clock T K B N (succ t)) :=
  (horizon_step _ _ _ _ _ ht).eqTrans (demand_at _ _ _ _)

theorem clock_final (T K B N : PTm n) :
    Γ ⊢[PRAAx] clock T K B N T ≐ K := horizon_final _ _ _ _

#print axioms read
#print axioms clock_step
#print axioms clock_final

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRowCode
