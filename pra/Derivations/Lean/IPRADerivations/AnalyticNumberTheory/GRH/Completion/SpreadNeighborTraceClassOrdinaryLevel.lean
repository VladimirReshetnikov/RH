import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductorRows

/-! Read the native determinant guards at the original near-rank conductor. Both the near cutoff and the number of places remain internal arithmetic terms. -/

set_option autoImplicit false
set_option maxHeartbeats 168000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriod)
open FinalLevelPlaceCount (fullCount)
open SpreadNeighborCyclotomic (conductor_positive)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

private def ceilExponent (b x : PTm n) :=
  Search.mu (monus (sndT (var 1)) (pw (fstT (var 1)) (var 0))) (succ x) (pairT b x)

def level (X : PTm 1) : PTm 1 := conductor (num 18480) X

private def program (x : PTm n) :=
  let s := num 22*ceilExponent (num 4) x
  num 18480*(num 3*pw (num 3) (ceilExponent (num 3) (succ (num 27*s)))*pw two s)

theorem level_at (X : PTm 1) (x : PTm n) :
    inst1 (level X) x = conductor (num 18480) (inst1 X x) := by
  change inst1 (program X) x = program (inst1 X x)
  simp only [inst1,program,ceilExponent,Search.mu,pw,subst_ap2,PTm.subst_num,PTm.subst_zero,
    PTm.subst_mul,PTm.subst_succ,subst_pairT]

theorem level_guards (X : PTm 1) (x : PTm n) :
    let q := inst1 (level X) x
    Γ ⊢[PRAAx] le one q ⋏ dvd (num 18480) q ⋏ (fullCount (num 18480) (inst1 X x) ≐ phi q) := by
  dsimp only
  rw [level_at]
  have h : Γ ⊢[PRAAx] le one (num 18480) := by ipra_le!
  have v := Common.pos_of_one_le h
  exact .andI (conductor_positive _ h) (.andI (dvd_mul' v _ (dvd_self' v)) (.eqRefl _))

#print axioms level_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
