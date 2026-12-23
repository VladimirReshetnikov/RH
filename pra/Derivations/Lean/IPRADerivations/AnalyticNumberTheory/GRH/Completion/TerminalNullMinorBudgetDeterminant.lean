import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetTailPrice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportOpposite
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeCodeSum
import IPRADerivations.Foundations.PermutationIncidenceWeights

/-! # Cancellation of the last-entry determinant weights

At the lift from rank m + j h the last entry is half the old rank
rounded down, less the local weight and (2j+3)g. Transport by −p
preserves the total multiplicity. On both supports the weight is
the off-weight, so the two signed contributions agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.PermutationIncidence
  (constantAt subst_constantAt mass weighted balanced_shift)
open ReducedResidues (labels oppositeCodes subst_oppositeCodes opposite_sum shift_coprime)
open Totient (phi)
open ModularArithmetic.OppositeResidueLists (minusList subst_minusList)
open PrimeRemainderPlaceWeights (offWeight subst_offWeight)
open EvenPowerSupport (supportTable subst_supportTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem uniform_at {p q i D places s : PTm n} (x N b V : PTm n)
    (hq : Γ ⊢[PRAAx] lt two q) (rows : Γ ⊢[PRAAx] minusList q places)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one)) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] constantAt (entry (supportTable p q (succ (two*i)) D V) s)
      (entry (residueWeights D places x N b) s) (offWeight x N b) := by
  have aw : Γ ⊢[PRAAx] weightAt (residueOrders D q x b) (residueWeights D places x N b)
      (labels D) q places x N b s := by
    have reads := actual_weights (Γ := Γ) D q places x N b
    ipra_elim reads at s with [hs] using [weightRows,subst_weightAt]
  unfold constantAt
  exact (congrMul (.eqRefl _) aw.andE₂).eqTrans (supported_weight x N b V hq rows hit hs)

/-- The function f counts the multiplicity carried by a label, with parameter y.
The two signed totals are compared by moving their negative parts across. -/
theorem determinant_balance {p q i D places : PTm n} (f : PTm 2) (y V x N b m h j g : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero y ≐ zero)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hq : Γ ⊢[PRAAx] lt two q) (div : Γ ⊢[PRAAx] dvd q D)
    (rows : Γ ⊢[PRAAx] minusList q places)
    (hit : Γ ⊢[PRAAx] dvd q (pw p (succ (two*i))+one)) :
    let H := quo (m+j*h) two
    let G := (two*j+succ two)*g
    let M := supportTable p q (succ (two*i)) D V
    let U := oppositeCodes p D M
    let W := residueWeights D places x N b
    Γ ⊢[PRAAx] H * mass f y U (phi D) + weighted f y M W (phi D) G ≐
      H * mass f y M (phi D) + weighted f y U W (phi D) G := by
  intro H G M U W
  have same : Γ ⊢[PRAAx] mass f y U (phi D) ≐ mass f y M (phi D) := opposite_sum f y M hD cop
  refine balanced_shift H G (offWeight x N b) hz same ?_
  ipra_enter [hs] with [hD,hq,div,rows,hit] using [U,M,W,subst_entry,subst_supportTable,
    subst_oppositeCodes,subst_residueWeights,subst_offWeight,subst_minusList,phi,dvd,rem,pw,subst_ap2]
  ipra_scope s sh Δ shifting [p,q,i,D,V,x,N,b]
  refine .andI (uniform_at x' N' b' V' hq rows hit hs) ?_
  have eq : Δ ⊢[PRAAx] entry (oppositeCodes p' D' (supportTable p' q' (succ (two*i')) D' V')) s ≐
      entry (supportTable p' q' (succ (two*i')) D' (oppositeCodes p' D' V')) s :=
    EvenPowerSupport.opposite_at V' hD (shift_coprime cop).wk (le_trans Common.one_le_two (le_of_lt hq)) div hit hs
  ipra_rw [eq] using [subst_constantAt]
  exact uniform_at x' N' b' (oppositeCodes p' D' V') hq rows hit hs

#print axioms determinant_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
