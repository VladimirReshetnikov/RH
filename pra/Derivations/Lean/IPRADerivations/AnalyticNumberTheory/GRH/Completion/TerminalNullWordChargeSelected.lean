import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordChargeBoundsGrade
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductDegrees

/-! Select the last occurrence in each powered block. Validity is needed
only there, while the total word degree bounds all individual factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open ReplayLinear (gradesAt transposeInput tariffsAt)
open Fermat (subst_prime)
open MinorSubst (subst_volume)
open LiftDual (subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

def validPicks (p Q R b F J T m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    factorValid (Syn.shift Q) (Syn.shift R) (Syn.shift b) (Syn.shift F)
      (occurrence (Syn.shift T) (var 0) (pred (pw (Syn.shift p) (entry (Syn.shift J) (var 0))))))
ipra_subst validPicks [Syn.subst_shift,Syn.shift_subst,subst_factorValid,subst_occurrence,
  subst_entry,PTm.subst_pred]

theorem valid_pick_at (p Q R b F J T m i : PTm n)
    (valid : Γ ⊢[PRAAx] validPicks p Q R b F J T m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] factorValid Q R b F (occurrence T i (pred (pw p (entry J i)))) := by
  ipra_elim valid at i with [hi] using [validPicks,subst_factorValid,subst_occurrence,
    subst_entry,PTm.subst_pred]

private theorem last_transfer (p V D I J G Z m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (h : Γ ⊢[PRAAx] gradedEquations p V D I
      (occurrence G i (pred (pw p (entry J i)))) (occurrence Z i (pred (pw p (entry J i))))) :
    Γ ⊢[PRAAx] gradedEquations p V D I (entry (blockMap blockLast p J G m) i)
      (entry (blockMap blockLast p J Z m) i) := by
  ipra_rw [block_last_at p J G m i hi,block_last_at p J Z m i hi] using [subst_gradedEquations]
  exact h

theorem selected_equations (a : FamilyNetwork n) (H b D I d J T m : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited)
    (valid : Γ ⊢[PRAAx] validPicks a.p a.Q a.r b a.degree J T m)
    (room : Γ ⊢[PRAAx] le (wordDegree a.p J T m a.edges) d) :
    Γ ⊢[PRAAx] gradedList a.p (pw a.p a.J) D I
      (blockMap blockLast a.p J (factorGrades a.p J T m d (slotCount a.Q b) (gradesAt a b I)) m)
      (blockMap blockLast a.p J (factorValues a H b d J T m) m) m := by
  unfold gradedList
  ipra_enter [hi] with [hp,hI,hb,perm,lim,valid,room] using
    [subst_prime,subst_slotCount,FamilyNetwork.permutation,subst_routes,
      FamilyNetwork.limited,subst_boundedEdges,FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      gradesAt,ReplayLinear.subst_padded,ReplayLinear.residual,GradeBudget.labels,GradeBudget.subst_grades,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,GradeBudget.tariffs,
      GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,transposeInput,
      subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,subst_unitTable,subst_volume,
      ReplaySource.replayTables,ReplaySource.subst_tables,ReplaySource.subst_powers,FamilyNetwork.directions,
      subst_radixNetwork,subst_tupleRadices,pw,subst_validPicks,subst_wordDegree,subst_blockMap,
      subst_factorGrades,factorValues,subst_mapBlocks,subst_valueData]
  ipra_scope i sh Δ shifting [H,b,D,I,d,J,T,m]
  have hv := block_last_lt _ (entry J' i) (le_trans Common.one_le_two hp.andE₁)
  refine last_transfer _ _ _ _ _ _ _ _ _ hi ?_
  exact factor_equations (ReplayLinear.extend a) H' b' D' I' d' J' T' m' i _ hp hI hb perm lim hi hv
    (valid_pick_at _ _ _ _ _ _ _ _ _ valid hi) (factor_room _ _ _ _ _ _ _ _ room hi hv)

#print axioms valid_pick_at
#print axioms selected_equations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
