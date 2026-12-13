import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffEdge

/-! Sum over all partner slots at the same grade for the actual transposed substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthPrimePrecision (rem_of_multiple_precision)
open ReplayLinear (sum_grade_prf transfer_grade gradedSummands)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (gradesAt transposeInput tariffsAt)
open GradeBudget (partner)
open MinorSubst (volume subst_volume)
open LiftDual (flipMatrix subst_flipMatrix)
open GaussianRationalFiberVandermonde (subst_table)
open SiteRead (unitInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def edgeCoefficient (H b e s r d j l : PTm n) :=
  let M := transposeInput a H (tariffsAt a b) b
  pairedCoefficient a.p a.degree a.S H M d (slotCount a.Q b) b a.m s (partner a e s) r
    (pw a.p (entry a.edges e)) j l

theorem edge_grade_at_degree (H b D I e s r d j l : PTm n)
    (hp : Γ ⊢[PRAAx] prime a.p) (hI : Γ ⊢[PRAAx] le I D) (hb : Γ ⊢[PRAAx] le b a.N)
    (perm : Γ ⊢[PRAAx] a.permutation) (lim : Γ ⊢[PRAAx] a.limited) (he : Γ ⊢[PRAAx] lt e a.r)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hr : Γ ⊢[PRAAx] lt r b)
    (room : Γ ⊢[PRAAx] lt (pw a.p (entry a.edges e)) d)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) (slotCount a.Q b)))
    (hl : Γ ⊢[PRAAx] lt l a.degree)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j (slotCount a.Q b)) (slotCount a.Q b) ≐
      succ (pw a.p (entry a.edges e))) :
    let N := slotCount a.Q b
    Γ ⊢[PRAAx] gradedEquations a.p (pw a.p a.J) D I
      (TerminalJetChain.charge (gradesAt a b I) (degreeCounts (succ d) j N) N)
      (edgeCoefficient a H b e s r d j l) := by
  dsimp only [edgeCoefficient]
  refine paired_grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hI ?_
  unfold gradedSummands
  ipra_enter [hv] with [hp,hI,hb,perm,lim,he,hs,hr,room,hj,hl,degree] using
    [subst_prime,subst_slotCount,FamilyNetwork.permutation,subst_routes,
      FamilyNetwork.limited,subst_boundedEdges,FamilyNetwork.degree,FamilyNetwork.spacing,subst_tupleWidth,
      gradesAt,ReplayLinear.subst_padded,ReplayLinear.residual,GradeBudget.labels,GradeBudget.subst_grades,
      MinorBudget.rows,subst_table,MinorBudget.net,subst_networkData,tariffsAt,GradeBudget.tariffs,
      GradeBudget.subst_neighbors,GradeBudget.opposite,GradeBudget.subst_envelope,transposeInput,
      subst_flipMatrix,ReplayLinear.network,ReplayLinear.subst_coefficients,unitInput,subst_unitTable,subst_volume,
      ReplaySource.replayTables,ReplaySource.subst_tables,ReplaySource.subst_powers,FamilyNetwork.directions,
      subst_radixNetwork,subst_tupleRadices,GradeBudget.partner,subst_entry,pw,subst_productData,
      totalDegree,subst_degreeCounts,TerminalJetChain.subst_charge]
  ipra_scope v sh Δ shifting [H,b,D,I,e,s,r,d,j,l]
  ipra_rw [column_total_at] using [subst_gradedEquations]
  exact block_grade_raw (ReplayLinear.extend a) H' b' D' I' e' s' r' d' j' v l'
    hp hI hb perm lim he hs hr room hj hv hl degree

#print axioms edge_grade_at_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
