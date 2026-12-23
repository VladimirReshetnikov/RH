import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MarkedOrbitAssignments
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MarkedOrbitScales
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteSupportedRows
import IPRADerivations.Foundations.FiniteObservations.MetricKernel

/-! # Row selections from a list at each chosen address

An arbitrary table W gives a list of row indices at each orbit address.
Count at most the first r entries. Both orientations use this same
prefix, including the empty prefix whose row code is still positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.FiniteObservations.MetricKernel (meet meet_le_right)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps)
open ReducedResidues (forwardTable oppositeCodes dyadicMarks)
open ClassOneMarks (coversMarks markedCount)
open EvenPowerSupport (chosen chosenValues subst_chosenValues chosen_values_at chosen_values_fixed
  supportTable oriented marked_eq)
open GradeBudget (rowCode subst_rowCode)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def widthBody : PTm 2 :=
  meet (length (entry (fstT (var 1)) (var 0))) (sndT (var 1))
private def codeBody : PTm 2 := rowCode (entry (fstT (var 1)) (var 0)) widthBody

def orbitLists (p q D W : PTm n) := chosenValues weightBody p q D W
def orbitLengths (p q D W r : PTm n) := chosenValues widthBody p q D (pairT W r)
def orbitCodes (p q D W r : PTm n) := chosenValues codeBody p q D (pairT W r)

ipra_subst orbitLists [subst_chosenValues]
ipra_subst orbitLengths [subst_chosenValues]
ipra_subst orbitCodes [subst_chosenValues]

theorem orbit_entries (p q D W r s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let J := entry W (chosen p q D s)
    let k := meet (length J) r
    Γ ⊢[PRAAx] entry (orbitLists p q D W) s ≐ J ⋏
      entry (orbitLengths p q D W r) s ≐ k ⋏
      entry (orbitCodes p q D W r) s ≐ rowCode J k := by
  intro J k
  refine .andI ((chosen_values_at weightBody p q D W s hs).eqTrans ?_)
    (.andI ((chosen_values_at widthBody p q D (pairT W r) s hs).eqTrans ?_)
      ((chosen_values_at codeBody p q D (pairT W r) s hs).eqTrans ?_))
  · unfold J
    ipra_eval [weightBody,subst_entry]
  · unfold k J
    ipra_eval [widthBody,meet,subst_length,subst_entry]
  · unfold k J
    ipra_eval [codeBody,widthBody,meet,subst_length,subst_entry,subst_rowCode]

theorem orbit_data (p q D W r : PTm n) :
    let V := orbitCodes p q D W r
    let J := orbitLists p q D W
    let k := orbitLengths p q D W r
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi D)) ⟶
      (entry (Syn.shift V) (var 0) ≐ rowCode (entry (Syn.shift J) (var 0)) (entry (Syn.shift k) (var 0)) ⋏
        le (entry (Syn.shift k) (var 0)) (Syn.shift r))) := by
  dsimp only
  ipra_enter [hs] using [subst_entry,subst_rowCode,phi,subst_ap2,
    subst_orbitCodes,subst_orbitLists,subst_orbitLengths]
  ipra_scope s sh Δ shifting [p,q,D,W,r]
  ipra_rcases orbit_entries p' q' D' W' r' s hs as ⟨list,len,code⟩
  exact .andI (code.eqTrans (congrSucc (congrPairT len.eqSymm list.eqSymm)))
    (le_congr len.eqSymm (.eqRefl _) (meet_le_right _ _))

theorem orbit_marked_count (p q e D W r : PTm n) (he : Γ ⊢[PRAAx] le one e) :
    let H := oriented p D (orbitCodes p q D W r)
    Γ ⊢[PRAAx] markedCount q D (supportTable p q e D H) ≐ markedCount q D (dyadicMarks p D) := by
  refine marked_eq p q e D _ he ?_
  ipra_enter [hs] using [phi,subst_ap2,subst_entry,subst_orbitCodes]
  ipra_scope s sh Δ shifting [p,q,D,W,r]
  have code := (orbit_entries p' q' D' W' r' s hs).andE₂.andE₂
  exact OrderTactics.ne_zero_of_one_le (le_congr (.eqRefl _) code.eqSymm (Common.one_le_succ _))

theorem orbit_routes {p q D e l : PTm n} (W r d : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (div : Γ ⊢[PRAAx] dvd q D)
    (he : Γ ⊢[PRAAx] le one e) (hit : Γ ⊢[PRAAx] dvd q (pw p e+one))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two l) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two l) D) :
    let M := supportTable p q e D (oriented p D (orbitCodes p q D W r))
    let U := oppositeCodes p D M
    Γ ⊢[PRAAx] coversMarks q D M (dyadicMarks p D) ⋏
      exchangeFamily (forwardTable p D (positiveGaps two d) d) M U (phi D) d ⋏
      aligned M U (orbitLists p q D W) (orbitLengths p q D W r) (phi D) r :=
  supported_routes d hD cop hq div he hit small large
    (chosen_values_fixed codeBody q (pairT W r) hD cop) (orbit_data p q D W r)

#print axioms orbit_entries
#print axioms orbit_data
#print axioms orbit_marked_count
#print axioms orbit_routes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
