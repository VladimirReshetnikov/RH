import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePrecisionEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitActionCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationResidues

/-! At each coordinate the two replays select the same sum of source powers. Compare
both at the common precision before passing to the selected block entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell)
open TerminalFillingKronecker (labelRange)
open TerminalJetResidueProducts (equalResidues)
open ReplayLinear (unitValues subst_unitValues unitDirections subst_unitDirections unit_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_dot (E : PTm 2) (p F S H K k Q b m d z Y s a i x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le k (succ H)) (hK : Γ ⊢[PRAAx] le k (succ K))
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a b)
    (row : Γ ⊢[PRAAx] unitDirections E F m Y i x) :
    Γ ⊢[PRAAx] same (pw p k) F
      (ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s a i)
      (ReplaySource.dot p F S K Y (unitValues p F K Q b m d z) b m s a i) := by
  refine same_of_entries _ _ _ _ ?_
  unfold equalResidues
  ipra_enter [hl] with [hp,hH,hK,hs,ha,row] using [subst_prime,ReplaySource.subst_dot,
    subst_unitValues,subst_unitDirections]
  ipra_scope l sh Δ shifting [p,F,S,H,K,Q,b,m,d,z,Y,s,a,i,x]
  have left := unit_dot E p' F' S' H' Q' b' m' d' z' Y' s' a' i' x' l hp hs ha hl row
  have right := unit_dot E p' F' S' K' Q' b' m' d' z' Y' s' a' i' x' l hp hs ha hl row
  exact SourceEvaluation.residues hp (q_agree_trans hp (q_agree_mono hp hH left)
    (q_agree_symm hp (q_agree_mono hp hK right)))

theorem same_cell (p F S H K k Q b m d z Y s V W E r B i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le k (succ H)) (hK : Γ ⊢[PRAAx] le k (succ K))
    (slot : Γ ⊢[PRAAx] slotRecord Q b s V) (room : Γ ⊢[PRAAx] lt B F)
    (rows : Γ ⊢[PRAAx] labeledRows F m Y (sndT V) B W (entry E s) r)
    (hi : Γ ⊢[PRAAx] lt i (sndT V)) (hj : Γ ⊢[PRAAx] lt j (sndT V)) :
    let R := ReplaySource.block p F S H Y (unitValues p F H Q b m d z) b m s (fstT V) (sndT V)
    let T := ReplaySource.block p F S K Y (unitValues p F K Q b m d z) b m s (fstT V) (sndT V)
    Γ ⊢[PRAAx] same (pw p k) F (cell R i j) (cell T i j) := by
  dsimp only
  have row := directions_of_label _ _ _ _ _ _ _ _ (labeled_at _ _ _ _ _ _ _ _ _ rows hi) room
  have ha : Γ ⊢[PRAAx] lt (entry (fstT V) j) b := by
    ipra_elim slot.andE₂.andE₂ at j with [hj] using [labelRange,subst_entry]
  ipra_rw [ReplaySource.block_at p F S H Y (unitValues p F H Q b m d z) b m s
    (fstT V) (sndT V) i j hp hi hj,ReplaySource.block_at p F S K Y (unitValues p F K Q b m d z)
    b m s (fstT V) (sndT V) i j hp hi hj] using [subst_same]
  exact same_dot labelBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hH hK slot.andE₁ ha row

#print axioms same_dot
#print axioms same_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
