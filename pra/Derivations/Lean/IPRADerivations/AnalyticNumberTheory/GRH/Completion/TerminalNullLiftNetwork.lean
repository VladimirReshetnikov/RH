import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDirections
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIncidenceNetwork

/-! Finite local direction theorem. The total row-weight bound, invertibility and the alternative for every pair of live rows use the same family of matrices. Only the weight comparison uses cleared fractional prices. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def Site.invertibleAt (s : Site n) (p D S H m J N h : PTm n) :=
  let X := liftDet p D S H (s.basisAt p D S m J N h) h
  liftMul p D S H X (liftInverse p D S H X) ≐ unit (liftPacket p D S H)

/-- In the second case all D coordinates are multiples of p in the monic
algebra modulo p^(H+1). In the first case the scaled row prices, including
the neighbor charges, pay the edge directly. -/
theorem network_directions (p D S H m J N U M K A B E r Q s a h h' i j I R : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (perm : Γ ⊢[PRAAx] routes A B Q r) (limited : Γ ⊢[PRAAx] boundedEdges E J r)
    (hs : Γ ⊢[PRAAx] lt s Q) (ha : Γ ⊢[PRAAx] lt a r)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h') :
    let x := siteAt U M K A B E r s
    let y := siteAt U M K A B E r (entry (entry A a) s)
    Γ ⊢[PRAAx] le (networkCosts p D S m J U M K A B E N r Q) (directedFees p J M K A B E N r Q) ⋏
      x.invertibleAt p D S H m J N h ⋏ y.invertibleAt p D S H m J N h' ⋏
      (x.pays y p D S m J N (entry E a) h h' i j I R ⋎
       x.divisible y p D S H m J N (entry E a) h h' i j) := by
  intro x y
  have he : Γ ⊢[PRAAx] le (entry E a) J := by
    ipra_elim limited at a with [ha] using [boundedEdges,subst_entry]
  have cases := paired_directions p D S m J N U M K A B E r Q s a h h' i j I R
    hp hD perm hs ha he hr hi hj
  refine .andI (network_bound p D S m J U M K A B E N r Q hp hD perm limited)
    (.andI (x.lift_unit p D S H m J N h hp hD (lt_of_le_of_lt (zero_le _) hi))
      (.andI (y.lift_unit p D S H m J N h' hp hD (lt_of_le_of_lt (zero_le _) hj)) ?_))
  exact .orE cases (.orI₁ Prf.hyp0) (.orI₂
    (x.lift_pair y p D S H m J N (entry E a) h h' i j hp.wk hD.wk hi.wk hj.wk Prf.hyp0))

#print axioms network_directions

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
