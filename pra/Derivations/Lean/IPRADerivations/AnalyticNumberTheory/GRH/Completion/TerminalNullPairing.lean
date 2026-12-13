import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIdentityRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdge

/-! On the actual table, a shortfall can occur only opposite a singleton. Then the pairing test on the other side vanishes in the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rowPrice (p D S Y h L B i : PTm n) :=
  entry (commonCosts p D S (formTable (packet p D S) Y h L) h L B) i
ipra_subst rowPrice [subst_commonCosts,subst_formTable,subst_packet,subst_entry]

def pairingNull (p D S Y h L B i u : PTm n) :=
  let P := packet p D S
  let A := formTable P Y h L
  nullAt P (tensor p D) (commonBasis p D S A h L B) A h L i u zero
ipra_subst pairingNull [subst_nullAt,subst_commonBasis,subst_formTable,subst_packet,subst_tensor]

theorem paid_or_pairing (p D S J e M M' K K' N I R Y h L B i u Y' h' L' B' i' u' : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le e J)
    (hr : Γ ⊢[PRAAx] le (pw p J) R)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u L)
    (hi' : Γ ⊢[PRAAx] lt i' h') (hu' : Γ ⊢[PRAAx] lt u' L')
    (src : Γ ⊢[PRAAx] entry B u ≐ sourceBlock p J e M M' K K' N h)
    (dst : Γ ⊢[PRAAx] entry B' u' ≐ partnerBlock p J e M M' K K' N h') :
    Γ ⊢[PRAAx] paid p J e M M' I R h h' (rowPrice p D S Y h L B i) (rowPrice p D S Y' h' L' B' i') ⋎
      (pairingNull p D S Y' h' L' B' i' u' ⋏ h ≐ one) ⋎ (pairingNull p D S Y h L B i u ⋏ h' ≐ one) := by
  let P := packet p D S
  let A := formTable P Y h L
  let A' := formTable P Y' h' L'
  have edge := common_edge p D S J e M M' K K' N I R A h L B i u A' h' L' B' i' u' hp hD he hr
    (lt_of_le_of_lt (zero_le _) hi) hi hu (lt_of_le_of_lt (zero_le _) hi') hi' hu' src dst
  have left := coordinate_impossible p D S Y h L B i u hp hD hi hu
  have right := coordinate_impossible p D S Y' h' L' B' i' u' hp hD hi' hu'
  dsimp only [covered] at edge
  ipra_rcases edge as cost | a | b | c | d with [left,right]
  · exact .orI₁ cost
  · exact .orI₂ (.orI₁ a)
  · exact .botE _ (right.impE b)
  · exact .orI₂ (.orI₂ c)
  · exact .botE _ (left.impE d)

#print axioms paid_or_pairing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
