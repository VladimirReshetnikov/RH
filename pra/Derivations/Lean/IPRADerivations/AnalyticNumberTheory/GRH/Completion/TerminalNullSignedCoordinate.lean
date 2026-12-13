import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedReduction

/-! Sum unreduced signed integers before applying the scalar. The vector
program on the integer side can be any lift of the specified coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_coordinate (w f g : PTm 2) (q c N x y l R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (inst2 w (var 0) (Syn.shift x) ≐ rem (signedWeight (Syn.shift q) (Syn.shift c)
        (numeratorOf (entry (Syn.shift R) (var 0)))) (Syn.shift q)) ⋏
      (rem (entry (inst2 f (var 0) (Syn.shift x)) (Syn.shift l)) (Syn.shift q) ≐
       rem (entry (inst2 g (var 0) (Syn.shift y)) (Syn.shift l)) (Syn.shift q)))) :
    Γ ⊢[PRAAx] weightedCoordinate w f q N x l ≐ rem (signedWeight q c (exactCoordinate g R y l N)) q := by
  apply signed_sum_reduction (coordinateBody w f) (signedBody g) q c N (pairT x l) _ hq
  ipra_enter [hi] with [hq] using [subst_pairT]
  ipra_scope i sh Δ shifting [q,c,x,y,l,R]
  have term := h.allOpen.wk.impE hi
  have pos := Common.pos_of_one_le hq
  refine (congrAp2 remF (coordinate_body_at w f x' i l') (.eqRefl q')).eqTrans ?_
  exact (rem_mul_congr pos (rem_eq_of_eq_rem pos term.andE₁) term.andE₂).eqTrans
    (congrAp2 remF (signed_term_weight g q' c' R' y' l' i) (.eqRefl _))

#print axioms signed_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
