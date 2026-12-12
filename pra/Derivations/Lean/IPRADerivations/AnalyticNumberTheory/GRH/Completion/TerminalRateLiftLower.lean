import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRatePlaceLower

/-! Every lift contributes at least the given place count times the
main price, for each choice of excess and weight type. -/

set_option autoImplicit false
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLiftLower

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalGainArchChain (lifts pack subst_pack)
open TerminalGainArchDiagramPrograms (input rows subst_input subst_byType)
open TerminalGainArchJetRowFold (subst_jet)
open TerminalGainArchLiftFold (places)
open TerminalGainArchScaledJet (jet)
open private byType from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem lift (excess heavy : Bool) (H k r a b w j M L E V : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (hk : Γ ⊢[PRAAx] le k (succ r))
    (pos : Γ ⊢[PRAAx] le one k) (hM : Γ ⊢[PRAAx] le one M)
    (paid : Γ ⊢[PRAAx] le (M*(fact (byType excess a zero)*fact (byType heavy b w))) L) :
    Γ ⊢[PRAAx] le (H*(jet M L E V (byType excess a zero)+k*jet M L E V (byType heavy b w)))
      (TerminalGainArchChain.term (rows excess heavy) j H k r M L E V (input k r a b w)) := by
  unfold TerminalGainArchChain.term
  apply uniform_bound_le_sum
  ipra_enter [_hi] with [hr,hk,pos,hM,paid] using [subst_jet,subst_byType,subst_input,
    TerminalGainArchLiftFold.subst_pack,TerminalGainArchChain.subst_finalRank,fact,subst_ap2]
  ipra_scope τ sh Δ shifting [k,r,a,b,w,j,M,L,E,V]
  let N := TerminalGainArchRowReserve.finalRank k' j' r'
  exact le_congr (.eqRefl _) (TerminalGainArchLiftFold.read _ _ _ _ _ _ _ _).eqSymm
    (TerminalRatePlaceLower.place excess heavy k' r' a' b' w' j' τ N M' L' E' V'
      hr hk pos (le_add_right _ _) hM paid)

theorem chain (excess heavy : Bool) (m H k r a b w M L E V : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (hk : Γ ⊢[PRAAx] le k (succ r))
    (pos : Γ ⊢[PRAAx] le one k) (hM : Γ ⊢[PRAAx] le one M)
    (paid : Γ ⊢[PRAAx] le (M*(fact (byType excess a zero)*fact (byType heavy b w))) L) :
    Γ ⊢[PRAAx] le (m*(H*(jet M L E V (byType excess a zero)+k*jet M L E V (byType heavy b w))))
      (ap2 (sumF (lifts (rows excess heavy))) m (pack H k r M L E V (input k r a b w))) := by
  apply uniform_bound_le_sum
  ipra_enter [_hi] with [hr,hk,pos,hM,paid] using [subst_jet,subst_byType,subst_input,subst_pack,fact,subst_ap2]
  ipra_scope j sh Δ shifting [H,k,r,a,b,w,M,L,E,V]
  exact le_congr (.eqRefl _) (TerminalGainArchChain.read _ _ _ _ _ _ _ _ _ _).eqSymm
    (lift excess heavy H' k' r' a' b' w' j M' L' E' V' hr hk pos hM paid)

#print axioms chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLiftLower
