import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLiftDiagrams

/-! The same closed row formula applies independently to the excess and weight types.
Use it directly as the finite row program in the cofinal chain bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchDiagramPrograms

open_ipra
open TerminalGainArchLiftDiagrams (size subst_size)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainArchChain (shape subst_finalRank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def byType (selected : Bool) (a b : PTm n) := if selected then a else b

def input (k r a b w : PTm n) := pairT k (pairT r (pairT a (pairT b w)))

ipra_subst input

theorem subst_byType {m : ℕ} (σ : Fin n → PTm m) (selected : Bool) (a b : PTm n) :
    Syn.subst σ (byType selected a b) = byType selected (Syn.subst σ a) (Syn.subst σ b) := by
  cases selected <;> rfl

private def term (excess heavy : Bool) (i y : PTm n) :=
  let z := sndT (sndT y)
  let tail := sndT (sndT z)
  size (fstT z) (fstT (sndT z)) (byType excess (fstT tail) zero)
    (byType heavy (fstT (sndT tail)) (sndT (sndT tail))) (fstT (sndT y)) i

ipra_subst term [subst_byType,subst_size,subst_ap2]

def rows (excess heavy : Bool) : PTm 2 := term excess heavy (var 0) (var 1)

/-- The encoded row keeps its actual lift and row indices. -/
theorem read (excess heavy : Bool) (i τ j k r a b w : PTm n) :
    Γ ⊢[PRAAx] inst2 (rows excess heavy) i (pairT τ (pairT j (input k r a b w))) ≐
      size k r (byType excess a zero) (byType heavy b w) j i := by
  ipra_eval [rows,subst_term]
  cases excess <;> cases heavy <;> dsimp only [term,byType,input] <;> ipra_pair_simp

private theorem weight_bound (heavy : Bool) (b w : PTm n) :
    Γ ⊢[PRAAx] le (byType heavy b w) (b+w) := by
  cases heavy
  · exact le_add_left _ _
  · exact le_add_right _ _

private theorem at_place (excess heavy : Bool) (m k r a b w j τ : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hj : Γ ⊢[PRAAx] le j m)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    let g := pw r (num 8)*pw r (num 8)
    Γ ⊢[PRAAx] TerminalGainArchJetRowFold.lengths (rows excess heavy) (pairT τ (pairT j (input k r a b w)))
      k (finalRank k j r) (byType excess a zero) (byType heavy b w) (b+w+g) g := by
  intro g
  unfold TerminalGainArchJetRowFold.lengths
  ipra_split!
  · have main := TerminalGainArchLiftDiagrams.first k r (byType excess a zero) (byType heavy b w) m j hj gap
    refine le_congr (read excess heavy zero τ j k r a b w).eqSymm (.eqRefl _) (le_trans main ?_)
    ipra_le! with [weight_bound (Γ := Γ) heavy b w] using [g]
  · ipra_enter [_inside] with [hj,gap] using [g,subst_input,subst_byType,subst_finalRank,subst_ap2]
    ipra_scope i sh Δ shifting [m,k,r,a,b,w,j,τ]
    have hi : Δ ⊢[PRAAx] le one (one+i) := le_add_right _ _
    exact le_congr (read excess heavy (one+i) τ' j' k' r' a' b' w').eqSymm (.eqRefl _)
      (TerminalGainArchLiftDiagrams.middle k' r' (byType excess a' zero) (byType heavy b' w') m' j' (one+i) hj hi gap)
  · ipra_enter [_inside] with [hk,hj,gap] using [g,subst_input,subst_byType,subst_finalRank,subst_ap2]
    ipra_scope i sh Δ shifting [m,k,r,a,b,w,j,τ]
    have hi : Δ ⊢[PRAAx] le k' (k'+i) := le_add_right _ _
    exact le_congr (read excess heavy (k'+i) τ' j' k' r' a' b' w').eqSymm (.eqRefl _)
      (TerminalGainArchLiftDiagrams.tail k' r' (byType excess a' zero) (byType heavy b' w') m' j' (k'+i) hk hj hi gap)

private theorem at_lift (excess heavy : Bool) (m H k r a b w j : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hj : Γ ⊢[PRAAx] le j m)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    let g := pw r (num 8)*pw r (num 8)
    Γ ⊢[PRAAx] TerminalGainArchLiftFold.geometry (rows excess heavy) H (pairT j (input k r a b w))
      k (finalRank k j r) (byType excess a zero) (byType heavy b w) (b+w+g) g := by
  intro g
  unfold TerminalGainArchLiftFold.geometry
  ipra_enter [_inside] with [hk,hj,gap] using [g,subst_input,subst_byType,subst_finalRank,subst_ap2]
  exact at_place excess heavy (Syn.shift m) (Syn.shift k) (Syn.shift r) (Syn.shift a) (Syn.shift b) (Syn.shift w)
    (Syn.shift j) (var 0) hk hj gap

/-- Pointwise bounds for the actual rows, across every lift and every place
of the requested type. Only the elementary half-gap budget is needed. -/
theorem shape_at (excess heavy : Bool) (m H k r a b w : PTm n)
    (hk : Γ ⊢[PRAAx] le one k)
    (gap : Γ ⊢[PRAAx] le ((num 3+two*m)*pw r (num 8)) (pw r (num 8)*pw r (num 8))) :
    let g := pw r (num 8)*pw r (num 8)
    Γ ⊢[PRAAx] shape (rows excess heavy) m H (input k r a b w) k r (byType excess a zero)
      (byType heavy b w) (b+w+g) g := by
  intro g
  unfold shape
  ipra_enter [hj] with [hk,gap] using [g,subst_input,subst_byType,subst_finalRank,subst_ap2]
  exact at_lift excess heavy (Syn.shift m) (Syn.shift H) (Syn.shift k) (Syn.shift r) (Syn.shift a) (Syn.shift b)
    (Syn.shift w) (var 0) hk (le_of_lt hj) gap

#print axioms shape_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchDiagramPrograms
