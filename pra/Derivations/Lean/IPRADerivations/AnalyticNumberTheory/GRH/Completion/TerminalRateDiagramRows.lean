import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms

/-! # Length of the rows in the archimedean diagram

Putting zero on the factorial and one on the period reads the actual
number of boxes from the jet program. At each lift just the first row
carries the excess and just the first k rows can carry a place weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows

open_ipra
open TerminalGainArchChain (lifts pack subst_finalRank subst_pack)
open TerminalGainArchDiagramPrograms (rows input subst_input)
open TerminalGainArchJetRowFold (cost data subst_data)
open TerminalGainArchRowReserve (finalRank)
open private byType from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms
open private head_and_middle_cost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLiftDiagrams
open private read from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

def guards (m k r a b w : PTm n) :=
  let g := pw r (num 8)*pw r (num 8)
  le one k ⋏ le w b ⋏ le ((num 3+two*m)*pw r (num 8)) g ⋏
    le (finalRank k m r*g) b ⋏ le (a+(b+w+g)) (pw b two)

ipra_subst guards [subst_finalRank,subst_ap2]

private theorem weights (excess heavy : Bool) (a b w : PTm n) (hw : Γ ⊢[PRAAx] le w b) :
    Γ ⊢[PRAAx] le (byType excess a zero) a ⋏ le (byType heavy b w) b := by
  refine .andI ?_ ?_
  · cases excess <;> first | exact zero_le _ | exact le_refl _
  · cases heavy <;> first | exact hw | exact le_refl _

/-- The factorial horizon can be shared even by the distinguished row. -/
theorem row_guard (excess heavy : Bool) (m k r a b w j τ i : PTm n)
    (ok : Γ ⊢[PRAAx] guards m k r a b w) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] le (inst2 (rows excess heavy) i (pairT τ (pairT j (input k r a b w)))) (pw b two) := by
  have prices := weights excess heavy a b w ok.andE₂.andE₁
  have head := le_congr (.eqRefl _) (one_mul a) (Common.mul_le_mul (Common.eqb_le_one i zero) prices.andE₁)
  have bound := head_and_middle_cost k r (byType excess a zero) (byType heavy b w) m j i hj ok.andE₂.andE₂.andE₁
  refine le_congr (TerminalGainArchDiagramPrograms.read excess heavy i τ j k r a b w).eqSymm
    (.eqRefl _) (le_trans bound (le_trans ?_ ok.andE₂.andE₂.andE₂.andE₂))
  ipra_le! with [head,prices.andE₂]

/-- With prices 0 and 1 the jet records the row length exactly. -/
theorem length_at (ρ : PTm 2) (M L x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (cost ρ) i (data M L zero one x) ≐ inst2 ρ i x := by
  refine (read ρ M L zero one x i).eqTrans ?_
  unfold TerminalGainArchScaledJet.jet
  ipra_ring

private theorem at_row (excess heavy : Bool) (M L k r a b w j τ i : PTm n) :
    let y := pairT τ (pairT j (input k r a b w))
    Γ ⊢[PRAAx] inst2 (cost (rows excess heavy)) i (data M L zero one y) ≐
      TerminalGainArchLiftDiagrams.size k r (byType excess a zero) (byType heavy b w) j i :=
  (length_at _ _ _ _ _).eqTrans (TerminalGainArchDiagramPrograms.read excess heavy i τ j k r a b w)

private theorem place (excess heavy : Bool) (m k r a b w j τ M L : PTm n)
    (ok : Γ ⊢[PRAAx] guards m k r a b w) (hj : Γ ⊢[PRAAx] le j m) :
    let N := finalRank k j r
    let y := data M L zero one (pairT τ (pairT j (input k r a b w)))
    Γ ⊢[PRAAx] le (ap2 (sumF (cost (rows excess heavy))) N y) (a+k*b+b) := by
  intro N y
  let f := cost (rows excess heavy)
  let g := pw r (num 8)*pw r (num 8)
  let R := monus k one
  let H := monus N k
  have hk := ok.andE₁
  have step : Γ ⊢[PRAAx] le k N := le_add_right _ _
  have first := TerminalGainArchLiftDiagrams.first k r (byType excess a zero) (byType heavy b w) m j
    hj ok.andE₂.andE₂.andE₁
  have price := weights excess heavy a b w ok.andE₂.andE₁
  have start : Γ ⊢[PRAAx] le (ap2 (sumF f) one y) (a+b+g) :=
    le_congr ((sum_singleton f y).eqTrans (at_row excess heavy M L k r a b w j τ zero)).eqSymm
      (.eqRefl _) (le_trans first (add_le_add_right g (add_le_add₂ price.andE₁ price.andE₂)))
  have mid : Γ ⊢[PRAAx] le (ap2 (sumF (offB f)) R (pairT one y)) (R*(b+g)) := by
    apply sum_le_uniform_bound
    ipra_enter [_inside] with [ok,hj] using [R,y,g,subst_data,subst_input,subst_guards,subst_ap2]
    ipra_scope i sh Δ shifting [m,k,r,a,b,w,j,τ,M,L]
    have bound := TerminalGainArchLiftDiagrams.middle k' r' (byType excess a' zero)
      (byType heavy b' w') m' j' (one+i) hj (le_add_right _ _) ok.andE₂.andE₂.andE₁
    have hw := (weights excess heavy a' b' w' ok.andE₂.andE₁).andE₂
    exact le_congr ((inst2_offB_pair f i one _).eqTrans
      (at_row excess heavy M' L' k' r' a' b' w' j' τ' (one+i))).eqSymm (.eqRefl _)
      (le_trans bound (add_le_add_right _ hw))
  have tail : Γ ⊢[PRAAx] le (ap2 (sumF (offB f)) H (pairT k y)) (H*g) := by
    apply sum_le_uniform_bound
    ipra_enter [_inside] with [ok,hj] using [H,N,y,g,subst_data,subst_input,subst_guards,subst_finalRank,subst_ap2]
    ipra_scope i sh Δ shifting [m,k,r,a,b,w,j,τ,M,L]
    exact le_congr ((inst2_offB_pair f i k' _).eqTrans
      (at_row excess heavy M' L' k' r' a' b' w' j' τ' (k'+i))).eqSymm (.eqRefl _)
      (TerminalGainArchLiftDiagrams.tail k' r' _ _ m' j' (k'+i) ok.andE₁ hj
        (le_add_right _ _) ok.andE₂.andE₂.andE₁)
  have e₁ := eq_add_of_le hk
  have e₂ := eq_add_of_le step
  have split := (congrAp2 (sumF f) (e₂.eqTrans (congrAdd e₁ (.eqRefl H))) (.eqRefl y)).eqTrans
    ((sum_split₃ f one R H y).eqTrans (congrAdd (.eqRefl _)
      (congrAp2 (sumF (offB f)) (.eqRefl _) (Common.congrPairT e₁.eqSymm (.eqRefl y)))))
  have count : Γ ⊢[PRAAx] a+b+g+R*(b+g)+H*g ≐ a+k*b+N*g := by
    ipra_lc [R,H] -𝔞 (b+g)*natEq e₁ - 𝔞 g*natEq e₂
  have slack := le_trans (mul_le_mul_right g (add_le_add_left k (mul_le_mul_right (num 5*r+one) hj)))
    ok.andE₂.andE₂.andE₂.andE₁
  exact le_trans (le_congr split.eqSymm count (add_le_add₂ (add_le_add₂ start mid) tail))
    (add_le_add_left _ slack)

private theorem lift (excess heavy : Bool) (m H k r a b w j M L : PTm n)
    (ok : Γ ⊢[PRAAx] guards m k r a b w) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] le (TerminalGainArchChain.term (rows excess heavy) j H k r M L zero one (input k r a b w))
      (H*(a+k*b+b)) := by
  unfold TerminalGainArchChain.term
  apply sum_le_uniform_bound
  ipra_enter [_inside] with [ok,hj] using [subst_input,subst_guards,TerminalGainArchLiftFold.subst_pack,subst_finalRank]
  ipra_scope τ sh Δ shifting [m,k,r,a,b,w,j,M,L]
  exact le_congr (TerminalGainArchLiftFold.read _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
    (place excess heavy m' k' r' a' b' w' j' τ M' L' ok hj)

theorem block (excess heavy : Bool) (m H k r a b w M L : PTm n)
    (ok : Γ ⊢[PRAAx] guards m k r a b w) :
    Γ ⊢[PRAAx] le (ap2 (sumF (lifts (rows excess heavy))) m (pack H k r M L zero one (input k r a b w)))
      (m*(H*(a+k*b+b))) := by
  apply sum_le_uniform_bound
  ipra_enter [hj] with [ok] using [subst_input,subst_guards,subst_pack]
  ipra_scope j sh Δ shifting [m,H,k,r,a,b,w,M,L]
  exact le_congr (TerminalGainArchChain.read _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
    (lift excess heavy m' H' k' r' a' b' w' j M' L' ok (le_of_lt hj))

#print axioms row_guard
#print axioms block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramRows
