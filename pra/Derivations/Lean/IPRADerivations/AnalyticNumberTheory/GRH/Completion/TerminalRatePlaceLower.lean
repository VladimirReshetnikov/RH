import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetLower

/-! At one place of one lift, the first row pays both the excess and
its copy of the weight. The next k−1 rows each pay another copy. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRatePlaceLower

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open TerminalGainArchDiagramPrograms (input rows subst_input subst_byType)
open TerminalGainArchJetRowFold (cost data subst_data subst_jet)
open TerminalGainArchScaledJet (jet)
open TerminalRateJetLower (covered combined mono)
open private byType from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms
open private read from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchJetRowFold

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem boxes (excess heavy : Bool) (k r a b w j τ i : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (hk : Γ ⊢[PRAAx] le k (succ r))
    (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] le (eqb i zero*byType excess a zero+byType heavy b w)
      (inst2 (rows excess heavy) i (pairT τ (pairT j (input k r a b w)))) :=
  le_congr (.eqRefl _) (TerminalGainArchDiagramPrograms.read excess heavy i τ j k r a b w).eqSymm
    (covered _ _ _ _ _ _ hr hk hi)

private theorem middle (excess heavy : Bool) (k r a b w j τ i M L E V : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (hk : Γ ⊢[PRAAx] le k (succ r))
    (hi : Γ ⊢[PRAAx] lt i k) :
    let x := pairT τ (pairT j (input k r a b w))
    Γ ⊢[PRAAx] le (jet M L E V (byType heavy b w))
      (inst2 (cost (rows excess heavy)) i (data M L E V x)) := by
  intro x
  have len := le_trans (le_add_left _ _) (boxes excess heavy k r a b w j τ i hr hk hi)
  exact le_congr (.eqRefl _) (read _ _ _ _ _ _ _).eqSymm (mono M L E V _ _ len)

theorem place (excess heavy : Bool) (k r a b w j τ N M L E V : PTm n)
    (hr : Γ ⊢[PRAAx] le (num 4) r) (hk : Γ ⊢[PRAAx] le k (succ r))
    (pos : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le k N)
    (hM : Γ ⊢[PRAAx] le one M)
    (paid : Γ ⊢[PRAAx] le (M*(fact (byType excess a zero)*fact (byType heavy b w))) L) :
    let x := pairT τ (pairT j (input k r a b w))
    Γ ⊢[PRAAx] le (jet M L E V (byType excess a zero)+k*jet M L E V (byType heavy b w))
      (ap2 (sumF (cost (rows excess heavy))) N (data M L E V x)) := by
  intro x
  let f := cost (rows excess heavy)
  let y := data M L E V x
  let R := monus k one
  let H := monus N k
  let A := byType excess a zero
  let W := byType heavy b w
  have first : Γ ⊢[PRAAx] le (A+W) (inst2 (rows excess heavy) zero x) :=
    le_congr (congrAdd ((congrMul (eqb_of_eq (.eqRefl zero)) (.eqRefl A)).eqTrans (one_mul A))
      (.eqRefl _)) (.eqRefl _) (boxes excess heavy k r a b w j τ zero hr hk pos)
  have start := le_congr (.eqRefl _) ((sum_singleton f y).eqTrans
    (read (rows excess heavy) M L E V x zero)).eqSymm (combined M L E V A W _ hM paid first)
  have rest : Γ ⊢[PRAAx] le (R*jet M L E V W) (ap2 (sumF (offB f)) R (pairT one y)) := by
    apply uniform_bound_le_sum
    ipra_enter [hi] with [hr,hk,pos] using [R,W,y,x,subst_jet,subst_byType,subst_data,subst_input]
    ipra_scope i sh Δ shifting [k,r,a,b,w,j,τ,M,L,E,V]
    have slot : Δ ⊢[PRAAx] lt (one+i) k' :=
      le_congr (add_succ one i) (eq_add_of_le pos).eqSymm (add_le_add_left one hi)
    exact le_congr (.eqRefl _) (inst2_offB_pair f i one _).eqSymm
      (middle excess heavy k' r' a' b' w' j' τ' (one+i) M' L' E' V' hr hk slot)
  have split := (congrAp2 (sumF f) ((eq_add_of_le hN).eqTrans (congrAdd
    (eq_add_of_le pos) (.eqRefl H))) (.eqRefl y)).eqTrans (sum_split₃ f one R H y)
  have price : Γ ⊢[PRAAx] jet M L E V A+k*jet M L E V W ≐
      jet M L E V A+jet M L E V W+R*jet M L E V W := by
    ipra_lc [R] natEq (congrMul (eq_add_of_le pos) (.eqRefl (jet M L E V W)))
  exact le_congr price.eqSymm split.eqSymm (le_trans (add_le_add₂ start rest) (le_add_right _ _))

#print axioms place

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRatePlaceLower
