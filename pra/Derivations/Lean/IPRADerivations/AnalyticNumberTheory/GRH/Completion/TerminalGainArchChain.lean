import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLiftFold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

/-! Sum the harmonic jet estimates over the original rank progression
and both place types, at the common denominator of the archimedean price. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchChain

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchScaledJet (jet)
open TerminalGainArchJetRowFold (data subst_data subst_jet)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainArchLiftFold (geometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst finalRank

/-- The same progression starts at rank `k` and adds `5r+1` per lift. -/
def term (rows : PTm 2) (j H k r M L E V x : PTm n) :=
  ap2 (sumF (TerminalGainArchLiftFold.places rows)) H
    (TerminalGainArchLiftFold.pack (finalRank k j r) M L E V (pairT j x))

ipra_subst term [subst_finalRank,TerminalGainArchLiftFold.subst_pack,subst_ap2]

def pack (H k r M L E V x : PTm n) := pairT (pairT H (pairT k r)) (data M L E V x)

ipra_subst pack [subst_data]

private def atLift (rows : PTm 2) (j y : PTm n) :=
  let z := sndT y
  let q := fstT y
  term rows j (fstT q) (fstT (sndT q)) (sndT (sndT q)) (fstT z) (fstT (sndT z))
    (fstT (sndT (sndT z))) (fstT (sndT (sndT (sndT z)))) (sndT (sndT (sndT (sndT z))))

ipra_subst atLift [subst_term,subst_ap2]

def lifts (rows : PTm 2) : PTm 2 := atLift rows (var 0) (var 1)

theorem read (rows : PTm 2) (j H k r M L E V x : PTm n) :
    Γ ⊢[PRAAx] inst2 (lifts rows) j (pack H k r M L E V x) ≐ term rows j H k r M L E V x := by
  ipra_eval [lifts,subst_atLift]
  dsimp only [atLift,term,pack,data]
  ipra_pair_simp

def shape (rows : PTm 2) (m H x k r a w e g : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    geometry rows (Syn.shift H) (pairT (var 0) (Syn.shift x)) (Syn.shift k)
      (finalRank (Syn.shift k) (var 0) (Syn.shift r)) (Syn.shift a) (Syn.shift w) (Syn.shift e) (Syn.shift g))

/-- Sum a single type of place over the complete lift sequence. -/
theorem chain (rows : PTm 2) (m H M L E V b k r a w off x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b) (hk : Γ ⊢[PRAAx] le one k)
    (hg : Γ ⊢[PRAAx] le one (pw r (num 8)*pw r (num 8)))
    (boxes : let g := pw r (num 8)*pw r (num 8)
      Γ ⊢[PRAAx] le (a+(b+off+g)) (pw b two) ⋏ le (w+g) (pw b two) ⋏ le g (pw b two))
    (paid : let B := pw b two; Γ ⊢[PRAAx] le (M*(fact B*pw B B)) L)
    (prices : let F := fact L; let A := logNum M F b
      Γ ⊢[PRAAx] le (two*E*A+V+num 4*E*quo F M) (num 30*E*A))
    (geo : let g := pw r (num 8)*pw r (num 8)
      Γ ⊢[PRAAx] shape rows m H x k r a w (b+off+g) g) :
    let T := finalRank k m r
    let g := pw r (num 8)*pw r (num 8)
    let J := jet M L E V
    let A := logNum M (fact L) b
    Γ ⊢[PRAAx] le (ap2 (sumF (lifts rows)) m (pack H k r M L E V x))
      (m*(H*(J a+k*J w+(b+off+T*g)*(num 30*E*A)))) := by
  intro T g J A
  apply sum_le_uniform_bound
  ipra_enter [hi] with [hM,hb,hk,hg,boxes,paid,prices]
    using [T,g,J,A,subst_finalRank,subst_pack,subst_jet,fact,logNum,S,subst_ap2]
  ipra_scope i sh Δ shifting [M,L,E,V,b,k,r,m,H,a,w,off,x]
  let N := finalRank k' i r'
  let g' := pw r' (num 8)*pw r' (num 8)
  have hN : Δ ⊢[PRAAx] le k' N := le_add_right _ _
  have size : Δ ⊢[PRAAx] le N (finalRank k' m' r') :=
    add_le_add_left _ (mul_le_mul_right _ (le_trans (le_succ_self i) hi))
  have here := geo.allOpen.wk.impE hi
  have shiftGap : Syn.shift (pw r (num 8)*pw r (num 8)) = g' := by
    simp only [g',r',Syn.shift,PTm.subst_mul,pw,subst_ap2,PTm.subst_num]
  rw [show Syn.shift (b+off+pw r (num 8)*pw r (num 8)) = b'+off'+g' by
    simp only [b',off',g',r',Syn.shift,PTm.subst_add,PTm.subst_mul,pw,subst_ap2,PTm.subst_num], shiftGap] at here
  exact le_congr (read rows i H' k' r' M' L' E' V' x').eqSymm (.eqRefl _)
    (TerminalGainArchLiftFold.lift rows H' M' L' E' V' b' k' N (finalRank k' m' r') a' w' off' g' (pairT i x')
      hM hb hk hN size hg boxes.andE₁ boxes.andE₂.andE₁ boxes.andE₂.andE₂ paid prices here)

#print axioms chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchChain
