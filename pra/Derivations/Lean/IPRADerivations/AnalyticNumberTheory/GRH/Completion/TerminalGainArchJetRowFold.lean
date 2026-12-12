import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchScaledJet
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.EvalTactics

/-! The rows of each lift have a distinguished first term, an initial
block of the place weight, and a remaining block consisting only of slack.
Fold the finite harmonic jet price over these three ranges. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetRowFold

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.Analysis.RationalCofactorMinorBounds (factorial_mono)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainArchScaledJet (jet)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst jet [logNum,S,fact,subst_ap2]

def data (M L E V x : PTm n) := pairT M (pairT L (pairT E (pairT V x)))

private abbrev arg (x : PTm n) := sndT (sndT (sndT (sndT x)))

private def atRow (rows : PTm 2) (i y : PTm n) :=
  jet (fstT y) (fstT (sndT y)) (fstT (sndT (sndT y))) (fstT (sndT (sndT (sndT y))))
    (inst2 rows i (arg y))

ipra_subst atRow [subst_jet,subst_inst2,arg,subst_ap2]

def cost (rows : PTm 2) : PTm 2 := atRow rows (var 0) (var 1)

ipra_subst data

private theorem read (rows : PTm 2) (M L E V x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (cost rows) i (data M L E V x) ≐ jet M L E V (inst2 rows i x) := by
  ipra_eval [cost,subst_atRow]
  dsimp only [atRow,arg,data]
  ipra_pair_simp

private theorem zero_cost (M L E V : PTm n) : Γ ⊢[PRAAx] jet M L E V zero ≐ zero := by
  have same : Γ ⊢[PRAAx] logNum M (fact L) (fact zero) ≐ zero := by
    have eq : Γ ⊢[PRAAx] M*fact zero ≐ M := (congrMul (.eqRefl _) (fact_zero zero)).eqTrans (Common.mul_one_right M)
    unfold logNum
    exact (congrMonus (congrAp2 _ eq (.eqRefl _)) (.eqRefl _)).eqTrans (monus_self _)
  unfold jet
  ipra_lc natEq (congrMul (.eqRefl E) same)

private theorem paid_at (M L b r e : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (small : Γ ⊢[PRAAx] le (r+e) (pw b two))
    (paid : let B := pw b two; Γ ⊢[PRAAx] le (M*(fact B*pw B B)) L) :
    Γ ⊢[PRAAx] le (M*(fact r*pw (pw b two) e)) L := by
  let B := pw b two
  have hr := le_trans (le_add_right r e) small
  have he := le_trans (le_add_left e r) small
  exact le_trans (mul_le_mul_left M (Common.mul_le_mul (factorial_mono r B hr)
    (pw_le_pw_exp (pw_one_le hb two) he))) paid

/-- Prefix box counts for the distinguished row, the first `k−1` ordinary rows,
and the later rows at one place. -/
def lengths (rows : PTm 2) (x k N a w e g : PTm n) : Fm PTm n :=
  le (inst2 rows zero x) (a+e) ⋏
  .all (lt (var 0) (Syn.shift (monus k one)) ⟶
    le (inst2 rows (one+var 0) (Syn.shift x)) (Syn.shift (w+g))) ⋏
  .all (lt (var 0) (Syn.shift (monus N k)) ⟶
    le (inst2 rows (Syn.shift k+var 0) (Syn.shift x)) (Syn.shift g))

/-- Sum actual row prices at one place. The distinguished row pays its own
main length and all the remaining slack is linear in the box count. -/
theorem place (rows : PTm 2) (M L E V b k N a w e g x : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hb : Γ ⊢[PRAAx] le one b)
    (hk : Γ ⊢[PRAAx] le one k) (hN : Γ ⊢[PRAAx] le k N)
    (he : Γ ⊢[PRAAx] le one e) (hg : Γ ⊢[PRAAx] le one g)
    (firstBox : Γ ⊢[PRAAx] le (a+e) (pw b two))
    (middleBox : Γ ⊢[PRAAx] le (w+g) (pw b two))
    (lastBox : Γ ⊢[PRAAx] le g (pw b two))
    (paid : let B := pw b two; Γ ⊢[PRAAx] le (M*(fact B*pw B B)) L)
    (prices : let F := fact L; let A := logNum M F b
      Γ ⊢[PRAAx] le (two*E*A+V+num 4*E*quo F M) (num 30*E*A))
    (shape : Γ ⊢[PRAAx] lengths rows x k N a w e g) :
    Γ ⊢[PRAAx] le (ap2 (sumF (cost rows)) N (data M L E V x))
      (jet M L E V a+monus k one*jet M L E V w+
        (e+monus N one*g)*(num 30*E*logNum M (fact L) b)) := by
  have middle := shape.andE₂.andE₁
  have remain := shape.andE₂.andE₂
  let C := num 30*E*logNum M (fact L) b
  let y := data M L E V x
  let f := cost rows
  let R := monus k one
  let H := monus N k
  have E₁ := eq_add_of_le hk
  have E₂ := eq_add_of_le hN
  have first := TerminalGainArchScaledJet.row (inst2 rows zero x) a e b M L E V hM hb he
    shape.andE₁ firstBox (paid_at M L b a e hb firstBox paid) prices
  have start := le_congr ((sum_singleton f y).eqTrans (read rows M L E V x zero)).eqSymm (.eqRefl _)
    first
  have pm := paid_at M L b w g hb middleBox paid
  have next : Γ ⊢[PRAAx] le (ap2 (sumF (offB f)) R (pairT one y))
      (R*(jet M L E V w+g*C)) := by
    apply sum_le_uniform_bound
    ipra_enter [hi] with [hM,hb,hg,middleBox,pm,prices] using [y,R,C,subst_data,subst_jet,fact,subst_ap2,logNum,S]
    ipra_scope i sh Δ shifting [M,L,E,V,x,b,w,g]
    have limits := middle.allOpen
    simp only [Syn.shift,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,PTm.subst_add] at limits
    have len := limits.wk.impE hi
    have row := TerminalGainArchScaledJet.row (inst2 rows (one+i) x') w' g' b' M' L' E' V'
      hM hb hg len middleBox pm prices
    exact le_congr ((inst2_offB_pair f i one (data M' L' E' V' x')).eqTrans
      (read rows M' L' E' V' x' (one+i))).eqSymm (.eqRefl _) row
  have gBox : Γ ⊢[PRAAx] le (zero+g) (pw b two) := le_congr (zero_add _).eqSymm (.eqRefl _) lastBox
  have pz := paid_at M L b zero g hb gBox paid
  have tail : Γ ⊢[PRAAx] le (ap2 (sumF (offB f)) H (pairT k y)) (H*g*C) := by
    refine le_congr (.eqRefl _) (by ipra_ring) (sum_le_uniform_bound (L := g*C) _ ?_)
    ipra_enter [hi] with [hM,hb,hg,gBox,pz,prices] using [y,H,C,subst_data,subst_jet,fact,subst_ap2,logNum,S]
    ipra_scope i sh Δ shifting [M,L,E,V,x,b,g,k]
    have limits := remain.allOpen
    simp only [Syn.shift,PTm.subst_monus] at limits
    have len := limits.wk.impE hi
    have row := TerminalGainArchScaledJet.row (inst2 rows (k'+i) x') zero g' b' M' L' E' V'
      hM hb hg (le_congr (.eqRefl _) (zero_add _).eqSymm len) gBox pz prices
    exact le_congr ((inst2_offB_pair f i k' (data M' L' E' V' x')).eqTrans
      (read rows M' L' E' V' x' (k'+i))).eqSymm
      ((congrAdd (zero_cost M' L' E' V') (.eqRefl _)).eqTrans (zero_add _)) row
  have split := (congrAp2 (sumF f) (E₂.eqTrans (congrAdd E₁ (.eqRefl H))) (.eqRefl y)).eqTrans
    ((sum_split₃ f one R H y).eqTrans (congrAdd (.eqRefl _)
      (congrAp2 (sumF (offB f)) (.eqRefl _) (Common.congrPairT E₁.eqSymm (.eqRefl y)))))
  have slots : Γ ⊢[PRAAx] R+H ≐ monus N one := by
    have eq := E₂.eqTrans (congrAdd E₁ (.eqRefl H))
    exact add_left_cancel ((add_assoc _ _ _).eqSymm.eqTrans (eq.eqSymm.eqTrans (eq_add_of_le (le_trans hk hN))))
  exact le_congr split.eqSymm (by ipra_lc [C,R,H] natEq (congrMul (congrMul slots (.eqRefl g)) (.eqRefl C)))
    (add_le_add₂ (add_le_add₂ start next) tail)

#print axioms place

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchJetRowFold
