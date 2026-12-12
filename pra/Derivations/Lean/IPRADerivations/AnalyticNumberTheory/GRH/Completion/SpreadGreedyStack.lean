import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslateStack
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyGram

/-! Select the translates by their actual free-column counts. The
geometric input for each visited prefix contains only estimates for
individual translates and correlations. All rank statements follow
from the same matrix of translated columns. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedyStack

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadGreedySequence (chosen append history ranks)
open SpreadGreedyGram (observations step)
open SpreadGramPreimage (near)
open SpreadGramCovariance (covariance)
open SpreadTranslateStack (spanRank preimage subst_spanRank subst_preimage)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def datum (a d v s z : PTm n) := pairT a (pairT d (pairT v (pairT s z)))

def target (y : PTm n) := fstT (sndT (sndT y))

def domain (y : PTm n) := fstT (sndT (sndT (sndT y)))

ipra_subst datum
ipra_subst target
ipra_subst domain

theorem fields (a d v s z : PTm n) :
    let y := datum a d v s z
    Γ ⊢[PRAAx] (fstT y ≐ a) ⋏ (fstT (sndT y) ≐ d) ⋏ (target y ≐ v) ⋏ (domain y ≐ s) := by
  intro y
  have h : Γ ⊢[PRAAx] sndT y ≐ pairT d (pairT v (pairT s z)) := snd_pair _ _
  exact .andI (fst_pair _ _) (.andI h.fstE (.andI h.sndE.fstE h.sndE.sndE.fstE))

def rankBody (f : PTm 3) : PTm 2 :=
  spanRank f (var 0) (target (var 1)) (domain (var 1)) (var 1)

def score (f : PTm 3) : PTm 2 :=
  let y := sndT (var 1)
  preimage f (fstT (var 1)) (var 0) (target y) (domain y) y

theorem read_rank (f : PTm 3) (c y : PTm n) :
    inst2 (rankBody f) c y = spanRank f c (target y) (domain y) y := by
  change Syn.subst ![c,y] (rankBody f) = _
  simp only [rankBody,subst_spanRank,subst_target,subst_domain,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem read_score (f : PTm 3) (c g y : PTm n) :
    Γ ⊢[PRAAx] inst2 (score f) g (pairT c y) ≐ preimage f c g (target y) (domain y) y := by
  change Γ ⊢[PRAAx] Syn.subst ![g,pairT c y] (score f) ≐ _
  simp only [score,subst_preimage,subst_fstT,subst_sndT,subst_target,subst_domain,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair c y,snd_pair c y] using [subst_preimage,subst_target,subst_domain]

theorem initial (f : PTm 3) (y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rankBody f) zero y ≐ zero := by
  rw [read_rank]
  exact SpreadTranslateStack.start _ _ _ _

theorem capacity (f : PTm 3) (k v y : PTm n) (hv : Γ ⊢[PRAAx] target y ≐ v) :
    Γ ⊢[PRAAx] le (inst2 (ranks (score f) (rankBody f)) k y) v := by
  rw [SpreadGreedySequence.read,read_rank]
  exact le_congr (.eqRefl _) hv (SpreadTranslateStack.bound _ _ _ _ _)

theorem increment (f : PTm 3) (s c y : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hd : Γ ⊢[PRAAx] domain y ≐ s) :
    let r := inst2 (rankBody f) c y
    let r' := inst2 (rankBody f) (append (score f) c y) y
    let q := inst2 (score f) (chosen (score f) c y) (pairT c y)
    Γ ⊢[PRAAx] le r r' ⋏ (r'+q ≐ r+s) := by
  dsimp only
  rw [read_rank,read_rank]
  have h := SpreadTranslateStack.update f c (chosen (score f) c y) (target y) (domain y) y
    (le_congr (.eqRefl _) hd.eqSymm hs)
  exact .andI h.andE₁ ((congrAdd (.eqRefl _) (read_score _ _ _ _)).eqTrans
    (h.andE₂.eqTrans (congrAdd (.eqRefl _) hd)))

def localEstimates (X : Coordinates) (f : PTm 3) (B p inv : PTm 2)
    (E v d A H L c y : PTm n) : Fm PTm n :=
  let r := inst2 (rankBody f) c y
  let g := succ (fstT y)
  lt ((E+one)*r) (E*v) ⟶ near X (score f) g r d A H (pairT c y) ⋏
    covariance X B p inv g d L (pairT c y) y

def estimates (X : Coordinates) (f : PTm 3) (B p inv : PTm 2)
    (K E v d A H L y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ localEstimates X f B p inv (Syn.shift E) (Syn.shift v)
    (Syn.shift d) (Syn.shift A) (Syn.shift H) (Syn.shift L)
    (history (score f) (var 0) (Syn.shift y)) (Syn.shift y))

theorem observed (X : Coordinates) (f : PTm 3) (B p inv : PTm 2)
    (K E v d s A H L y : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hd : Γ ⊢[PRAAx] domain y ≐ s)
    (hs : Γ ⊢[PRAAx] le one s)
    (geom : Γ ⊢[PRAAx] estimates X f B p inv K E v d A H L y) :
    Γ ⊢[PRAAx] observations X (score f) (rankBody f) B p inv K E v d s A H L y := by
  unfold observations
  ipra_enter with [hv,hd,hs] using [subst_target,subst_domain]
  have h := increment f _ (history (score f) (var 0) (Syn.shift y)) _ hs hd
  refine .andI (.impI (capacity f _ _ _ hv.wk)) (.impI ?_)
  exact .andI h.andE₁.wk (.andI h.andE₂.wk (geom.allOpen.wk.impE Prf.hyp0))

#print axioms observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGreedyStack
