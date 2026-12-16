import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGreedyStack

/-! Greedy selection using a rational projector in fixed coordinates.
The width and target dimension are decoded from the stack data.
The projector denominator may depend on the history. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Probability.Variance (ad)
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (covariance)
open SpreadGreedySequence (history cell rows)
open SpreadGreedyStack (target domain score rankBody capacity increment subst_target subst_domain)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (P : Projector) (X : Coordinates) (D : PTm 2) (f : PTm 3) (B p inv : PTm 2)

private theorem subst_signed_sum {m : ℕ} (σ : Fin n → PTm m) (a : ZB) (N x : PTm n) :
    ZT.subst σ (a.sum N x) = a.sum (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [ZB.sum,ZT.subst,subst_ap2]

ipra_subst realFrobenius [LeanProofs.IPRA.Analysis.SpreadSignedCauchy.dot,subst_signed_sum]
ipra_subst amount [zabs,ad]

def numerator (P : Projector) (X : Coordinates) (D : PTm 2) : PTm 2 :=
  let y : PTm 2 := var 1
  amount P X (target y) (succ (fstT y)*fstT (sndT y)) (pairT (var 0) y) (inst2 D (var 0) y)

theorem read_amount (c y v d : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d) :
    Γ ⊢[PRAAx] inst2 (numerator P X D) c y ≐
      amount P X v (succ (fstT y)*d) (pairT c y) (inst2 D c y) := by
  change Γ ⊢[PRAAx] Syn.subst ![c,y] (numerator P X D) ≐ _
  simp only [numerator,subst_amount,subst_target,PTm.subst_succ,PTm.subst_mul,
    subst_pairT,subst_fstT,subst_sndT,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [hv,hd] using [subst_amount]

def localEstimates (E v d A H c y : PTm n) :=
  let r := inst2 (rankBody f) c y
  let g := succ (fstT y)
  let denom := inst2 D c y
  let x := pairT c y
  lt ((E+one)*r) (E*v) ⟶ le one denom ⋏ le (size P v (g*d) x) (denom*denom*r) ⋏
    near P X (score f) v g d A H denom x ⋏ covariance X B p inv g d v x y

def estimates (K E v d A H y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ localEstimates P X D f B p inv (Syn.shift E) (Syn.shift v)
    (Syn.shift d) (Syn.shift A) (Syn.shift H)
    (history (score f) (var 0) (Syn.shift y)) (Syn.shift y))

theorem cell_of_estimates (E v d s A H V c y : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (hs : Γ ⊢[PRAAx] domain y ≐ s) (vpos : Γ ⊢[PRAAx] le one v)
    (dpos : Γ ⊢[PRAAx] le one d) (spos : Γ ⊢[PRAAx] le one s)
    (ref : Γ ⊢[PRAAx] le (ap2 (sumF B) (d*(succ (fstT y)*d)) y) V)
    (h : Γ ⊢[PRAAx] localEstimates P X D f B p inv E v d A H c y) :
    Γ ⊢[PRAAx] cell (score f) (rankBody f) (numerator P X D) E v d s A H V c y := by
  ipra_rcases increment f s c y spos hs as ⟨rise,rank⟩
  unfold cell
  refine .andI ?_ (.andI rank (.impI ?_))
  · ipra_le sl rise with natEq rank
  · ipra_rcases h.wk.impE Prf.hyp0 as ⟨pos,proj,localBound,cov⟩
    have fit := Common.pos_mul (Common.succ_pos (fstT y)) (Common.pos_of_one_le dpos)
    ipra_rw [read_amount P X D c y v d hv.wk hd.wk]
    exact .andI (lower P X _ _ _ _ _ _ _ _ pos localBound)
      (upper P X B p inv _ _ _ _ _ _ _ _ pos (Common.pos_of_one_le vpos.wk) fit.wk proj ref.wk cov)

theorem greedy (K E v d s A H V y : PTm n)
    (hv : Γ ⊢[PRAAx] target y ≐ v) (hd : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (hs : Γ ⊢[PRAAx] domain y ≐ s) (vpos : Γ ⊢[PRAAx] le one v)
    (dpos : Γ ⊢[PRAAx] le one d) (spos : Γ ⊢[PRAAx] le one s)
    (ref : Γ ⊢[PRAAx] le (ap2 (sumF B) (d*(succ (fstT y)*d)) y) V)
    (h : Γ ⊢[PRAAx] estimates P X D f B p inv K E v d A H y) :
    Γ ⊢[PRAAx] rows (score f) (rankBody f) (numerator P X D) K E v d s A H V y := by
  unfold rows
  ipra_enter with [hv,hd,hs,vpos,dpos,spos,ref] using [subst_target,subst_domain]
  refine .andI (.impI (capacity f _ _ _ hv.wk)) (.impI ?_)
  exact cell_of_estimates P X D f B p inv _ _ _ _ _ _ _ _ _
    hv.wk hd.wk hs.wk vpos.wk dpos.wk spos.wk ref.wk (h.allOpen.wk.impE Prf.hyp0)

#print axioms greedy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorGram
