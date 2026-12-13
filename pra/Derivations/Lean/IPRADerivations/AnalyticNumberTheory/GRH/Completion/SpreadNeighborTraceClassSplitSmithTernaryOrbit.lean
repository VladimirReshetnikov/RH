import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithTernary

/-! A finite collection of integer observations, closed under a
transition T. The observations at level j+1 are the differences at
level j divided by three. No invertibility of T is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {G : PTm 3} {T : PTm 2} {x L i j B k : PTm n}

def obs (G : PTm 3) (x j i : PTm n) := numeratorOf (fstT (inst3 G j i x))

def rule (G : PTm 3) (T : PTm 2) (x j i : PTm n) :=
  ZT.eq (obs G x j (inst2 T i x)) (obs G x j i + ZT.ofNat (num 3)*obs G x (succ j) i)

def level (G : PTm 3) (T : PTm 2) (x L j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    (lt (inst2 T (var 0) (Syn.shift x)) (Syn.shift L) ⋏ rule G T (Syn.shift x) (Syn.shift j) (var 0)))

def flow (G : PTm 3) (T : PTm 2) (x L : PTm n) :=
  Fm.all (level G T (Syn.shift x) (Syn.shift L) (var 0))

def bound (G : PTm 3) (x L j B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶ le (zabs (obs G (Syn.shift x) (Syn.shift j) (var 0))) (Syn.shift B))

ipra_subst obs [subst_numeratorOf,subst_inst3]
ipra_subst rule [subst_obs,subst_inst2]
ipra_subst level [Syn.subst_shift,Syn.shift_subst,subst_rule,subst_inst2]
ipra_subst flow [Syn.subst_shift,Syn.shift_subst,subst_level]
ipra_subst bound [Syn.subst_shift,Syn.shift_subst,subst_zabs,subst_obs]

theorem act (h : Γ ⊢[PRAAx] flow G T x L) (j : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] lt (inst2 T i x) L ⋏ rule G T x j i := by
  have t : Γ ⊢[PRAAx] level G T x L j := by
    ipra_elim h at j using [flow,subst_level]
  ipra_elim t at i with [hi] using [level,subst_rule,subst_inst2]

theorem get (h : Γ ⊢[PRAAx] bound G x L j B) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] le (zabs (obs G x j i)) B := by
  ipra_elim h at i with [hi] using [bound,subst_obs,subst_zabs]

theorem shrink_all (h : Γ ⊢[PRAAx] flow G T x L)
    (b : Γ ⊢[PRAAx] bound G x L j (succ B)) :
    Γ ⊢[PRAAx] bound G x L (succ j) B := by
  unfold bound
  ipra_enter [hi] with [h,b] using [subst_flow,subst_bound,subst_obs,subst_zabs]
  have a := act h (Syn.shift j) hi
  exact shrink (get b a.andE₁) (get b hi) a.andE₂

def walkBound (G : PTm 3) (x L j B k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    le (zabs (drift (obs G (Syn.shift x) (Syn.shift j) (var 0))
      (obs G (Syn.shift x) (succ (Syn.shift j)) (var 0)) (Syn.shift k))) (Syn.shift B))

ipra_subst drift
ipra_subst walkBound [Syn.subst_shift,Syn.shift_subst,subst_obs,subst_zabs,subst_drift]

theorem walk_at (h : Γ ⊢[PRAAx] walkBound G x L j B k) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] le (zabs (drift (obs G x j i) (obs G x (succ j) i) k)) B := by
  ipra_elim h at i with [hi] using [walkBound,subst_obs,subst_zabs,subst_drift]

#print axioms act
#print axioms get
#print axioms shrink_all
#print axioms walk_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Ternary
