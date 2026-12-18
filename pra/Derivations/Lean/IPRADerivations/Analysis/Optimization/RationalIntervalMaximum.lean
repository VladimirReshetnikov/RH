import IPRADerivations.Analysis.Optimization.RationalBoundaryMaximum
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.EvalTactics

/-! # The maximum rational value on a half-open interval

Shift the inclusive finite search to the start of the interval.
Empty intervals return zero. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalIntervalMaximum

open_ipra
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (select select_one select_zero)
open RationalBoundaryMaximum (maximizer maximal maximizer_in_range)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i r N : PTm n}

private def offset (f : PTm 2) : PTm 2 :=
  inst2 f (var 0 + fstT (var 1)) (sndT (var 1))

def point (f : PTm 2) (r N x : PTm n) :=
  maximizer (PTm.toPR (offset f)) (pred (monus N r)) (pairT r x) + r

def peak (f : PTm 2) (r N x : PTm n) :=
  select (Signum.sg (monus N r)) scalarZero (inst2 f (point f r N x) x)

ipra_subst point [maximizer,RationalArgmin.subst_selected]
ipra_subst peak

private theorem offset_at (f : PTm 2) (r i x : PTm n) :
    Γ ⊢[PRAAx] ap2 (PTm.toPR (offset f)) i (pairT r x) ≐ inst2 f (i+r) x := by
  refine (toPR_eq (offset f) ![i,pairT r x]).eqTrans ?_
  change Γ ⊢[PRAAx] inst2 (offset f) i (pairT r x) ≐ _
  ipra_eval [offset]
  change Γ ⊢[PRAAx] inst2 f (i + fstT (pairT r x)) (sndT (pairT r x)) ≐ _
  ipra_rw [fst_pair r x,snd_pair r x]

private theorem translate (h : Γ ⊢[PRAAx] le r i) : Γ ⊢[PRAAx] i ≐ monus i r + r :=
  (eq_add_of_le h).eqTrans (add_comm _ _)

theorem in_range (f : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] le r (point f r N x) ⋏ lt (point f r N x) N := by
  refine .andI (le_add_left _ _) ?_
  have e := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ h)
  have u := le_congr (.eqRefl _) e.eqSymm (Order.lt_succ_of_le
    (maximizer_in_range (Γ := Γ) (PTm.toPR (offset f)) (pred (monus N r)) (pairT r x)))
  exact le_congr (succ_add _ _) (translate (le_of_lt h)).eqSymm (add_le_add_right r u)

theorem attained (f : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] lt r N) :
    Γ ⊢[PRAAx] peak f r N x ≐ inst2 f (point f r N x) x :=
  select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ h))

theorem empty (f : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] le N r) :
    Γ ⊢[PRAAx] peak f r N x ≐ scalarZero :=
  select_zero _ _ _ ((Common.congrSg h).eqTrans Signum.sg_zero)

theorem upper (f : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] le r i) (hn : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (inst2 f i x) (peak f r N x) := by
  have h := lt_of_le_of_lt hi hn
  have e := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ h)
  have t := (congrSucc (translate hi)).eqTrans (succ_add _ _).eqSymm
  have u := le_of_add_le_add_right (le_congr t (translate (le_of_lt h)) hn)
  have k := Common.le_of_lt_succ (le_congr (.eqRefl _) e u)
  have v := maximal (PTm.toPR (offset f)) _ (pairT r x) _ k
  refine rationalLE_congr ?_ ((offset_at _ _ _ _).eqTrans (attained f x h).eqSymm) v
  refine (offset_at _ _ _ _).eqTrans ?_
  ipra_rw [← translate hi]

#print axioms in_range
#print axioms attained
#print axioms empty
#print axioms upper

end LeanProofs.IPRA.Analysis.RationalIntervalMaximum
