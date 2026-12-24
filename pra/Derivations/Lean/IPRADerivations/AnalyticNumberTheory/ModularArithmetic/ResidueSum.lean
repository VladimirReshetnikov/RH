import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ExpandingResidueOrbit
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.OrderTactics

/-! # Rational sums along a residue progression

If all terms after the first vanish, a nonempty sum returns the
first code unchanged if that code is in normal form. The modulus
and stride need not satisfy any divisibility hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResidueSum

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalNormalForm (wellFormed)
open ExpandingResidueOrbit (value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x t M p j : PTm n}

def pack (N x t M : PTm n) := pairT (pairT N x) (pairT t M)
ipra_subst pack

def body (f : PTm 2) : PTm 2 :=
  let y : PTm 2 := var 1
  value f (fstT (fstT y)) (sndT (fstT y)) (fstT (sndT y) + var 0 * sndT (sndT y))

theorem body_at (f : PTm 2) (N x t M j : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) j (pack N x t M) ≐ value f N x (t+j*M) := by
  ipra_eval [body,pack,subst_value]

def sum (f : PTm 2) (N x t M p : PTm n) :=
  RationalFiniteSum.sum (body f) p (pack N x t M)
ipra_subst sum [RationalFiniteSum.subst_sum,subst_pack]

def vanishes (f : PTm 2) (N x t M p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift p) ⟶ le one (var 0) ⟶
    value f (Syn.shift N) (Syn.shift x) (Syn.shift t + var 0 * Syn.shift M) ≐ scalarZero)
ipra_subst vanishes [Syn.subst_shift,Syn.shift_subst,subst_value,subst_scalarZero]

theorem vanishes_at (h : Γ ⊢[PRAAx] vanishes f N x t M p)
    (hj : Γ ⊢[PRAAx] lt j p) (pos : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] value f N x (t+j*M) ≐ scalarZero := by
  ipra_elim h at j with [hj,pos] using [vanishes,subst_value,subst_scalarZero]

theorem sum_first (hp : Γ ⊢[PRAAx] le one p)
    (wf : Γ ⊢[PRAAx] wellFormed (value f N x t))
    (hall : Γ ⊢[PRAAx] vanishes f N x t M p) :
    Γ ⊢[PRAAx] sum f N x t M p ≐ value f N x t := by
  refine RationalSumSingle.sum_value (body f) p zero (pack N x t M) _ hp ?_ ?_ wf
  · unfold RationalSumSingle.supportedAt
    ipra_enter [hj,ne] with [hall] using [subst_vanishes,subst_pack,subst_inst2,subst_scalarZero]
    exact (body_at f _ _ _ _ _).eqTrans (vanishes_at hall hj (OrderTactics.one_le_of_ne_zero ne))
  · have e : Γ ⊢[PRAAx] t + zero*M ≐ t := by ipra_ring
    exact (body_at f N x t M zero).eqTrans (congrInst2 f (rem_of_eq e) (.eqRefl x))

#print axioms subst_pack
#print axioms body_at
#print axioms subst_sum
#print axioms subst_vanishes
#print axioms vanishes_at
#print axioms sum_first

end LeanProofs.IPRA.AnalyticNumberTheory.ResidueSum
