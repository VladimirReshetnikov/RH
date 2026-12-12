import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramExchange
import IPRADerivations.Analysis.Inequalities.Weighted.WeightedCauchySchwarz
import IPRADerivations.Core.SumSplit

/-! Trace of a compression to the first `r` coordinates. Each selected
diagonal entry is charged to its own row in the flattened Gram matrix.
The Cauchy–Schwarz step pays exactly `r`, independently of the ambient
dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramDiagonal

open_ipra
open LeanProofs.IPRA.Analysis.WeightedCauchySchwarz (cs_alg)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open FiniteGramEnergy (energy)
open SpreadGramEntries (Coordinates channel)
open SpreadGramExchange (mass exchange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def diagonal (f : PTm 2) : PTm 2 :=
  inst2 f (var 0*fstT (var 1)+var 0) (sndT (var 1))

def trace (f : PTm 2) (r L x : PTm n) : PTm n :=
  ap2 (sumF (diagonal f)) r (pairT L x)

ipra_subst trace

theorem diagonal_at (f : PTm 2) (k L x : PTm n) :
    Γ ⊢[PRAAx] inst2 (diagonal f) k (pairT L x) ≐ inst2 f (k*L+k) x := by
  change Γ ⊢[PRAAx] Syn.subst ![k,pairT L x] (diagonal f) ≐ _
  simp only [diagonal,subst_inst2,PTm.subst_mul,PTm.subst_add,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 f (congrAdd (congrMul (.eqRefl _) (fst_pair _ _)) (.eqRefl _)) (snd_pair _ _)

theorem step (f : PTm 2) (k L x : PTm n)
    (hk : Γ ⊢[PRAAx] lt k L)
    (ih : Γ ⊢[PRAAx] le (trace f k L x*trace f k L x) (k*ap2 (sumF (f*f)) (k*L) x)) :
    Γ ⊢[PRAAx] le (trace f (succ k) L x*trace f (succ k) L x)
      (succ k*ap2 (sumF (f*f)) (succ k*L) x) := by
  have read := (sum_succ' (Γ := Γ) (diagonal f) k (pairT L x)).eqTrans
    (congrAdd (.eqRefl _) (diagonal_at f k L x))
  let C := ap2 (sumF (offB (f*f))) L (pairT (k*L) x)
  have diag : Γ ⊢[PRAAx] le (inst2 f (k*L+k) x*inst2 f (k*L+k) x) (one*C) := by
    have h := le_congr (inst2_offB_pair (f*f) k (k*L) x) (one_mul C).eqSymm
      (sum_term_le _ hk)
    simpa only [inst2,PTm.subst_mul] using h
  have split := (congrAp2 (sumF (f*f)) (show Γ ⊢[PRAAx] succ k*L ≐ k*L+L by ipra_ring)
    (.eqRefl x)).eqTrans (sum_split _ _ _ _)
  unfold trace at ih ⊢
  ipra_rw [read,split]
  exact le_congr (by ipra_ring) (by ipra_ring) (cs_alg (α := one) ih diag)

theorem bound (f : PTm 2) (r L x : PTm n) (hr : Γ ⊢[PRAAx] le r L) :
    Γ ⊢[PRAAx] le (trace f r L x*trace f r L x) (r*ap2 (sumF (f*f)) (L*L) x) := by
  have fit := mul_le_mul_right L hr
  have all : Γ ⊢[PRAAx] le (trace f r L x*trace f r L x) (r*ap2 (sumF (f*f)) (r*L) x) := by
    ipra_qfind_upto r with
      (le (trace f (var 0) (Syn.shift L) (Syn.shift x)*trace f (var 0) (Syn.shift L) (Syn.shift x))
        (var 0*ap2 (sumF (f*f)) (var 0*Syn.shift L) (Syn.shift x)))
    · unfold trace
      ipra_rw [sum_zero (diagonal f)]
      exact le_of_eq_add (d := zero) (by ipra_ring)
    · ipra_step [ih,hk] with [hr]
      exact step f _ _ _ (lt_of_lt_of_le hk hr) ih
  refine le_trans all (mul_le_mul_left r ?_)
  exact le_congr (.eqRefl _) ((congrAp2 (sumF (f*f)) (eq_add_of_le fit) (.eqRefl x)).eqTrans
    (sum_split _ _ _ _)).eqSymm (le_add_right _ _)

/-- Magnitude of a real Gram entry, with the inner sum length and
matrix data stored as in `FiniteGramEnergy.energy`. -/
def magnitude (f : ZB3) : PTm 2 := zabs (⟨oB f.pos,oB f.neg⟩ : ZT 2)

def projected (A : Coordinates) (r L N x : PTm n) :=
  trace (magnitude (channel A false false)) r L (pairT N (pairT L x))

ipra_subst projected

theorem projection (A : Coordinates) (r L N x : PTm n)
    (hr : Γ ⊢[PRAAx] le r L) (hL : Γ ⊢[PRAAx] L ≐ succ (pred L))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] le (projected A r L N x*projected A r L N x) (r*mass A true N L x) := by
  have h := bound (magnitude (channel A false false)) r L (pairT N (pairT L x)) hr
  exact le_trans h (mul_le_mul_left r (le_congr (.eqRefl _) (exchange A L N x hL hN)
    (le_add_right _ _)))

#print axioms projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramDiagonal
