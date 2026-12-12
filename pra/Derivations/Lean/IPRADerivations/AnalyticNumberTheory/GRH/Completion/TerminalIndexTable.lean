import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCofinal

/-! Assign the same integral index allowance to every embedding at
a prime. This program uses the source parameters and the number of
translates, and can be computed before choosing the logarithm mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexTable

open_ipra exports
open LeanProofs.IPRA.SumTactics (inst2_mul)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalEmbeddingSource (fees fees_at)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P T : PTm 1)

def row (p x : PTm n) :=
  quo (num 9*scalarAt P x*scalarAt T x*inst2 s.signed.neg p x) (scalarAt (scale s) x)

def flat (y : PTm n) := row s P T (fstT y) (sndT y)

def table := ZB.ofNat (flat s P T (var 1))

ipra_subst row [subst_scalarAt]
ipra_subst flat

theorem lookup (i y : PTm n) :
    inst2 (table s P T).pos i y = flat s P T y := by
  simp only [table,ZB.ofNat,inst2,subst_flat,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem at_prime (i p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (table s P T).pos i (pairT p x) ≐ row s P T p x := by
  rw [lookup]
  unfold flat
  ipra_rw [fst_pair p x,snd_pair p x]

theorem sum (m y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF ((table s P T).pos*one)) m y ≐ m*flat s P T y := by
  ipra_induct_upto m (by trivial) using [subst_flat]
  · exact (sum_zero _ _).eqTrans (zero_mul _).eqSymm
  · ipra_step [ih,_hi] using [subst_flat]
    ipra_scope i sh Δ shifting [y]
    have read : Δ ⊢[PRAAx] inst2 ((table s P T).pos*one) i y' ≐ flat s P T y' := by
      rw [inst2_mul,lookup]
      simp only [inst2,one,PTm.subst_succ,PTm.subst_zero]
      exact Common.mul_one_right _
    exact (sum_succ _ _ _).eqTrans ((congrAdd ih read).eqTrans (succ_mul _ _).eqSymm)

theorem fee_at (m : PTm 1) (p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (fees (table s P T) one m).pos p x ≐ scalarAt m x*row s P T p x := by
  have read := congrArg ZT.pos (fees_at (table s P T) one m p x)
  change inst2 (fees (table s P T) one m).pos p x =
    ap2 (sumF ((table s P T).pos*one)) (scalarAt m x) (pairT p x) at read
  rw [read]
  refine (sum s P T _ _).eqTrans (congrMul (.eqRefl _) ?_)
  unfold flat
  ipra_rw [fst_pair p x,snd_pair p x]

#print axioms at_prime
#print axioms fee_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexTable
