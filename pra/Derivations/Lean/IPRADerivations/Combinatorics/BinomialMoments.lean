import IPRADerivations.Combinatorics.BinomialTheorem
import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.EvalTactics

/-! # Power moments weighted by a binomial

Expand a^B (1 + d a)^C and interchange the two sums. Each column
is a scalar multiple of an ordinary power sum of exponent B+j.
The identity holds over the natural numbers for all four parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Combinatorics.BinomialMoments

open_ipra
open LeanProofs.IPRA.Analysis.PowerSums (Bq inst2_B)
open Binomial (binom)
open BinomialTheorem (binomial_at tBody inst2_t congrBinom congrPw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (B C d : PTm n) := pairT B (pairT C d)
ipra_subst data [subst_pairT]

def weights : PTm 2 :=
  pw (var 0) (fstT (var 1)) * pw (succ (sndT (sndT (var 1)) * var 0)) (fstT (sndT (var 1)))

def moment (q B C d : PTm n) := ap2 (sumF weights) q (data B C d)
ipra_subst moment [subst_ap2,subst_data]

theorem weights_at (a B C d : PTm n) :
    Γ ⊢[PRAAx] inst2 weights a (data B C d) ≐ pw a B * pw (succ (d*a)) C := by
  unfold data
  ipra_eval [weights]

def table : PTm 3 :=
  let v := var 2
  binom (fstT (sndT v)) (var 1) * pw (sndT (sndT v)) (var 1) * pw (var 0) (fstT v + var 1)

theorem table_at (a j B C d : PTm n) :
    Γ ⊢[PRAAx] inst3 table a j (data B C d) ≐ binom C j * pw d j * pw a (B+j) := by
  unfold data
  simp [table,inst3]
  refine congrMul (congrMul (congrBinom ?_ (.eqRefl _)) (congrPw ?_ (.eqRefl _)))
    (congrPw (.eqRefl _) (congrAdd (fst_pair _ _) (.eqRefl _))) <;> ipra_pair_simp

private theorem entry (a j B C d : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB table) j (pairT a (data B C d)) ≐
      pw a B * inst2 tBody j (pairT C (d*a)) := by
  refine (Fubini.row_pt _ _ _ _).eqTrans ((table_at _ _ _ _ _).eqTrans ?_)
  rw [inst2_t]
  refine Prf.eqTrans ?_ (congrMul (.eqRefl _) (congrMul
    (congrBinom (fst_pair _ _) (.eqRefl _)) (congrPw (snd_pair _ _) (.eqRefl _)))).eqSymm
  ipra_rw [pw_add,pw_mul_bases]
  ipra_ring

theorem row (a B C d : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB table) a (pairT (succ C) (data B C d)) ≐
      inst2 weights a (data B C d) := by
  refine (oB_at _ _ _ _).eqTrans (.eqTrans ?_ ((congrMul (.eqRefl _) (binomial_at C (d*a))).eqTrans
    (weights_at _ _ _ _).eqSymm))
  ipra_sum_lin on (succ C) [_hj] using [subst_data]
  exact entry _ _ _ _ _

theorem column (j q B C d : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB table) j (pairT q (data B C d)) ≐
      binom C j * pw d j * ap2 (sumF Bq) q (B+j) := by
  refine (pB_at _ _ _ _).eqTrans ?_
  ipra_sum_lin on q [_ha] using [subst_data]
  rw [inst2_B]
  exact (Fubini.col_pt _ _ _ _).eqTrans (table_at _ _ _ _ _)

theorem expand (q B C d : PTm n) :
    Γ ⊢[PRAAx] moment q B C d ≐ ap2 (sumF (pB table)) (succ C) (pairT q (data B C d)) := by
  refine Prf.eqTrans ?_ (fubini table q (succ C) (data B C d))
  unfold moment
  ipra_sum_lin on q [_ha] using [subst_data]
  exact (row _ _ _ _).eqSymm

#print axioms subst_data
#print axioms subst_moment
#print axioms weights_at
#print axioms table_at
#print axioms row
#print axioms column
#print axioms expand

end LeanProofs.IPRA.Combinatorics.BinomialMoments
