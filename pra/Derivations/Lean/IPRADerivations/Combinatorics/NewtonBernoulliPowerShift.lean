import IPRADerivations.Combinatorics.NewtonBernoulliPrefix
import IPRADerivations.Combinatorics.BinomialTheorem
import IPRADerivations.Core.Fubini

/-! # Translating a power sum by one

Expand (a+jN+1)^k along each row, then sum the same rectangle by
degree. The resulting prefix in i has increment C(k,i) times the
degree-i power sum on the original progression. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open Binomial (binom bden)
open BinomialTheorem (tBody inst2_t congrBinom congrPw binomial_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def shiftGrid : PTm 3 :=
  let x : PTm 3 := var 2
  inst2 tBody (var 1) (pairT (sndT (fstT x)) (sndT x + var 0 * fstT (fstT x)))

private theorem grid_at (N k a j i : PTm n) :
    Γ ⊢[PRAAx] inst3 shiftGrid j i (pairT (pairT N k) a) ≐
      inst2 tBody i (pairT k (a+j*N)) := by
  simp only [inst3,shiftGrid,subst_inst2,Syn.subst_var,subst_pairT,subst_fstT,
    subst_sndT,PTm.subst_add,PTm.subst_mul,Matrix.cons_val]
  exact congrInst2 tBody (.eqRefl i) (congrPairT (fst_pair _ _).sndE
    (congrAdd (snd_pair _ _) (congrMul (.eqRefl j) (fst_pair _ _).fstE)))

private theorem grid_row (N k a j : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB shiftGrid) j (pairT (succ k) (pairT (pairT N k) a)) ≐
      pw (succ a+j*N) k := by
  have h := (binomial_at (Γ := Γ) k (a+j*N)).eqTrans (congrPw (succ_add a (j*N)).eqSymm (.eqRefl k))
  refine (oB_at _ _ _ _).eqTrans (Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_) h)
  ipra_enter [_hi]
  exact (Fubini.row_pt _ _ _ _).eqTrans (grid_at _ _ _ _ _)

private theorem grid_entry (N k a j i : PTm n) :
    Γ ⊢[PRAAx] inst3 shiftGrid j i (pairT (pairT N k) a) ≐
      binom k i * inst2 powerBody j (parameters zero N i a) := by
  refine (grid_at N k a j i).eqTrans ?_
  rw [inst2_t]
  exact congrMul (congrBinom (fst_pair k (a+j*N)) (.eqRefl i))
    ((congrPw (snd_pair k (a+j*N)) (.eqRefl i)).eqTrans (power_at N i a j).eqSymm)

private theorem grid_column (N k a m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB shiftGrid) i (pairT m (pairT (pairT N k) a)) ≐
      binom k i * powerSum N i a m := by
  refine (pB_at _ _ _ _).eqTrans (sum_scale_bounded _ powerBody m
    (binom k i) (parameters zero N i a) _ ?_)
  ipra_enter [_hj] using [subst_parameters,binom,bden,fact,quo,subst_ap2]
  exact (Fubini.col_pt _ _ _ _).eqTrans (grid_entry _ _ _ _ _)

def shiftedPowers (N k a m j : PTm n) :=
  ap2 (sumF (pB shiftGrid)) j (pairT m (pairT (pairT N k) a))
ipra_subst shiftedPowers

theorem shiftedPowers_zero (N k a m : PTm n) :
    Γ ⊢[PRAAx] shiftedPowers N k a m zero ≐ zero := sum_zero _ _

theorem shiftedPowers_succ (N k a m i : PTm n) :
    Γ ⊢[PRAAx] shiftedPowers N k a m (succ i) ≐
      shiftedPowers N k a m i + binom k i * powerSum N i a m :=
  (sum_succ' (pB shiftGrid) i (pairT m (pairT (pairT N k) a))).eqTrans
    (congrAdd (.eqRefl _) (grid_column N k a m i))

theorem powerSum_shift (N k a m : PTm n) :
    Γ ⊢[PRAAx] powerSum N k (succ a) m ≐ shiftedPowers N k a m (succ k) := by
  unfold powerSum shiftedPowers
  refine Prf.eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
    (fubini shiftGrid m (succ k) (pairT (pairT N k) a))
  ipra_enter [_hj] using [subst_parameters]
  exact (power_at _ _ _ _).eqTrans (grid_row _ _ _ _).eqSymm

#print axioms subst_shiftedPowers
#print axioms shiftedPowers_zero
#print axioms shiftedPowers_succ
#print axioms powerSum_shift

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
