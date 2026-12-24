import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialWeights
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumReversal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalZeroPadding
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Core.Chain

/-! # Binomial transforms of rational codes

Guarded weights allow the upper limit to be increased independently
of the degree. Reflection uses the ordinary reversal of a finite sum. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalBinomial

open_ipra
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalKernel (sum_eq)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def termBody (f : PTm 2) : PTm 2 :=
  multiply (coeff (fstT (var 1)) (var 0)) (inst2 f (var 0) (sndT (var 1)))

theorem term_at (f : PTm 2) (m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (termBody f) i (pairT m x) ≐ multiply (coeff m i) (inst2 f i x) := by
  ipra_eval [termBody,subst_multiply,subst_coeff,subst_inst2]
  exact multiply_congr (.eqRefl _) (congrInst2 f (.eqRefl i) (snd_pair m x))

def transform (f : PTm 2) (m x : PTm n) := sum (termBody f) (succ m) (pairT m x)
ipra_subst transform [subst_sum,subst_pairT]

theorem transform_guard (f : PTm 2) (m x : PTm n) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (transform f m x) :=
  sum_well_formed _ _ _

theorem extend (f : PTm 2) {m k : PTm n} (x : PTm n) (h : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] sum (termBody f) (succ k) (pairT m x) ≐ transform f m x := by
  refine RationalSumZero.drop_tail _ _ _ _ (Common.succ_le_succ h) ?_
  unfold RationalSumZero.zeroTail
  ipra_enter [_hi,hi] using [subst_inst2,subst_pairT,subst_scalarZero]
  exact ipra_chain [term_at f _ _ _, multiply_congr (coeff_above hi) (.eqRefl _),
    RationalDivision.multiply_zero_left _]

theorem transform_eq (f g : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] transform f m x ≐ transform g m y := by
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT]
  exact ipra_chain [term_at f _ _ _, multiply_congr (.eqRefl _) (h.allOpen.wk.impE hi),
    ← term_at g _ _ _]

theorem transform_reflect (f g : PTm 2) (m x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift m)) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (monus (Syn.shift m) (var 0)) (Syn.shift y))) :
    Γ ⊢[PRAAx] transform f m x ≐ transform g m y := by
  refine Prf.eqTrans (sum_eq _ (reverseBody (termBody g)) _ _ _ ?_)
    (RationalSumReversal.reverse (termBody g) (succ m) (pairT m y))
  ipra_enter [hi] using [subst_pairT,subst_data]
  ipra_scope i _ _ shifting [m,x,y]
  exact ipra_chain [
    term_at f m' x' i,
    multiply_congr (coeff_reflect (Order.le_of_lt_succ hi)).eqSymm (h.allOpen.wk.impE hi),
    ← term_at g m' y' (monus m' i),
    ← congrInst2 (termBody g) (succ_monus_succ m' i) (.eqRefl _),
    ← reverse_body_at (termBody g) i (succ m') (pairT m' y')]

#print axioms term_at
#print axioms transform_guard
#print axioms extend
#print axioms transform_eq
#print axioms transform_reflect

end LeanProofs.IPRA.Analysis.RationalBinomial
