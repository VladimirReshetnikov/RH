import IPRADerivations.Algebra.FiniteSeries.CoordinateWordConstant
import IPRADerivations.Algebra.FiniteSeries.CoordinateWordProduct
import IPRADerivations.Algebra.FiniteSeries.TupleProduct

/-! # Indexed products and powers of packed rational vector series

Start with the first basis vector in the constant term. The number of
factors is an iPRA term. Each multiplication truncates at the same length. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def inputs (T m d L x : PTm n) :=
  pairT (pairT (pairT T m) (pairT d L)) x
ipra_subst inputs

private def start : PTm 1 :=
  let m := sndT (fstT (fstT (var 0)))
  let b := sndT (fstT (var 0))
  rationalWordConst m (fstT b) (sndT b) (rationalBasis m zero)

private def step (f : PTm 2) : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  rationalWordProduct (fstT a) (sndT a) (fstT b) (sndT b)
    (var 1) (inst2 f (var 0) (sndT (var 2)))

def rationalWordFold (f : PTm 2) (T m d L N x : PTm n) :=
  ap2 (rec2 start (step f)) N (inputs T m d L x)
ipra_subst rationalWordFold [subst_inputs]

theorem rational_word_fold_zero (f : PTm 2) (T m d L x : PTm n) :
    Γ ⊢[PRAAx] rationalWordFold f T m d L zero x ≐
      rationalWordConst m d L (rationalBasis m zero) := by
  refine (rec2_zero start (step f) _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (inputs T m d L x) ≐ _
  ipra_eval [inst1,start,inputs,subst_rationalWordConst,subst_rationalBasis]

theorem rational_word_fold_succ (f : PTm 2) (T m d L N x : PTm n) :
    Γ ⊢[PRAAx] rationalWordFold f T m d L (succ N) x ≐
      rationalWordProduct T m d L (rationalWordFold f T m d L N x) (inst2 f N x) := by
  refine (rec2_succ start (step f) N _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (step f) N (rationalWordFold f T m d L N x) (inputs T m d L x) ≐ _
  ipra_eval [step,inputs,subst_rationalWordProduct,subst_inst2]
  ipra_rw [congrInst2 f (.eqRefl N) (snd_pair (pairT (pairT T m) (pairT d L)) x)]
    using [subst_rationalWordProduct]

variable [Coefficients] [CoordinateCoefficients]

theorem cleared_word_fold (f g : PTm 2) (p k b m R S T d L N x y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m R S))
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      clearedWords (Syn.shift p) (Syn.shift k) (Syn.shift b) (Syn.shift m) (Syn.shift d) (Syn.shift L)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] clearedWords p k b m d L (rationalWordFold f T m d L N x)
      (jetProduct g (pw p k) m R S (wordLength d L) N y) := by
  ipra_binduct_upto N using [subst_clearedWords,subst_rationalWordFold,subst_jetProduct,subst_wordLength,pw]
  · ipra_rw [rational_word_fold_zero,jet_product_zero] using [subst_clearedWords]
    exact cleared_word_const _ _ hp hu
  · ipra_step [ih,hi] with [hp,ht] using [subst_prime,subst_tensorModel,subst_clearedWords,
      subst_rationalWordFold,subst_jetProduct,subst_wordLength,pw]
    ipra_rw [rational_word_fold_succ,jet_product_succ] using [subst_clearedWords]
    exact cleared_word_product hp ht ih (rows.allOpen.wk2.impE hi)

theorem cleared_word_power (p k b m R S T d L N X A : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] tensorModel (pw p k) m R S T)
    (hu : Γ ⊢[PRAAx] clearedTable p k one m (rationalBasis m zero) (coeffUnit (pw p k) m R S))
    (ha : Γ ⊢[PRAAx] clearedWords p k b m d L X A) :
    Γ ⊢[PRAAx] clearedWords p k b m d L (rationalWordFold (var 1) T m d L N X)
      (jetPower (pw p k) m R S (wordLength d L) A N) := by
  ipra_rw [(jet_product_constant (pw p k) m R S (wordLength d L) N A).eqSymm] using [subst_clearedWords]
  refine cleared_word_fold _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp ht hu ?_
  ipra_enter [_hi] with [ha] using [subst_clearedWords]
  exact ha

#print axioms rational_word_fold_zero
#print axioms rational_word_fold_succ
#print axioms cleared_word_fold
#print axioms cleared_word_power

end LeanProofs.IPRA.Algebra.FiniteSeries
