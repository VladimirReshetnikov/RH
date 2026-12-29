import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedExpansionMarginals

/-! # Total weight before applying a signature test

Both groupings count every term of the same expansion once.
Any signature test is a tail mask with an empty required prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum tailMask)

variable {n : ℕ} {Γ : List (Fm PTm n)} {K C R : PTm 2} {p m N M u : PTm n}

theorem characteristicClasses.totals (W : PTm 2) (a h L z w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (c : Γ ⊢[PRAAx] characteristicClasses K C R p m N M u) :
    let x := expansionArgs p a m h L z N u w
    Γ ⊢[PRAAx] sum (classWeights C W) M x ≐ sum (codeWeights K W) (keyCount p a m h) x := by
  have classes : Γ ⊢[PRAAx] covers (classTag C) N M (pairT (filterArgs p a m h L z u) w) := by
    unfold covers
    ipra_enter [hi] using [subst_inst2,subst_pairT,subst_filterArgs]
    ipra_rw [classTag_at]
    exact (c.allOpen.wk.impE hi).andE₁
  have codes : Γ ⊢[PRAAx] covers (codeTag K) N (keyCount p a m h) (pairT (filterArgs p a m h L z u) w) := by
    unfold covers
    ipra_enter [_hi] with [hp] using [Fermat.subst_prime,subst_keyCount,subst_inst2,subst_pairT,
      subst_filterArgs]
    ipra_rw [codeTag_at]
    exact localPack_lt _ _ _ _ hp
  exact (RationalFiberSum.total (tagWeight W) classes).eqTrans
    (RationalFiberSum.total (tagWeight W) codes).eqSymm

theorem signatureMask.bits (G K : PTm 2) (p a m h L z N u : PTm n) :
    Γ ⊢[PRAAx] tailMask (signatureMask G K) zero N (filterArgs p a m h L z u) := by
  unfold tailMask
  ipra_enter [_hi] using [subst_inst2,subst_filterArgs]
  ipra_scope i _ _ shifting [p,a,m,h,L,z,u]
  ipra_rw* [signatureMask_at]
  exact .orE (listedBit_cases G p' a' m' h' L' z' (inst2 K i u'))
    (.orI₂ (.andI (zero_le i) .hyp0)) (.orI₁ .hyp0)

#print axioms characteristicClasses.totals
#print axioms signatureMask.bits

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
