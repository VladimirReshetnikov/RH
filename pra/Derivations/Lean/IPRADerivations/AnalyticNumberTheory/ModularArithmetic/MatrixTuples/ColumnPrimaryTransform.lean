import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryNorm
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryIdentity

/-! # Primary transform with a fixed ambient dimension

The primary weights do not read the auxiliary matrix used by the
frame count. Use a common dimension and omit that matrix when
combining the different primary components. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors subst_survivors)
open LeanProofs.IPRA.Foundations.SignedGram (square norm_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H r : PTm n}

def primaryData (p N d H : PTm n) := inputs p N d zero H

ipra_subst primaryData [subst_inputs]

theorem primary_same (p N d H S a : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (primary.val a (primaryData p N d H)) (primary.val a (inputs p N d S H)) :=
  ZT.derive ((ZT.toZ_eq (primary_at p N d zero H a)).trans (ZT.toZ_eq (primary_at p N d S H a)).symm)

theorem primary_squares (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r)
    (e : Γ ⊢[PRAAx] N ≐ d*r) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (monus (pw p N) one) *
      (square primary).sum (survivors p N one) (primaryData p N d H))
      (ZT.ofNat (r * survivors p N one)) := by
  ipra_rw [e] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_sum,subst_survivors,subst_primaryData]
  have a : Γ ⊢[PRAAx] ZT.eq ((square primary).sum (survivors p (d*r) one) (primaryData p (d*r) d H))
      ((square primary).sum (survivors p (d*r) one) (standardInputs p d H r H)) := by
    apply norm_congr
    ipra_enter [_hi] using [subst_primaryData,subst_standardInputs,subst_survivors,ZT.subst_eq,ZB.subst_val]
    exact primary_same _ _ _ _ _ _
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq a,← ZT.toZ_mul]
  exact ZT.toZ_eq (primary_norm h hn hr)

#print axioms primary_squares

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
