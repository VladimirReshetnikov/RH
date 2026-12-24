import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerFull
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeColumnPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorBit

/-! # The basis computed by the column tests spans the stabilizer

Keep X fixed throughout bounded induction. The new condition on
its ideal coordinates is precisely the next column inclusion. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem subst_latticeMem columnsIn subst_columnsIn columnsIn_zero
  columnsIn_succ restriction_iff)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C X j : PTm n}

theorem stage_membership (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (stage E A d C j) d X)
      (columnsIn (scaleMat (natCode C) A d d) (multiplied E A d X) d j) := by
  ipra_binduct_upto j using [subst_latticeMem,subst_stage,subst_columnsIn,subst_multiplied,
    subst_scaleMat,subst_natCode,Fm.iff]
  · ipra_rw [stage_zero] using [subst_latticeMem,Fm.iff]
    exact .iffI (.impI (columnsIn_zero _ _ _)) (.impI (order_member ord ix).wk)
  · ipra_step [ih,hi] with [ord,a,hc,ix,hj] using [subst_orderData,subst_fullIdeal,
      subst_integerRect,subst_latticeMem,subst_stage,subst_columnsIn,subst_multiplied,
      subst_scaleMat,subst_natCode,Fm.iff]
    have b := lt_of_lt_of_le hi hj
    have r := stage_full ord a hc (le_of_lt b)
    have f := fullIdeal_factor ord a (integer_column a.andE₁ b) (ideal_column ord a b)
    have test := (stabilizer_column ord a ix hc b).iffTrans (stabilizer_coordinates ord a hc ix b)
    ipra_rw [stage_succ] using [subst_latticeMem,Fm.iff]
    exact (restriction_iff r.andE₁ r.andE₂ f.andE₁ hc ord.andE₂.andE₂.andE₂.andE₂ ix).iffTrans
      ((ih.iffAnd test.iffSymm).iffTrans (columnsIn_succ _ _ _ _).iffSymm)

theorem stabilizer_membership (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (stage E A d C d) d X) (stabilizes E A d X C) :=
  stage_membership ord a hc ix (le_refl d)

#print axioms stage_membership
#print axioms stabilizer_membership

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
