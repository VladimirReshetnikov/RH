import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimary
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnCompanionCancellation

/-! # Proper prefix cancellation for the primary weight

With a direct sum of companion copies in the top left, the lower
quotient determines support for the entire block family. Its Hom
dimension is positive on the support and supplies the cancellation
witness through a computed intertwiner basis. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid base pos)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix subst_companionMatrix primarySupport subst_primarySupport primarySupport_cases
   primaryValue primary_dimension primary_off primary_on)
open PackedRectangle (triangular_lt homSupport_quotient homSupport_copies homSupport_extension
  frameColumn inverseRow)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H r b T : PTm n}

theorem primary_block_value (S T X : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r)
    (hb : Γ ⊢[PRAAx] le b r) :
    let A := blockCode p (d*r) (d*b) (standard p d H r) T X
    Γ ⊢[PRAAx] ZT.eq ((raw primary).val A (rawData p (d*r) (inputs p (d*r) d S H)))
      (primaryValue p (d*r) d H A) := by
  apply primary_raw S h hn (companion_field h hr)
  exact lt_congr (blockCode_copies (companionMatrix p d H) T X (base h) h.andE₂.andE₁ hb).eqSymm
    (.eqRefl _) (triangular_lt _ _ _ (pos h) (eq_add_of_le (mul_le_mul_left d hb)))

theorem primary_block_support (T X : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hb : Γ ⊢[PRAAx] le b r) :
    Γ ⊢[PRAAx] primarySupport p (d*r) (d*r) d H (blockCode p (d*r) (d*b) (standard p d H r) T X) ≐
      primarySupport p (d*r) (monus (d*r) (d*b)) d H T := by
  unfold standard
  ipra_rw [blockCode_copies _ _ _ (base h) h.andE₂.andE₁ hb] using [subst_primarySupport]
  have e := eq_add_of_le (mul_le_mul_left d hb)
  have a := homSupport_copies (d*r) b (companionMatrix p d H) (base h) h.andE₂.andE₁
  ipra_cases (primarySupport_cases p (d*r) (monus (d*r) (d*b)) d H T) as [off,on] with [h,e,a]
  · ipra_cases (primarySupport_cases p (d*r) (d*r) d H
      (PackedRectangle.triangular p (d*r) (d*b) (monus (d*r) (d*b))
        (PackedRectangle.copies p d b (companionMatrix p d H)) X T)) as [zero,full] with [h,e,off]
    · exact zero.eqTrans off.eqSymm
    exact one_ne_zero _ ((homSupport_quotient (base h) e full).eqSymm.eqTrans off)
  exact (homSupport_extension X (base h) e a on).eqTrans on.eqSymm

theorem primary_companionCase (S : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r)
    (hb : Γ ⊢[PRAAx] lt b r)
    (ht : Γ ⊢[PRAAx] lt T (pw (pw p (monus (d*r) (d*b))) (monus (d*r) (d*b)))) :
    Γ ⊢[PRAAx] companionCase primary frameColumn inverseRow p d H r b T (inputs p (d*r) d S H) := by
  ipra_cases (primarySupport_cases p (d*r) (monus (d*r) (d*b)) d H T) as [off,on] with [h,hn,hr,hb,ht]
  · refine .orI₁ ?_
    unfold blockVoid
    ipra_enter [_hx] with [h,hn,hr,hb,off] using [subst_valid,subst_primarySupport,subst_inputs,subst_standard,
      ZT.subst_eq,ZB.subst_val,subst_blockCode,subst_rawData,ZT.subst_ofNat]
    apply ZT.derive
    refine (ZT.toZ_eq (primary_block_value _ _ _ h hn hr (le_of_lt hb))).trans ?_
    exact ZT.toZ_eq (primary_off ((primary_block_support _ _ h (le_of_lt hb)).eqTrans off))
  have hk := primary_dimension h (Common.one_le_monus_of_lt _ _ (Order.mul_lt_mul_left h.andE₂.andE₁ hb))
    (Common.monus_le_self _ _) ht on
  refine companionCase_of_weights h (le_of_lt hb) hk ?_
  unfold blockHomWeights
  ipra_enter [_hx] with [h,hn,hr,hb,on] using [subst_valid,subst_primarySupport,subst_inputs,subst_standard,
    subst_homWeight,subst_blockCode,subst_companionMatrix]
  apply homWeight_of_dimension h
  apply ZT.derive
  refine (ZT.toZ_eq (primary_block_value _ _ _ h hn hr (le_of_lt hb))).trans ?_
  exact ZT.toZ_eq (primary_on ((primary_block_support _ _ h (le_of_lt hb)).eqTrans on))

theorem primary_companionTests (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] neg (d ≐ one ⋏ H ≐ zero)) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] companionTests primary frameColumn inverseRow p d H r H := by
  unfold companionTests companionCases
  ipra_enter [_hl,hb,ht] with [h,hn,hr] using [subst_companionCase,subst_inputs,subst_standard,subst_valid]
  exact primary_companionCase _ h hn hr hb ht

#print axioms primary_block_support
#print axioms primary_companionTests

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
