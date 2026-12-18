import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameFilter

/-! # Counting the intertwiners with image in a split invariant frame

Left multiplication by M and by L are mutually inverse on the
filtered lists when L M = I and T M = M C. -/

set_option autoImplicit false
set_option maxHeartbeats 710000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (retractsVia rank_eq_via)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l d T B M L C A : PTm n}

theorem intertwines_comp (hp : Γ ⊢[PRAAx] le one p)
    (hm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (ha : Γ ⊢[PRAAx] mul p l l d C A ≐ mul p l d d A B) :
    Γ ⊢[PRAAx] mul p t t d T (mul p t l d M A) ≐ mul p t d d (mul p t l d M A) B :=
  (mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans ((mul_eq _ _ _ _ hm (.eqRefl _)).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ hp).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) ha).eqTrans
      (mul_assoc _ _ _ _ _ _ _ hp).eqSymm)))

theorem frame_recovers (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l) (ha : Γ ⊢[PRAAx] lt A (size p l d)) :
    Γ ⊢[PRAAx] mul p l t d L (mul p t l d M A) ≐ A :=
  (mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqSymm.eqTrans
    ((mul_eq _ _ _ _ hl (.eqRefl _)).eqTrans (unit_mul hp ha))

theorem inside_comp (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C)
    (ha : Γ ⊢[PRAAx] neg (inst2 homTest A (homData p l d C B) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 insideTest (mul p t l d M A)
      (filterData p t d T B (residual p t l M L)) ≐ zero) := by
  have h := le_trans Common.one_le_two hp
  exact inside_of (intertwines_comp h tm (mul_of_homTest ha))
    ((mul_assoc _ _ _ _ _ _ _ h).eqSymm.eqTrans
      ((mul_eq _ _ _ _ (residual_kills hp hm hl) (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ h)))

theorem frame_into (d B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C) :
    Γ ⊢[PRAAx] retractsVia homTest insideTest leftProduct leftProduct
      (size p l d) (size p t d) (homData p l d C B) (filterData p t d T B (residual p t l M L))
      (dims p t l d M) (dims p l t d L) := by
  unfold retractsVia
  ipra_enter [ha,ok] with [hp,hm,hl,tm] using [subst_size,subst_mul,subst_unit,
    subst_homData,subst_filterData,subst_residual,subst_dims]
  ipra_scope A sh Δ shifting [p,t,l,d,M]
  have e := leftProduct_at (Γ := Δ) p' t' l' d' M' A
  have a := inside_comp hp hm hl tm ok
  exact .andI (lt_congr e.eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp)))
    (.andI (.impI (a.wk.impE ((congrInst2 _ e.wk.eqSymm (.eqRefl _)).eqTrans .hyp0)))
      ((congrInst2 _ e (.eqRefl _)).eqTrans
        ((leftProduct_at _ _ _ _ _ _).eqTrans (frame_recovers hp hl ha))))

theorem frame_back (d B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C) :
    Γ ⊢[PRAAx] retractsVia insideTest homTest leftProduct leftProduct
      (size p t d) (size p l d) (filterData p t d T B (residual p t l M L)) (homData p l d C B)
      (dims p l t d L) (dims p t l d M) := by
  unfold retractsVia
  ipra_enter [hv,ok] with [hp,hl,tm] using [subst_size,subst_mul,subst_unit,
    subst_homData,subst_filterData,subst_residual,subst_dims]
  ipra_scope V sh Δ shifting [p,t,l,d,L]
  have e := leftProduct_at (Γ := Δ) p' l' t' d' L' V
  have a := of_inside ok
  have v := residual_factor hp hv a.andE₂
  have b := homTest_of_mul (factor_intertwines hp hl tm a.andE₁ v)
  exact .andI (lt_congr e.eqSymm (.eqRefl _) (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp)))
    (.andI (.impI (b.wk.impE ((congrInst2 _ e.wk.eqSymm (.eqRefl _)).eqTrans .hyp0)))
      ((congrInst2 _ e (.eqRefl _)).eqTrans ((leftProduct_at _ _ _ _ _ _).eqTrans v)))

theorem inside_count (d B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C) :
    Γ ⊢[PRAAx] insideCount p t d T B (residual p t l M L) ≐ homCount p l d C B :=
  (rank_eq_via (frame_back _ _ hp hl tm) (frame_into _ _ hp hm hl tm)).eqTrans
    (homCount_rank _ _ _ _ _).eqSymm

theorem outside_count (d B : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] lt M (size p t l))
    (hl : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l)
    (tm : Γ ⊢[PRAAx] mul p t t l T M ≐ mul p t l l M C) :
    Γ ⊢[PRAAx] outsideCount p t d T B (residual p t l M L) ≐
      monus (homCount p t d T B) (homCount p l d C B) :=
  (Common.monus_of_eq ((hom_partition _ _ _ _ _ _).eqTrans
    (congrAdd (inside_count _ _ hp hm hl tm) (.eqRefl _)))).eqSymm

#print axioms inside_count
#print axioms outside_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
