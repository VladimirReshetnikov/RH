import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryFamily

/-! # Conjugation invariance of the primary transform

Any signed scalar coefficients are permitted for this assertion. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (subst_size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field subst_field belongs subst_belongs reciprocal subst_reciprocal survivors subst_survivors
   transportIndex subst_transportIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D W : PTm 2} {p N z B g : PTm n}

theorem transform_class_at (c : ZB) (hf : Γ ⊢[PRAAx] field p N)
    (h : Γ ⊢[PRAAx] components D W p N z)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hg : Γ ⊢[PRAAx] lt g (survivors p N one)) :
    let f := (table D W c).cols
    let y := arguments p N z
    Γ ⊢[PRAAx] ZT.eq (f.val (transportIndex p N one (reciprocal p N one B) B g) y) (f.val g y) := by
  apply ZT.derive
  unfold arguments
  rw [ZT.toZ_eq (ZB3.cols_val _ _ _ _),ZT.toZ_eq (ZB3.cols_val _ _ _ _)]
  apply ZB.toZ_sum_congr
  ipra_enter [hi] with [hf,h,hb,hg] using [subst_field,subst_components,subst_belongs,subst_survivors,
    subst_transportIndex,subst_reciprocal,subst_data,subst_size,ZB.subst_val]
  have e := primary_class_at zero (components_at h hi).andE₁ hf hb hg
  apply ZT.derive
  rw [ZT.toZ_eq (ZB3.colBody_val _ _ _ _),ZT.toZ_eq (ZB3.colBody_val _ _ _ _),
    ZT.toZ_eq (table_at _ _ _ _ _ _ _ _),ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)]
  simp only [term,primaryData,ZT.toZ_mul,ZT.toZ_eq e]

theorem transform_class (c : ZB) (hf : Γ ⊢[PRAAx] field p N) (h : Γ ⊢[PRAAx] components D W p N z) :
    Γ ⊢[PRAAx] classWeight (table D W c).cols p N (arguments p N z) := by
  unfold classWeight classAt
  ipra_enter [hb,hg] with [hf,h] using [subst_field,subst_components,subst_belongs,subst_survivors,
    subst_transportIndex,subst_reciprocal,subst_arguments,ZB.subst_val,ZT.subst_eq]
  exact transform_class_at _ hf h hb hg

#print axioms transform_class

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
