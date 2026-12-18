import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimary

/-! # The primary weight is a class function

Similarity preserves both Hom tests used by the weight. The test for
the support uses outgoing maps, and the dimension uses incoming maps. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (valid subst_valid)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular
  (field subst_field belongs subst_belongs reciprocal subst_reciprocal inverse_belongs groupWord
   survivors subst_survivors word_belongs transportIndex subst_transportIndex transport_read)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.ChainList (transform)
open LeanProofs.IPRA.Algebra.FiniteFields
  (companionMatrix homDimension_eq homCount_dimension primarySupport primaryValue subst_primaryValue)
open LeanProofs.IPRA.Combinatorics.FrameMoments (subst_alternatingProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H B G a : PTm n}

theorem primary_conjugate (h : Γ ⊢[PRAAx] valid p d H) (hf : Γ ⊢[PRAAx] field p N)
    (hb : Γ ⊢[PRAAx] belongs p N one B) (hg : Γ ⊢[PRAAx] belongs p N one G) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p N d H (code p N (transform p N one B G)))
      (primaryValue p N d H (code p N G)) := by
  have a := conjugate_counts d (companionMatrix p d H) hf hb hg
  have e := homDimension_eq h (a.andE₁.eqTrans (homCount_dimension _ _ h))
  unfold primaryValue primarySupport
  ipra_rw [e,a.andE₂] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat,subst_alternatingProduct]
  exact ZT.derive rfl

theorem primary_class_at (S : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hf : Γ ⊢[PRAAx] field p N) (hb : Γ ⊢[PRAAx] belongs p N one B)
    (ha : Γ ⊢[PRAAx] lt a (survivors p N one)) :
    Γ ⊢[PRAAx] ZT.eq (primary.val (transportIndex p N one (reciprocal p N one B) B a) (inputs p N d S H))
      (primary.val a (inputs p N d S H)) := by
  have e := transport_read _ _ _ _ _ _ hf (inverse_belongs _ _ _ _ hf hb) hb ha
  have x := primary_at (Γ := Γ) p N d S H (transportIndex p N one (reciprocal p N one B) B a)
  unfold packedWord at x
  ipra_rw [e.andE₂] at x using [ZT.subst_eq,subst_primaryValue,subst_code]
  have y := primary_conjugate h hf hb (word_belongs _ _ _ _ hf ha)
  exact ZT.derive ((ZT.toZ_eq x).trans ((ZT.toZ_eq y).trans (ZT.toZ_eq (primary_at p N d S H a)).symm))

theorem primary_class (S : PTm n) (h : Γ ⊢[PRAAx] valid p d H) (hf : Γ ⊢[PRAAx] field p N) :
    Γ ⊢[PRAAx] classWeight primary p N (inputs p N d S H) := by
  unfold classWeight classAt
  ipra_enter [hb,ha] with [h,hf] using [subst_inputs,subst_field,subst_valid,subst_belongs,
    ZT.subst_eq,ZB.subst_val,subst_survivors,subst_transportIndex,subst_reciprocal]
  exact primary_class_at _ h hf hb ha

#print axioms primary_conjugate
#print axioms primary_class

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
