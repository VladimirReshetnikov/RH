import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramLoss
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramSplit

/-! Combine the losses before taking a subspace. The normalized
Gram error uses (h+h)d and the discarded matrix uses w d. The
integer scale H is split as (h+h)+w. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd canonical_unique represents_congr)
open GaussianRationalMetric (qsub subst_qsub qsub_represents qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_add natural_point_represents)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open RationalGaussianEmbedding (embed_canonical embed_from_representation native)
open RationalIntegerNormalization (normalize_preserves_value)
open GaussianRootAlgebra (equal_of_values re_sub im_sub re_scale im_scale re_one im_one)
open ComplexLogarithmRemainder (eval_re_code eval_im_code)
open SpreadRealTrace (threshold)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem threshold_eq (d k A H : PTm n) :
    Γ ⊢[PRAAx] qsub (naturalPoint (A*H*k)) (naturalPoint (d*H)) ≐ threshold d k A H := by
  let v := ZT.ofNat (A*H*k) - ZT.ofNat (d*H)
  refine canonical_unique _ _ (native v) one (qsub_canonical _ _) (embed_canonical _) (le_refl _)
    (represents_congr (.eqRefl _) ?_ (.eqRefl _) (qsub_represents _ _ _ _ _ (le_refl _)
      (natural_point_represents _) (natural_point_represents _)))
    (embed_from_representation _ _ _ (normalize_preserves_value v one (le_refl _)))
  apply equal_of_values <;>
    simp only [native,v,re_sub,im_sub,re_scale,im_scale,re_one,im_one,eval_re_code,eval_im_code,
      ZT.toZ_sub,ZT.toZ_ofNat] <;> ipra_simps <;> ring

private theorem combine (x y z a b c : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub (qadd x y) (qsub a b)) (qadd (qsub c z) (qsub z y)) ≐
      qsub x (qsub a (qadd b c)) := by
  ipra_gauss_eq

private theorem change_sub {x y z w : PTm n}
    (a : Γ ⊢[PRAAx] x ≐ y) (b : Γ ⊢[PRAAx] z ≐ w) :
    Γ ⊢[PRAAx] qsub x z ≐ qsub y w := by
  ipra_rw [a,b] using [subst_qsub]

theorem combine_losses (x y z t d k A H h w : PTm n)
    (total : Γ ⊢[PRAAx] H ≐ h+h+w)
    (parts : Γ ⊢[PRAAx] qadd x y ≐ t)
    (full : Γ ⊢[PRAAx] positive (qsub t (qsub (naturalPoint (A*H*k)) (naturalPoint (d*(h+h))))))
    (bad : Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*w)) z))
    (cap : Γ ⊢[PRAAx] positive (qsub z y)) :
    Γ ⊢[PRAAx] positive (qsub x (threshold d k A H)) := by
  have add : Γ ⊢[PRAAx] qadd (naturalPoint (d*(h+h))) (naturalPoint (d*w)) ≐ naturalPoint (d*H) := by
    refine (natural_point_add _ _).eqTrans ?_
    ipra_congr (naturalPoint (var 0) : PTm 1) with
      [(Prf.eqTrans (by ipra_ring) (congrMul (.eqRefl d) total.eqSymm))]
  have e := combine (Γ := Γ) x y z (naturalPoint (A*H*k)) (naturalPoint (d*(h+h))) (naturalPoint (d*w))
  have left := change_sub parts.eqSymm (.eqRefl (qsub (naturalPoint (A*H*k)) (naturalPoint (d*(h+h)))))
  have right := (change_sub (.eqRefl (naturalPoint (A*H*k))) add).eqTrans (threshold_eq d k A H)
  exact positive_congr (e.eqTrans (change_sub (.eqRefl _) right))
    (positive_add _ _ (positive_congr left full) (positive_add _ _ bad cap))

#print axioms combine_losses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
