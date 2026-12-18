import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedScale
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalInvariantPairing

/-! # Sampling a signed vector with a common rational scale

If the sampled integer values are a multiple of a zero-sum list, the
corresponding samples of the scaled rational vector sum to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalSignedScale

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGridProduct (scaleBody scaleData toZ_sum_scale)
open RationalArithmetic (represents subst_represents)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalIntegerNormalization (normalize normalize_integer normalize_preserves_value)
open RationalSignedCommonDenominator (sum_normalize)
open RationalSignedInteger (normalize_one)
open RationalSignedPairing (moved moved_at)
open RationalSignedQuotient (at_index)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y z D N i : PTm n} {a : ZT n} {t : PTm 2} {f g : ZB}

theorem sample_represents (c : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] ZT.eq (f.val (inst2 t i z) x) (a * g.val i y)) :
    Γ ⊢[PRAAx] represents (inst2 (moved t (scaled f)) i (pairT z (data c D x)))
      ((scaleBody g).val i (scaleData (c*a) y)) D := by
  refine GaussianRationalHorner.scalar_congr
    ((moved_at t (scaled f) i z _).eqTrans (at_index _ _ _ _)).eqSymm ?_
    (.eqRefl _) (normalize_preserves_value _ _ hd)
  apply ZT.derive
  rw [ZT.toZ_eq (scaled_value _ _ _ _),ZT.toZ_eq (scaled_value _ _ _ _),
    ZT.toZ_mul,ZT.toZ_eq e,ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_mul,_root_.mul_assoc]

theorem sample_sum_zero (c : ZT n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      ZT.eq (f.val (inst2 t (var 0) (Syn.shift z)) (Syn.shift x))
        (a.subst (fun i => var i.succ) * g.val (var 0) (Syn.shift y))))
    (h : Γ ⊢[PRAAx] ZT.eq (g.sum N y) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] sum (moved t (scaled f)) N (pairT z (data c D x)) ≐ scalarZero := by
  refine (sum_normalize _ (scaleBody g) _ _ (scaleData (c*a) y) D hd ?_).eqTrans ?_
  · ipra_enter [hi] with [hd] using [subst_represents,subst_inst2,subst_pairT,subst_data,
      scaleData,ZB.subst_val,ZT.subst_mul]
    exact sample_represents (c.subst (fun i => var i.succ)) hd (e.allOpen.wk.impE hi)
  refine (normalize_integer _ (ZT.ofNat zero) _ hd ?_).eqTrans (normalize_one _).eqSymm
  apply ZT.derive
  rw [toZ_sum_scale,ZT.toZ_eq h,ZT.toZ_mul,ZT.toZ_ofNat]
  simp

#print axioms sample_represents
#print axioms sample_sum_zero

end LeanProofs.IPRA.Analysis.RationalSignedScale
