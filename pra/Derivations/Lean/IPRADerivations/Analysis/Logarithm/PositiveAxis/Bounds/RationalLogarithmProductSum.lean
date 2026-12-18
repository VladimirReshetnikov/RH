import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.Core.ProdLemmas

/-! # Logarithms of finite products with independent parameter codes

The numerator factors, denominator factors and signed logarithm bounds
may use separate tables. Packing those tables into one argument for
`under_natProd` leaves the signed sum unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem under_product_sum (f g : PTm 2) (r : ZB) (x y z N D : PTm n)
    (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      under (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
        (Syn.shift D) (r.val (var 0) (Syn.shift z)))) :
    Γ ⊢[PRAAx] under (ap2 (prodF f) N x) (ap2 (prodF g) N y) D (r.sum N z) := by
  let t := pairT (pairT x y) z
  refine under_congr hd ?_ ?_ (.eqRefl _) ?_
    (under_natProd (fstB (fstB f)) (fstB (sndB g)) (sndB r.pos) (sndB r.neg) N t D hd ?_)
  · apply prod_congr_bounded
    ipra_enter [_hi] using [t]
    rw [inst2_fstB,inst2_fstB]
    exact congrInst2 _ (.eqRefl _) (fst_pair _ _).fstE
  · apply prod_congr_bounded
    ipra_enter [_hi] using [t]
    rw [inst2_fstB,inst2_sndB]
    exact congrInst2 _ (.eqRefl _) (fst_pair _ _).sndE
  · apply ZT.eq_of_parts
    all_goals
      apply sum_congr_bounded
      ipra_enter [_hi] using [t]
      rw [inst2_sndB]
      exact congrInst2 _ (.eqRefl _) (snd_pair _ _)
  · ipra_enter [hi] with [hd] using [t]
    rw [inst2_fstB,inst2_fstB,inst2_fstB,inst2_sndB,inst2_sndB,inst2_sndB]
    refine under_congr hd ?_ ?_ (.eqRefl _) (ZT.eq_of_parts ?_ ?_) (h.allOpen.wk.impE hi)
    · exact congrInst2 _ (.eqRefl _) (fst_pair _ _).fstE.eqSymm
    · exact congrInst2 _ (.eqRefl _) (fst_pair _ _).sndE.eqSymm
    all_goals exact congrInst2 _ (.eqRefl _) (snd_pair _ _).eqSymm

#print axioms under_product_sum

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
