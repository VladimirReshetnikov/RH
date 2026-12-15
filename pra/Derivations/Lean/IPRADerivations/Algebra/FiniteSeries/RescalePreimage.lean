import IPRADerivations.Algebra.FiniteSeries.RescaleComposition
import IPRADerivations.Algebra.FiniteSeries.RescaleDilation
import IPRADerivations.Algebra.FiniteSeries.RescaleIdentity
import IPRADerivations.Algebra.FiniteSeries.RescalePower
import IPRADerivations.Algebra.FiniteSeries.WordProjection

/-! # Realizing a packed series by rescaling a word table

Rescale by the inverse coefficient before projecting onto the exponent
words. The forward change of variables returns the prescribed series
up to the action of the unit, which normalizes arbitrary input codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def wordPreimage (q F R S d L w A : PTm n) :=
  wordProjection d L (wordRescale q F R S d L w A)

omit [Coefficients] in
ipra_subst wordPreimage [subst_wordProjection,subst_wordRescale]

theorem word_preimage (q F R S d L z w A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    let C := wordPreimage q F R S d L w A
    Γ ⊢[PRAAx] wordRescale q F R S d L z (wordTable d L q F C) ≐
      wordRescale q F R S d L (coeffUnit q F R S) A := by
  have back := word_rescale_support q F R S d L w A supp
  have read := word_table_projection wordRescaleBody d L q F (tripleData q F R S d L w A) back
  refine (word_rescale_congr _ _ _ _ _ _ (.eqRefl _) read).eqTrans ?_
  exact (word_rescale_comp _ _ _ _ _ _ _ _ _ hq hF hR).eqTrans
    (word_rescale_congr _ _ _ _ _ _ inv (.eqRefl _))

theorem word_preimage_fixed (q F R S d L z w A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A) :
    let C := wordPreimage q F R S d L w A
    Γ ⊢[PRAAx] wordRescale q F R S d L z (wordTable d L q F C) ≐ A :=
  (word_preimage _ _ _ _ _ _ _ _ _ hq hF hR inv supp).eqTrans
    (word_rescale_identity _ _ _ _ _ _ _ hq hF hR fixed)

/-- After dilation and multiplication by any power, the normalization
of the prescribed series can be dropped even for unreduced entries. -/
theorem word_preimage_dilated_power (q F R S d L z w A p B r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] coeffMul q F R S w z ≐ coeffUnit q F R S)
    (supp : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    let N := wordLength d L
    let C := wordPreimage q F R S d L w A
    let W := wordRescale q F R S d L z (wordTable d L q F C)
    let T := fun Y => jetMul q F R S N (wordDilation q F d L p Y) (jetPower q F R S N B r)
    Γ ⊢[PRAAx] T W ≐ T A := by
  intro N C W T
  have pos := le_trans Common.one_le_two hq
  have eq := word_preimage q F R S d L z w A hq hF hR inv supp
  have norm := (word_dilation_congr _ _ _ _ p eq).eqTrans
    ((word_rescale_dilation _ _ _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans
      (word_rescale_normalize _ _ _ _ _ _ _ hq hF hR))
  refine (jet_mul_congr _ _ _ _ _ norm (.eqRefl _)).eqTrans ?_
  refine (jet_mul_assoc _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_unit_mul_power _ _ _ _ _ _ _ _ hq hF hR

#print axioms word_preimage
#print axioms word_preimage_dilated_power
#print axioms word_preimage_fixed

end LeanProofs.IPRA.Algebra.FiniteSeries
