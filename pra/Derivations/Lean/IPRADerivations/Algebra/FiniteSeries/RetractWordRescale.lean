import IPRADerivations.Algebra.FiniteSeries.RetractProduct
import IPRADerivations.Algebra.FiniteSeries.WordRescale

/-! # Rescale a word series in an extension and retract the result

Rescaling multiplies each entry by a power of the parameter. The
completed product is normalized even for arbitrary input codes.
The reverse map need only undo the forward map on normalized inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem retract_word_rescale (f g : PTm 2) (q F R S J r s x y d L Z A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f g q F x y)
    (image : Γ ⊢[PRAAx] jetMap f (wordLength d L) x A ≐ B) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (wordRescale q J r s d L (inst2 f Z x) B) ≐
      wordRescale q F R S d L Z A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hom,ret,image] using [subst_jetMap,subst_wordRescale,subst_inst2,
    subst_wordLength,subst_coeffHom,subst_coeffRetraction,subst_tripleData]
  refine (jet_map_at g _ _ _ _ hi).eqTrans ?_
  refine (congrInst2 g (word_rescale_at _ _ _ _ _ _ _ _ _ hi) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (word_rescale_at _ _ _ _ _ _ _ _ _ hi).eqSymm
  exact retract_product_at f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hom ret
    (coeff_map_power f _ _ _ _ _ _ _ _ _ _ _ hom) image hi

#print axioms retract_word_rescale

end LeanProofs.IPRA.Algebra.FiniteSeries
