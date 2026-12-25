import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianCoordinateBounds
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedScaling
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Scaled rational differences from one complex distance bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianRationalMetric (qsub distanceBounded bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (add_congr)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z w A Q : PTm n}

theorem scaled_coordinates (hq : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] distanceBounded z w A Q) :
    Γ ⊢[PRAAx] bounded (embed (multiply (natCode Q) (subtract (fstT z) (fstT w)))) A one ⋏
      bounded (embed (multiply (natCode Q) (subtract (sndT z) (sndT w)))) A one := by
  have b := coordinates_bound (z := qsub z w) hq h
  have r : Γ ⊢[PRAAx] fstT (qsub z w) ≐ subtract (fstT z) (fstT w) :=
    (fst_pair _ _).eqTrans (add_congr (.eqRefl _) (fst_pair _ _))
  have s : Γ ⊢[PRAAx] sndT (qsub z w) ≐ subtract (sndT z) (sndT w) :=
    (snd_pair _ _).eqTrans (add_congr (.eqRefl _) (snd_pair _ _))
  exact .andI
    (clear_scale hq (bound_congr (embed_congr r) (.eqRefl _) (.eqRefl _) b.andE₁))
    (clear_scale hq (bound_congr (embed_congr s) (.eqRefl _) (.eqRefl _) b.andE₂))

#print axioms scaled_coordinates

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
