import IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation
import IPRADerivations.Core.SubstCommand

/-!
# Clipping valuations to a fixed interval

Clip v to [G,G+c] before summing errors. Clipping preserves a
one-sided additive bound. A bound strictly below the upper endpoint
then applies to the original v.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {G c u v w d : PTm n}

def valClip (G c v : PTm n) := valMin (valMax G v) (valAdd G c)
ipra_subst valClip [subst_valMin,subst_valMax,subst_valAdd]

theorem valClip_lower (G c v : PTm n) : Γ ⊢[PRAAx] valLE G (valClip G c v) :=
  valLE_min (valMax_ge_left _ _) (valAdd_le_left _ _)

theorem valClip_upper (G c v : PTm n) : Γ ⊢[PRAAx] valLE (valClip G c v) (valAdd G c) :=
  valMin_le_right _ _

theorem valClip_low (c : PTm n) (h : Γ ⊢[PRAAx] valLE v G) :
    Γ ⊢[PRAAx] valLE (valClip G c v) G :=
  valLE_trans (valMin_le_left _ _) (valMax_le (valLE_refl _) h)

theorem valClip_change (G c u v : PTm n) :
    Γ ⊢[PRAAx] valLE (valClip G c u) (valAdd (valClip G c v) c) :=
  valLE_trans (valClip_upper _ _ _) (valAdd_mono (valClip_lower _ _ _) (valLE_refl _))

theorem valClip_mono_add (G c : PTm n) (h : Γ ⊢[PRAAx] valLE u (valAdd v d)) :
    Γ ⊢[PRAAx] valLE (valClip G c u) (valAdd (valClip G c v) d) := by
  refine valLE_trans (valMin_mono ?_ (valAdd_le_left _ _)) (valMin_add_right _ _ _).andE₂
  exact valMax_le (valLE_trans (valMax_ge_left _ _) (valAdd_le_left _ _))
    (valLE_trans h (valAdd_mono (valMax_ge_right _ _) (valLE_refl _)))

theorem valLE_of_valClip (h : Γ ⊢[PRAAx] valLE (valClip G c v) w)
    (small : Γ ⊢[PRAAx] valLT w (valAdd G c)) : Γ ⊢[PRAAx] valLE v w :=
  valLE_trans (valMax_ge_right _ _)
    (valLE_congr (valEq_of_eq (valMin_eq_of_lt h small)) (valEq_refl _) h)

#print axioms valClip_mono_add
#print axioms valLE_of_valClip

end LeanProofs.IPRA.Analysis.Polynomials.Valuations
