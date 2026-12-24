import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalSample

/-! # A linear norm bound for the principal sample

The factor depends only on the order. Taking a successor
makes it positive even without a separate estimate on D. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D y i j : PTm n}

def densityFactor (e d D : PTm n) := succ (pw (factor d D * translateFactor e d D) d)

ipra_subst densityFactor [subst_factor,subst_translateFactor]

theorem densityFactor_pos (e d D : PTm n) : Γ ⊢[PRAAx] le one (densityFactor e d D) :=
  Common.one_le_succ _

theorem sample_norm (ord : Γ ⊢[PRAAx] orderData E e d D) (y i : PTm n) :
    Γ ⊢[PRAAx] le (norm E d (principalSample e d D y i)) (densityFactor e d D * y) := by
  have upper := norm_le_height ord.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₁
    (sample_integer ord y i)
  have size := translate_height D ord.andE₂.andE₂.andE₁ (principalDigit_integer d y i)
    (principalDigit_height d y i)
  have side := le_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (mul_le_mul_left (factor d D) size)
  have normBound := le_congr (.eqRefl _) (pw_mul_bases _ _ _).eqSymm upper
  refine le_trans normBound (le_trans (pw_le_pw d side) ?_)
  have rootBound := (bounds y ord.andE₂.andE₂.andE₂.andE₂).andE₁
  exact le_congr (pw_mul_bases _ _ _).eqSymm (.eqRefl _)
    (le_trans (mul_le_mul_left _ rootBound) (mul_le_mul_right _ (le_succ_self _)))

#print axioms densityFactor_pos
#print axioms sample_norm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
