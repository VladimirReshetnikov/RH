import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnBudget
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalGridRounding
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Centered digits for signed integral entries

Translation by H sends the closed interval from −H to H into
the digits of radix 2H+1. Subtracting the center recovers the
rational value even for noncanonical integer codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalColumnSearch

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance (absd_le)
open LeanProofs.IPRA.IntOrder (zabs_congr)
open GaussianRationalGridRounding (shifted subst_shifted box_of_signed shifted_eq shifted_bound)
open GaussianSignedScalar (code_numerator)
open RationalArgmin (rationalEq)
open RationalArithmetic (recode add_guard)
open RationalColumnBudget (scalar subst_scalar)
open RationalDivision (subtract rationalEq_recode rationalEq_trans rationalEq_of_eq)
open RationalIntegerNormalization (integerCode integerCode_congr subst_normalize)
open RationalRepresentations (scalar_congr scalar_add_same represents_negative)
open RationalSignedInteger (natCode natCode_represents code_of_value normalize_one)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H t u : PTm n}

def radix (H : PTm n) := succ (two*H)
def shift (H t : PTm n) := shifted (numeratorOf t).pos (numeratorOf t).neg one H

ipra_subst radix
ipra_subst shift [subst_shifted,numeratorOf]

theorem shift_lt (h : Γ ⊢[PRAAx] le (scalar t) H) :
    Γ ⊢[PRAAx] lt (shift H t) (radix H) := by
  have box := box_of_signed (numeratorOf t) one H (le_congr (.eqRefl _) (Common.mul_one_right H).eqSymm h)
  exact Order.lt_succ_of_le (le_congr (.eqRefl _) (Common.mul_one_right _) (shifted_bound _ _ _ _ box))

theorem subtract_code (u v : PTm n) :
    Γ ⊢[PRAAx] subtract (natCode u) (natCode v) ≐ integerCode ⟨u,v⟩ := by
  have e : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat u + -ZT.ofNat v) ⟨u,v⟩ :=
    congrAdd (add_zero u) (zero_add v).eqSymm
  exact code_of_value (add_guard _ _) (scalar_congr (.eqRefl _) e (.eqRefl one)
    (scalar_add_same _ _ _ _ one (le_refl one) (natCode_represents u)
      (represents_negative _ _ _ (natCode_represents v))))

theorem recover (den : Γ ⊢[PRAAx] denominatorOf t ≐ one)
    (h : Γ ⊢[PRAAx] le (scalar t) H) :
    Γ ⊢[PRAAx] rationalEq (subtract (natCode (shift H t)) (natCode H)) t := by
  have box := box_of_signed (numeratorOf t) one H (le_congr (.eqRefl _) (Common.mul_one_right H).eqSymm h)
  have e := shifted_eq (numeratorOf t) one H H box (Common.mul_one_right H)
  have r : Γ ⊢[PRAAx] recode t ≐ integerCode (numeratorOf t) := by
    unfold recode
    ipra_rw [den] using [subst_normalize]
    exact normalize_one _
  exact rationalEq_trans (rationalEq_of_eq ((subtract_code _ _).eqTrans
    (r.eqTrans (integerCode_congr e)).eqSymm)) (rationalEq_recode _)

theorem centered_le (hu : Γ ⊢[PRAAx] le u (two*H)) :
    Γ ⊢[PRAAx] le (scalar (subtract (natCode u) (natCode H))) H := by
  ipra_rw [subtract_code u H] using [subst_scalar]
  have top : Γ ⊢[PRAAx] le u (H+H) := le_congr (.eqRefl _) (by ipra_ring) hu
  exact le_congr (zabs_congr (ZT.toZ_eq (code_numerator ⟨u,H⟩))).eqSymm (.eqRefl _)
    (absd_le top (le_add_left H u))

#print axioms shift_lt
#print axioms subtract_code
#print axioms recover
#print axioms centered_le

end LeanProofs.IPRA.Analysis.RationalColumnSearch
