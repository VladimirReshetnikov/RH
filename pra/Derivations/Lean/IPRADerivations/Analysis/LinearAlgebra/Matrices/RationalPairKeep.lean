import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairRequiredBit

/-! # Select positive pairings with the required labels at enabled outputs -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (subst_left rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)} {mixed : Bool} {g a j A : PTm n}

def keep (mixed : Bool) (g a j A : PTm n) : PTm n :=
  g * (requiredBit mixed a j *
    monus (RationalArgmin.left A (natCode zero)) (RationalArgmin.left (natCode zero) A))

ipra_subst keep [subst_requiredBit,subst_left,subst_natCode]

theorem keep_of (hg : Γ ⊢[PRAAx] neg (g ≐ zero)) (hr : Γ ⊢[PRAAx] required mixed a j)
    (hp : Γ ⊢[PRAAx] neg (rationalLE A (natCode zero))) :
    Γ ⊢[PRAAx] neg (keep mixed g a j A ≐ zero) := by
  unfold keep
  unfold rationalLE le at hp
  ipra_rw [requiredBit_of hr,one_mul]
  ipra_pos with [hg,hp]

theorem of_keep (h : Γ ⊢[PRAAx] neg (keep mixed g a j A ≐ zero)) :
    Γ ⊢[PRAAx] neg (g ≐ zero) ⋏ required mixed a j ⋏ neg (rationalLE A (natCode zero)) := by
  have parts := Order.factors_ne_zero h
  have pair := Order.factors_ne_zero parts.andE₂
  exact .andI parts.andE₁ (.andI (of_requiredBit pair.andE₁) pair.andE₂)

#print axioms keep_of
#print axioms of_keep

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies.PairData
