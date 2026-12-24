import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeIndexEquality

/-! # Membership in a sublattice of no larger index

The index of A divides the positive index of B. An upper bound
in the opposite direction gives equality and hence membership in B. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B d X : PTm n}

theorem minimal_index_mem (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (ib : Γ ⊢[PRAAx] integerRect B d d)
    (pb : Γ ⊢[PRAAx] le one (weight B d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (incl : Γ ⊢[PRAAx] columnsIn A B d d)
    (bound : Γ ⊢[PRAAx] le (weight B d) (weight A d)) (mem : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem B d X := by
  have f := factor_of_columns ia pa ib incl
  have div := dvd_of_multiple (weight_factor ia f.andE₁ ib f.andE₂).eqSymm
  have eq := le_antisymm (dvd_le_of_pos div (Common.pos_of_one_le pb)) bound
  have span := sameLattice_of_index ia pa ib incl eq
  exact sameLattice_mem ib pb ia pa hd ix (sameLattice_symm span) mem

#print axioms minimal_index_mem

end LeanProofs.IPRA.Analysis.RationalCosetCode
