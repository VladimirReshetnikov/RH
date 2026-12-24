import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeSpan

/-! # A lattice inclusion at equal positive index is an equality

The coordinate matrix has absolute determinant one. Its signed adjugate
therefore witnesses the reverse inclusion. Conversely any two integral
changes of generators give mutual divisibility of the indices. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDivision (rationalEq_of_eq)
open RationalIntegralAdjugate (weight adj integral)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra (matEq_refl matEq_trans)
open RationalSignedInteger (natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B d U V : PTm n}

theorem sameLattice_of_index (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (ib : Γ ⊢[PRAAx] integerRect B d d)
    (incl : Γ ⊢[PRAAx] columnsIn A B d d)
    (same : Γ ⊢[PRAAx] weight A d ≐ weight B d) :
    let T := factorMatrix A B d d
    Γ ⊢[PRAAx] sameLattice A B d T (adj T d) := by
  have f := factor_of_columns ia pa ib incl
  have eq := ipra_chain [weight_factor ia f.andE₁ ib f.andE₂, ← same,
    ← Common.mul_one_right (weight A d)]
  have unit := Common.mul_cancel_eq (Common.pos_of_one_le pa) eq
  have pos := le_congr (.eqRefl _) unit.eqSymm (le_refl one)
  refine .andI f.andE₁ (.andI (integral f.andE₁ pos) (.andI f.andE₂ ?_))
  exact ipra_chain matEq_trans [transfer_adjugate f.andE₁ pos f.andE₂,
    scaleMat_congr_matEq (rationalEq_of_eq (natCode_congr unit)) (matEq_refl A d d),
    scaleMat_one A d d]

theorem sameLattice_weight (ia : Γ ⊢[PRAAx] integerRect A d d)
    (ib : Γ ⊢[PRAAx] integerRect B d d) (h : Γ ⊢[PRAAx] sameLattice A B d U V) :
    Γ ⊢[PRAAx] weight A d ≐ weight B d := by
  unfold sameLattice at h
  ipra_rcases h as ⟨iu,iv,f,g⟩
  exact dvd_antisymm (dvd_of_multiple (weight_factor ia iu ib f).eqSymm)
    (dvd_of_multiple (weight_factor ib iv ia g).eqSymm)

theorem mutual_columns_weight (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (ib : Γ ⊢[PRAAx] integerRect B d d)
    (pb : Γ ⊢[PRAAx] le one (weight B d)) (ab : Γ ⊢[PRAAx] columnsIn A B d d)
    (ba : Γ ⊢[PRAAx] columnsIn B A d d) :
    Γ ⊢[PRAAx] weight A d ≐ weight B d := by
  have f := factor_of_columns ia pa ib ab
  have g := factor_of_columns ib pb ia ba
  exact sameLattice_weight (U := factorMatrix A B d d) (V := factorMatrix B A d d) ia ib
    (.andI f.andE₁ (.andI g.andE₁ (.andI f.andE₂ g.andE₂)))

#print axioms sameLattice_of_index
#print axioms sameLattice_weight
#print axioms mutual_columns_weight

end LeanProofs.IPRA.Analysis.RationalCosetCode
