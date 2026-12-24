import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIntegral

/-! # Testing lattice stability on basis products

For each standard column test that its action sends the lattice
generators into the lattice. Factoring the resulting matrix over
the integers extends the test to every lattice member. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn subst_columnsIn factorMatrix factor_of_columns
  latticeMem product_of_code_zero latticeMem_image)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_mul)
open RationalMatrixAlgebra (matEq matMul subst_matMul matEq_trans matEq_symm matMul_assoc matMul_congr_right)
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol regRep subst_regRep algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e A d X U j : PTm n}

def basisAction (E d j : PTm n) := regRep E d (stdCol d j)

ipra_subst basisAction [subst_regRep,subst_stdCol]

def stableLattice (E A d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    columnsIn (Syn.shift A) (matMul (basisAction (Syn.shift E) (Syn.shift d) (var 0))
      (Syn.shift A) (Syn.shift d) (Syn.shift d) (Syn.shift d)) (Syn.shift d) (Syn.shift d))

ipra_subst stableLattice [subst_columnsIn,subst_matMul,subst_basisAction]

theorem stable_at (stable : Γ ⊢[PRAAx] stableLattice E A d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] columnsIn A (matMul (basisAction E d j) A d d d) d d := by
  ipra_elim stable at j with [hj] using [stableLattice,subst_columnsIn,subst_matMul,subst_basisAction]

theorem stable_factor (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (stable : Γ ⊢[PRAAx] stableLattice E A d) (hj : Γ ⊢[PRAAx] lt j d) :
    let G := matMul (basisAction E d j) A d d d
    let T := factorMatrix A G d d
    Γ ⊢[PRAAx] integerRect T d d ⋏ matEq (matMul A T d d d) G d d :=
  factor_of_columns ia nz (integer_mul (integer_regular base (integer_standard hj)) ia)
    (stable_at stable hj)

theorem stable_basis (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mem : Γ ⊢[PRAAx] latticeMem A d X)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] latticeMem A d (algMul E d (stdCol d j) X) := by
  have f := stable_factor base ia nz stable hj
  have p := product_of_code_zero ia nz ix mem
  refine latticeMem_image ia nz hd f.andE₁ f.andE₂ p.andE₁
    (integer_product base (integer_standard hj) ix) ?_
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matMul_congr_right (basisAction E d j) d d one (matEq_symm p.andE₂))

#print axioms subst_basisAction
#print axioms subst_stableLattice
#print axioms stable_at
#print axioms stable_factor
#print axioms stable_basis

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
