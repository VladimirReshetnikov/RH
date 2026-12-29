import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowEnergySum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionRows

/-! # Recovering the translated rows from a Gram sum

The energy of each individual translate is bounded by the total.
Consequently the computed kernel of the total lies in the kernel
of each translate. This supplies actual row coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalInnerInverse (inRows kernel_zero factor_zero)
open RationalMatrixAlgebra (matMul)
open RationalMatrixTraceAndProjectors (rowEnergy subst_rowEnergy rowEnergy_gram_nonneg
  zero_of_rowEnergy_gram rowEnergy_of_kill energiesNonnegative rowEnergy_sum_nonneg rowEnergy_le_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2} {R V N m y g : PTm n}

theorem translatedGram_energies (U : PTm 2) (R N m y V : PTm n) :
    Γ ⊢[PRAAx] energiesNonnegative (orbitGramBody U) N (pairT R (pairT m y)) V m := by
  unfold energiesNonnegative
  ipra_enter [_hg] using [subst_rationalLE,subst_scalarZero,subst_rowEnergy,subst_inst2,subst_pairT]
  ipra_rw [orbitGramBody_at] using [subst_rationalLE,subst_rowEnergy]
  exact rowEnergy_gram_nonneg _ _ _

theorem orbitGram_nonneg (U : PTm 2) (R N m y V : PTm n) :
    Γ ⊢[PRAAx] rationalLE scalarZero (rowEnergy (orbitGram U R N m y) V m) :=
  rowEnergy_sum_nonneg (translatedGram_energies U R N m y V)

theorem translatedGram_le (U : PTm 2) (R m y V : PTm n) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] rationalLE (rowEnergy (translatedGram U R m y g) V m)
      (rowEnergy (orbitGram U R N m y) V m) := by
  have e := rowEnergy_le_sum (translatedGram_energies U R N m y V) hg
  ipra_rw [orbitGramBody_at] at e using [subst_rationalLE,subst_rowEnergy]
  exact e

theorem translated_rows (U : PTm 2) (R m y : PTm n) (hg : Γ ⊢[PRAAx] lt g N) :
    Γ ⊢[PRAAx] inRows (orbitGram U R N m y) (matMul R (inst2 U g y) m m m) m m m := by
  have z := rowEnergy_of_kill (Γ := Γ) (kernel_zero (orbitGram U R N m y) m m)
  exact factor_zero (zero_of_rowEnergy_gram (transitive (translatedGram_le U R m y _ hg) z))

#print axioms orbitGram_nonneg
#print axioms translatedGram_le
#print axioms translated_rows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
