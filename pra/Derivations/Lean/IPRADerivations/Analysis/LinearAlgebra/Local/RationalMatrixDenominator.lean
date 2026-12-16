import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Clearing all entries of a rectangular rational matrix -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixDenominator

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents)
open RationalArithmetic (multiply multiply_guard represents)
open RationalColumnDenominator (scale subst_scale cleared at_column at_row)
open RationalDeterminantPrimeIntegral (integerRow)
open RationalIntegralBlocks (integerRect)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_at)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalSignedInteger (code_of_value)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clear (A p q : PTm n) := scale A p q

ipra_subst clear [subst_scale]

theorem positive (A p q : PTm n) : Γ ⊢[PRAAx] le one (clear A p q) :=
  (cleared A p q).andE₁

theorem integer_of_representation {x D : PTm n} {u : ZT n}
    (hd : Γ ⊢[PRAAx] le one D) (rep : Γ ⊢[PRAAx] represents x u D) :
    Γ ⊢[PRAAx] denominatorOf (multiply (natCode D) x) ≐ one := by
  have value : Γ ⊢[PRAAx] represents (multiply (natCode D) x) u one := by
    apply DiophantineNumberTheory.MinkowskiCenters.integer_cancel D _ _ hd
    have e := ZT.toZ_eq (RationalRepresentations.represents_multiply _ _ _ _ _ _
      (natCode_represents D) rep)
    apply ZT.derive
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,Q.mk_one,map_mul,map_one] at e ⊢
    linear_combination e
  exact (denominatorOf_congr (code_of_value (multiply_guard _ _) value)).eqTrans
    (congrSucc (snd_pair _ zero))

theorem integer (A p q : PTm n) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (clear A p q)) A p q) p q := by
  unfold integerRect integerRow
  ipra_enter [hi,hj] using [subst_denominatorOf,subst_cell,subst_scaleMat,subst_natCode,subst_clear]
  ipra_scope [i,j] sh Δ shifting [A,p,q]
  have h := cleared (Γ := Δ) A' p' q'
  exact (denominatorOf_congr (scaleMat_at _ _ _ _ i j hi hj)).eqTrans
    (integer_of_representation h.andE₁ (at_row (at_column h.andE₂ hj) hi))

#print axioms positive
#print axioms integer

end LeanProofs.IPRA.Analysis.RationalMatrixDenominator
