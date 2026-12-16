import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldTests

/-! # Possible widths of the middle block of a cut

Both the equalizer and the common kernel have dimension divisible by
the field degree. Their difference fits in the two test blocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.ProjectiveVectorUnique (mul_of_add)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub)
open RationalExceptionalImage (certificate)
open RationalIndependentColumns (split_width_le)
open RationalMatrixAlgebra
open RationalSymmetricFactorization (symmetric positivePivots)
open private two_blocks from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFieldTests

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a P H U V G m τ M f R k : PTm n}

theorem block_widths {q w i : PTm n}
    (width : Γ ⊢[PRAAx] q ≐ w*i) (cap : Γ ⊢[PRAAx] le q (two*w)) :
    Γ ⊢[PRAAx] q ≐ zero ⋎ (q ≐ w ⋎ two*w ≐ q) := by
  ipra_rcases two_blocks width (.eqRefl _) cap as small | full with [width]
  · ipra_rcases eq_or_ne i zero as z | ne with [width,small]
    · exact .orI₁ (width.eqTrans ((congrMul (.eqRefl w) z).eqTrans (mul_zero w)))
    have pos := mul_le_mul_left w (OrderTactics.one_le_of_ne_zero ne)
    exact .orI₂ (.orI₁ (le_antisymm small (le_congr (Common.mul_one_right w) width.eqSymm pos)))
  exact .orI₂ (.orI₂ full)

theorem middle_widths (x : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P (k*(two*f))) (pp : Γ ⊢[PRAAx] positivePivots P (k*(two*f)))
    (data : Γ ⊢[PRAAx] x.prepared P H U V G (k*(two*f)) (two*(two*f)) m τ M f)
    (cert : Γ ⊢[PRAAx] certificate (matMul G x.extra (two*(two*f)) (k*(two*f)) x.q) R (two*(two*f)) x.q)
    (field : Γ ⊢[PRAAx] isRatField E a (two*f))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) V)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat E a two k (two*f) G) :
    Γ ⊢[PRAAx] x.q ≐ zero ⋎ (x.q ≐ two*f ⋎ two*(two*f) ≐ x.q) := by
  have rel := matEq_symm (matMul_id_left (Γ := Γ) G (two*(two*f)) (k*(two*f)))
  have common := x.field_width sp pp data cert field hu hv hg (.eqRefl _) (.eqRefl _) rel rel
  have ker := RationalBlockRank.kernel field (isBlockAlgMat_sub hu hv) sp pp
  have width := mul_of_add (ker.eqSymm.eqTrans (data.andE₂.andE₁.eqTrans (congrAdd common (.eqRefl x.q))))
  exact block_widths width (split_width_le (test_inverse cert))

#print axioms middle_widths

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
