import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetPreimage

/-! # Evaluate the lattice key on the residues of any integral column

Find the word at the column's own pair of labels. Its residue key
must agree with the input, so reading that key recovers the pair.
The quotient by the block width gives the original coset label. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLatticeBox (rectKey readRect_integer)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X : PTm n}

theorem key_of_residue (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] inst2 key (rectKey X d one (weight A d)) (pairT A d) ≐ placed A d X := by
  have h := hit ia nz hd ix (lift_integer ia nz ix)
  exact key_of_hit nz h (placed_same ia nz hd (readRect_integer _ _ _ _) ix h.andE₂)

theorem quotient_of_residue (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] quo (inst2 key (rectKey X d one (weight A d)) (pairT A d)) (width A d) ≐
      code A d X :=
  (congrAp2 quoF (key_of_residue ia nz hd ix) (.eqRefl _)).eqTrans
    (pair_fst (Common.pos_of_one_le (pw_one_le nz (pred d))) (slot_lt ia nz hd (lift_integer ia nz ix)))

#print axioms key_of_residue
#print axioms quotient_of_residue

end LeanProofs.IPRA.Analysis.RationalCosetCode
