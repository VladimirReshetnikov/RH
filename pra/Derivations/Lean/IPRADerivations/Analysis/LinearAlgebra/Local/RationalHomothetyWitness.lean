import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyAssociate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNormalization
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRadius

/-! # Bounding the homothety search

A multiplier can have arbitrarily large coefficients even at fixed norm.
Normalize the denominator and move the numerator into the finite box by a
unit of the order. Stability of B keeps the target lattice unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalColumnSearch (count read read_integer subst_count subst_read)
open RationalCosetCode (sameLattice homothetyNumerator normalize_homothety)
open RationalDeterminantFamily (boundedEntries)
open RationalGaugeMinimum (balanceBound subst_balanceBound)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B X b U V : PTm n}

def multiplierRadius (e d D A B : PTm n) :=
  balanceBound d D e * succ (targetNorm A B d)

ipra_subst multiplierRadius [subst_balanceBound,subst_targetNorm]

theorem homothety_witness (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (pa : Γ ⊢[PRAAx] le one (weight A d))
    (ib : Γ ⊢[PRAAx] integerRect B d d) (pb : Γ ⊢[PRAAx] le one (weight B d))
    (stable : Γ ⊢[PRAAx] stableLattice E B d)
    (hb : Γ ⊢[PRAAx] le one b) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    let H := multiplierRadius e d D A B
    let j := orbitIndex E e d D H (homothetyNumerator A B V e d)
    Γ ⊢[PRAAx] lt j (count d H) ⋏ multiplierTest E A B d (read d H j) := by
  intro H j
  ipra_rcases normalize_homothety field.andE₁.andE₁ ie ia ib pb hb live span as ⟨iy,ly,_,normSpan⟩
  have eq := homothety_norm base ia ib pb hd iy normSpan
  ipra_rcases orbit_index_spec field base ie cap hd iy ly (Order.le_of_eq eq)
    (cutoff_self _ hd) (le_refl _) as ⟨lt,_,inv,mul⟩
  have h := homothety_associate field.andE₁ base ib pb hd stable inv mul normSpan
  exact .andI lt (multiplier_of_span base ia pa ib pb hd (read_integer d H j) h)

#print axioms subst_multiplierRadius
#print axioms homothety_witness

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
