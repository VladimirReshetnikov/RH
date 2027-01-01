import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagLattice
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagPadding
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagWeights

/-! # Integral coordinates from a weighted flag buffer

Keep the projection onto the original coefficient span while allowing
the weight to act on a buffer of a different width. The adjoint of the
buffer absorbs that projection, so one scalar test on the seed still
supplies explicit integral coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect)
open GaussianIntegerProjection (integer_coordinates)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianReproducingKernel (rowGram subst_rowGram)
open SpreadCodedMatrixAlgebra (matScale rightMap_scale_left)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same chain flip post pre assoc star reverse_product)
open SpreadOrthogonalProjector (adjoint)
open TerminalFillingProductAction (retainedFillingCount fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y X k T a : PTm n} {g : PTm 2}

theorem flag_buffer_adjoint (D d H : PTm n) :
    let r := retainedFillingCount D d
    let X := adjoint (flagBuffer D d H) r (succ H)
    Γ ⊢[PRAAx] same (rightMap X (flagProjection D d) (succ H) r r) X (succ H) r :=
  chain (pre _ _ (flip (flag_orthogonal D d).andE₁))
    (chain (flip (reverse_product _ _ _ _ _)) (star (flag_buffer_fixed D d H)))

theorem flag_buffer_gram_fixed (D d H T : PTm n) :
    let r := retainedFillingCount D d
    let U := rowGram (flagBuffer D d H) T r (succ H)
    Γ ⊢[PRAAx] same (rightMap U (flagProjection D d) r r r) U r r :=
  chain (assoc _ _ _ _ _ _ _) (pre (flagBuffer D d H) _
    (chain (assoc _ _ _ _ _ _ _) (pre T _ (flag_buffer_adjoint D d H))))

theorem flag_buffer_lattice (H : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (hx : Γ ⊢[PRAAx] integerRect X (retainedFillingCount D d) k) :
    let L := labelled g D E d M y
    let B := flagBuffer L d H
    let P := flagProjection L d
    let r := retainedFillingCount D d
    let t := succ H
    let U := rowGram B T r t
    let Z := GaussianIntegerProjection.coordinates B T X r t k
    (Γ ⊢[PRAAx] integerRect T t t) →
    (Γ ⊢[PRAAx] commutesGrouped g U D d y) →
    (Γ ⊢[PRAAx] same (rightMap U (seed D d) r r one) (matScale a (seed D d) r one) r one) →
    (Γ ⊢[PRAAx] integerRect Z t k ⋏
      same (matScale a (rightMap P X r r k) r k) (rightMap B Z r t k) r k) := by
  intro L B P r t U Z hw commute scalar
  refine .andI (integer_coordinates (buffer_integer g D E d M y H) hw hx) ?_
  have scale := flag_scalar_of_seed hd c h init commute scalar
  have fixed := flag_buffer_gram_fixed (Γ := Γ) (labelled g D E d M y) d H T
  ipra_rw [labelled_count g D E d M y] at fixed using [subst_same,subst_rightMap,subst_rowGram]
  refine chain (flip (rightMap_scale_left _ _ _ _ _ _)) ?_
  refine chain (post X k (chain (flip scale) fixed)) ?_
  exact chain (assoc _ _ _ _ _ _ _) (pre B r (assoc _ _ _ _ _ _ _))

#print axioms flag_buffer_adjoint
#print axioms flag_buffer_gram_fixed
#print axioms flag_buffer_lattice

end LeanProofs.IPRA.Analysis.GaussianFillingAction
