import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFockScalar

/-! # Integral flag coordinates from the initial vector

The scaling factor and the coordinates are both computed from the
labelled diagram. The coordinates depend linearly on the input.
Positivity and a size estimate for the factor are separate tasks. -/

set_option autoImplicit false
set_option maxHeartbeats 740000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect)
open GaussianFillingExtension (fits)
open GaussianMultinomialWeights (fock_integer)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same)
open TerminalFillingProductAction (retainedFillingCount fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y X k : PTm n} {g : PTm 2}

theorem fock_lattice (hd : Γ ⊢[PRAAx] fillingValid D d)
    (fit : Γ ⊢[PRAAx] fits D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (hx : Γ ⊢[PRAAx] integerRect X (retainedFillingCount D d) k) :
    let L := labelled g D E d M y
    let N := coordinateCount E M
    let H := fockHorizon L d N
    let r := retainedFillingCount D d
    let B := flagBuffer L d H
    let a := fockScalar g D E d M y
    let Z := GaussianIntegerProjection.coordinates B (weightTable L d N H) X r (succ H) k
    Γ ⊢[PRAAx] integerRect Z (succ H) k ⋏ same
      (matScale a (rightMap (flagProjection L d) X r r k) r k) (rightMap B Z r (succ H) k) r k := by
  intro L N H r B a Z
  exact flag_buffer_lattice H hd c h init hx (T := weightTable L d N H) (a := a)
    (fock_integer _ _ _ _) (fock_commutes hd c h) (fock_seed hd fit c h)

#print axioms fock_lattice

end LeanProofs.IPRA.Analysis.GaussianFillingAction
