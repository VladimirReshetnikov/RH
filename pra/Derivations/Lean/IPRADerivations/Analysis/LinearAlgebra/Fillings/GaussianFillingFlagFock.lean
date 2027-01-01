import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagWeights
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianMultinomialCommute

/-! # The weighted Gram operator of a flag coefficient buffer

For a compatible action and its adjoint on the integer power grid,
the multinomial kernel identity implies commutation with the Gram
operator weighted by the product of the digit factorials. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianMultinomialWeights (kernel fock)
open GaussianRationalRightMapRank (rightMap)
open GaussianReproducingKernel (cross rowGram multinomial_commute)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same)
open SpreadOrthogonalProjector (adjoint)
open TerminalDiagramRadix (diagramDegree)
open TerminalFillingProductAction (retainedFillingCount fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y : PTm n} {g : PTm 2}

theorem flag_buffer_commute (H : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    {A Z Z' : PTm n} :
    let L := labelled g D E d M y
    let t := diagramDegree L d
    let r := retainedFillingCount D d
    let m := succ H
    let N := coordinateCount E M
    let B := flagBuffer L d H
    let W := GaussianVandermondeSolve.matrix m
    let K := kernel (succ t) N t m
    let U := rowGram B (fock (succ t) N t m) r m
    (Γ ⊢[PRAAx] same (cross K W Z m m) (cross K Z' W m m) m m) →
    (Γ ⊢[PRAAx] same (rightMap A (rightMap B W r m m) r r m) (rightMap B Z r m m) r m) →
    (Γ ⊢[PRAAx] same (rightMap (adjoint A r r) (rightMap B W r m m) r r m)
      (rightMap B Z' r m m) r m) →
    (Γ ⊢[PRAAx] same (rightMap A U r r r) (rightMap U A r r r) r r) := by
  have weights := flag_weights H hd c h
  dsimp only at weights ⊢
  exact multinomial_commute (B := flagBuffer (labelled g D E d M y) d H)
    (T := succ (diagramDegree (labelled g D E d M y) d)) (N := coordinateCount E M)
    (t := diagramDegree (labelled g D E d M y) d) (m := succ H) (b := retainedFillingCount D d)
    (A := A) (Z := Z) (Z' := Z') weights

#print axioms flag_buffer_commute

end LeanProofs.IPRA.Analysis.GaussianFillingAction
