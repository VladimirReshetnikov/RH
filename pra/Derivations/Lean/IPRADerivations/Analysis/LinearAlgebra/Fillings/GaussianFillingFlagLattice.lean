import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagIntegral
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagScalar
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianIntegerProjection

/-! # Testing an integral projection multiplier on a single flag

The coefficient columns generate an integral lattice. If their
weighted Gram operator commutes with grouped actions, testing a
scalar on the initial flag gives integral coordinates for the
scaled projection of any integer matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCells (integerRect canonicalCells_of_integerRect)
open GaussianIntegerProjection (expansion integer_coordinates)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianReproducingKernel (rowGram)
open SpreadCodedMatrixAlgebra (matScale subst_matScale)
open SpreadMassFibers (covers)
open SpreadMatrixTrace (same subst_same)
open SpreadProjectorSize (subst_onto)
open TerminalFillingProductAction (retainedFillingCount fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y X k H a : PTm n} {g : PTm 2}

theorem flag_lattice (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (init : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (hx : Γ ⊢[PRAAx] integerRect X (retainedFillingCount D d) k) :
    let L := labelled g D E d M y
    let B := flagTable L d
    let P := flagProjection L d
    let r := retainedFillingCount D d
    let t := succ (flagDegree L d)
    let U := rowGram B H r t
    let Z := GaussianIntegerProjection.coordinates B H X r t k
    (Γ ⊢[PRAAx] integerRect H t t) →
    (Γ ⊢[PRAAx] commutesGrouped g U D d y) →
    (Γ ⊢[PRAAx] same (rightMap U (seed D d) r r one) (matScale a (seed D d) r one) r one) →
    (Γ ⊢[PRAAx] integerRect Z t k ⋏
      same (matScale a (rightMap P X r r k) r k) (rightMap B Z r t k) r k) := by
  intro L B P r t U Z hw commute scalar
  have hb := labelled_integer (Γ := Γ) g D E d M y
  refine .andI (integer_coordinates hb hw hx) ?_
  have scale := flag_scalar_of_seed hd c h init commute scalar
  dsimp only [flagProjection] at scale
  unfold P L flagProjection
  ipra_rw [labelled_count g D E d M y] at scale using
    [subst_same,subst_rightMap,subst_matScale,subst_onto]
  ipra_rw [labelled_count g D E d M y] using [subst_same,subst_rightMap,subst_matScale,subst_onto]
  exact expansion X k (labelled_table_shape D d g E M y) (canonicalCells_of_integerRect hb) scale

#print axioms flag_lattice

end LeanProofs.IPRA.Analysis.GaussianFillingAction
