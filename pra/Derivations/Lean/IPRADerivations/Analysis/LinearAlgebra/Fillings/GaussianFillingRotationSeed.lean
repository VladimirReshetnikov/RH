import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRotationValue
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRowDenominator
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeedInsertion
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSignedSeed

/-! # Recovering a branch seed by inserting a common row

Insert the last basis vector in each positive column, then rotate
it into the first positive position. The pairing with the desired
seed is an explicit sign, so the two unit columns agree up to that
sign. The proof applies to all the groups simultaneously. -/

set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 31000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFillingAction (operator signed_seed seedAt_integer)
open GaussianIntegerCells (canonicalCells_of_integerRect)
open GaussianRationalRightMapRank (rightMap)
open GaussianScalarDeterminantLaplace (unitSign unit_sign_cases)
open GaussianSignedGram (twice)
open SpreadCodedMatrixAlgebra (matScale matScale_congr)
open SpreadMatrixTrace (same pre chain flip)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D d : PTm n}

theorem rotation_seed (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (ba : Γ ⊢[PRAAx] branches A B d) (ra : Γ ⊢[PRAAx] room A B d)
    (bd : Γ ⊢[PRAAx] branches D C d) (rd : Γ ⊢[PRAAx] room D C d)
    (t : Γ ⊢[PRAAx] commonRows A D B C d) :
    let m := retainedFillingCount D d
    let k := retainedFillingCount A d
    let U := operator D (permutations A d) d
    let X := rightMap (embedding A D d) (branchSeed A B d) m k one
    let s := unitSign (rotationCount A D C d)
    Γ ⊢[PRAAx] same (branchSeed D C d) (matScale s (rightMap U X m m one) m one) m one := by
  intro m k U X s
  have va := newColumns_valid ba ra
  have vd := newColumns_valid bd rd
  have inc := newColumns_increasing (Γ := Γ) A B d
  have p := extend_valid b va inc
  have sign := unit_sign_cases (Γ := Γ) (rotationCount A D C d)
  have move := signed_seed hd (permutations_unitary r) vd (newColumns_increasing _ _ _)
    p.andE₁ p.andE₂ (rotation_value r t) sign
  have ins := pre U m (insert_seed ha b va inc)
  have can := canonicalCells_of_integerRect (seedAt_integer hd vd)
  exact chain (flip (twice sign can)) (matScale_congr (.eqRefl s) (flip (chain ins move)))

#print axioms rotation_seed

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
