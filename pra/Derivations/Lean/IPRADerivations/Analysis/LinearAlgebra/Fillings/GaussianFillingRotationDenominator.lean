import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingProjectionDenominator
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRotationSeed

/-! # Transfer of a denominator for the actual branching vector

The smaller diagram supplies the denominator. Insertion, the
grouped row permutation and the resulting sign are all integral.
None of these three operations increases that denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingAction
open GaussianFillingExtension (fits)
open GaussianIntegerCells (integerRect subst_integerRect integral_intertwiner_scaled)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianScalarDeterminantLaplace (unit_sign_integer)
open SpreadCodedMatrixAlgebra (matScale subst_matScale same_refl)
open SpreadMassFibers (covers)
open TerminalDiagramRadix (diagramDegree)
open TerminalFillingProductAction (fillingValid retainedFillingCount subst_retainedFillingCount
  subst_height)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D d E F M y a : PTm n} {g : PTm 2}

def clearsSeed (g : PTm 2) (D C F d M y a : PTm n) :=
  let m := retainedFillingCount D d
  let P := flagProjection (labelled g D F d M y) d
  integerRect (matScale (naturalPoint a) (rightMap P (branchSeed D C d) m m one) m one) m one

ipra_subst clearsSeed [subst_integerRect,subst_matScale,subst_naturalPoint,subst_rightMap,
  subst_flagProjection,subst_labelled,subst_retainedFillingCount,subst_branchSeed]

theorem common_dropped (b : Γ ⊢[PRAAx] branches A D d)
    (t : Γ ⊢[PRAAx] commonRows A D B C d) : Γ ⊢[PRAAx] dropped A D d := by
  unfold dropped
  ipra_enter [hk] with [b,t] using [subst_branches,subst_commonRows,subst_height,subst_entry]
  have lo := (branch_at b hk).andE₁
  have st := common_at t hk
  unfold commonStep at st
  ipra_cases st as [empty,full] with [lo]
  · exact .orI₂ (le_antisymm (le_congr (.eqRefl _) empty lo) (zero_le _))
  · exact .orI₁ (le_congr (.eqRefl _) full.andE₁.eqSymm (le_refl _))

theorem transfer_denominator (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d)
    (ba : Γ ⊢[PRAAx] branches A B d) (ra : Γ ⊢[PRAAx] room A B d)
    (bd : Γ ⊢[PRAAx] branches D C d) (rd : Γ ⊢[PRAAx] room D C d)
    (t : Γ ⊢[PRAAx] commonRows A D B C d)
    (ia : Γ ⊢[PRAAx] columns A d ≐ initialFilling A d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g A E d y)
    (u : Γ ⊢[PRAAx] assignedDimensions g D F d y)
    (small : Γ ⊢[PRAAx] clearsSeed g A B E d M y a) :
    Γ ⊢[PRAAx] clearsSeed g D C F d M y a := by
  let m := retainedFillingCount D d
  let k := retainedFillingCount A d
  let X := rightMap (embedding A D d) (branchSeed A B d) m k one
  have step := row_denominator ha hd b r (common_dropped b t) ia id c h u
    (same_refl X m one) small
  exact integral_intertwiner_scaled (permutations_commute hd c h u)
    (operator_integer hd (permutations_integer r)) (unit_sign_integer _)
    (rotation_seed ha hd b r ba ra bd rd t) step

theorem seed_denominator (hd : Γ ⊢[PRAAx] fillingValid D d) (fit : Γ ⊢[PRAAx] fits D d)
    (bd : Γ ⊢[PRAAx] branches D C d) (rd : Γ ⊢[PRAAx] room D C d)
    (id : Γ ⊢[PRAAx] columns D d ≐ initialFilling D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (u : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let t := diagramDegree (labelled g D F d M y) d
    let s := fockMultiplier g D F d M y
    Γ ⊢[PRAAx] le one s ⋏ le s (pw (pw t t) (num 3)) ⋏ clearsSeed g D C F d M y s :=
  .andI (fockMultiplier_positive hd fit c u id)
    (.andI (fockMultiplier_bound g F M y hd fit)
      (scaled_projection_integer hd fit c u id (seedAt_integer hd (newColumns_valid bd rd))))

#print axioms subst_clearsSeed
#print axioms common_dropped
#print axioms transfer_denominator
#print axioms seed_denominator

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
