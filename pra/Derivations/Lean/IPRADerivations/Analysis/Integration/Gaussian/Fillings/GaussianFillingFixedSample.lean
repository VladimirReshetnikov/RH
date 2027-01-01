import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianFixedSample
import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingNodeGrid
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagCommute

/-! # Each Gaussian node preserves the grouped flag space

The node acts by a scalar times a grouped matrix action. The latter
commutes with the flag projection for arbitrary matrix entries.
The same fixed space therefore works for every weighted sample. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingNode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.PairedSum (fstB)
open GaussianFillingAction (assignedDimensions subst_assignedDimensions flagProjection
  subst_flagProjection labelled subst_labelled labelled_count flag_orthogonal flag_commute radialScalar)
open GaussianFillingCoordinateEnergy (matrices)
open GaussianFixedColumns (carries subst_carries eachCarries carries_of_commute carries_scale)
open GaussianGridMatrix (Grid)
open GaussianMatrixEnergy (scaledBody)
open GaussianRationalRightMapRank (subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (subst_same)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D F d M y : PTm n} {g : PTm 2}

theorem matrix_carries (σ : PTm 2) (v B E L p z : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let P := flagProjection (labelled g D F d M y) d
    Γ ⊢[PRAAx] carries (matrix g σ D F d M y v B E L p z) P P m m := by
  have idemp := (flag_orthogonal (Γ := Γ) (labelled g D F d M y) d).andE₂
  ipra_rw [labelled_count g D F d M y] at idemp using [subst_same,subst_rightMap]
  exact carries_scale (radialScalar D d L (energy F M z) (divisor E z) p)
    (carries_of_commute idemp (flag_commute (matrices (fstB σ) F M v B E z) hd c h))

theorem each_carries (σ : PTm 2) (v B E L p w C N : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let P := flagProjection (labelled g D F d M y) d
    Γ ⊢[PRAAx] eachCarries (matrixBody g σ) N (parameters D F d M y v B E L p w C) P P m m := by
  dsimp only [eachCarries]
  ipra_enter [_hi] with [hd,c,h] using [subst_carries,subst_inst2,subst_parameters,subst_labelled,
    subst_flagProjection,subst_retainedFillingCount,subst_fillingValid,subst_covers,subst_assignedDimensions]
  ipra_rw [matrix_at] using [subst_carries]
  exact matrix_carries _ _ _ _ _ _ _ hd c h

theorem sample_carries (q : Grid n) (σ H : PTm 2) (J z v B E L p w C : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (c : Γ ⊢[PRAAx] covers g d M y)
    (h : Γ ⊢[PRAAx] assignedDimensions g D F d y) :
    let m := retainedFillingCount D d
    let P := flagProjection (labelled g D F d M y) d
    let x := parameters D F d M y v B E L p w C
    Γ ⊢[PRAAx] carries (q.sample (scaledBody (matrixBody g σ) H) J
      (pairT (pairT z x) (pairT m m)) m m) P P m m :=
  q.carries_weightedSample J H z (each_carries σ v B E L p w C _ hd c h)

#print axioms matrix_carries
#print axioms each_carries
#print axioms sample_carries

end LeanProofs.IPRA.Analysis.GaussianFillingNode
