import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPivotCoordinates
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedUnit

/-! Exact cleared size of the orthogonal projection onto the columns
of an arbitrary Gaussian table, including the empty initial stack. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorSize

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (represents represents_congr subst_represents)
open GaussianRootAlgebra (equal_refl)
open GaussianRationalRowElimination (shape)
open GaussianRationalRankNullityCriterion (rank)
open ComplexLogarithmRemainder (code subst_code)
open SpreadProjectorGram (Projector parameter size subst_parameter)
open SpreadProjectorEnergy (square_represents read_size numerator)
open SpreadProjectorTrace (entryAt subst_entryAt body body_at squares)
open SpreadOrthogonalProjector (projector subst_projector)
open SpreadPivotCoordinates (frame frame_shape frame_rank subst_frame)
open LeanProofs.IPRA.Analysis.SpreadRamifiedTensor (subst_val)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clears (P : Projector) (B L N x D : PTm n) : Fm PTm n :=
  let y := parameter (Syn.shift L) (Syn.shift N) (Syn.shift x)
  .all (lt (var 0) (Syn.shift L*Syn.shift L) ⟶
    represents (entryAt (Syn.shift B) (Syn.shift L) (var 0))
      (code (P.re.val (var 0) y) (P.im.val (var 0) y)) (Syn.shift D))

ipra_subst clears [Syn.subst_shift,Syn.shift_subst]

def onto (A L M : PTm n) := projector (frame A L M) L (rank A L M)

ipra_subst onto [GaussianRationalRankNullityCriterion.subst_rank]

theorem full (P : Projector) (A L r N x D : PTm n)
    (hA : Γ ⊢[PRAAx] shape A L r) (hr : Γ ⊢[PRAAx] rank A L r ≐ r)
    (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] clears P (projector A L r) L N x D) :
    Γ ⊢[PRAAx] size P L N x ≐ D*D*r := by
  apply read_size
  refine represents_congr (squares A L r hA hr hL) (equal_refl _) (.eqRefl _)
    (LeanProofs.IPRA.Analysis.SpreadGaussianFold.accumulate body (numerator P) 0 _ _ _ _ _ (Common.one_le_mul _ _ hD hD) ?_)
  ipra_enter [hi] with [hD] using [subst_projector,subst_parameter]
  have e := h.allOpen.wk.impE hi
  simp only [Syn.shift,subst_projector] at e
  exact represents_congr (body_at _ _ _).eqSymm (equal_refl _) (.eqRefl _)
    (square_represents P _ _ _ _ hD e)

theorem exact_size (P : Projector) (A L M N x D : PTm n)
    (hA : Γ ⊢[PRAAx] shape A L M) (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] clears P (onto A L M) L N x D) :
    Γ ⊢[PRAAx] size P L N x ≐ D*D*rank A L M :=
  full P _ _ _ N x D (frame_shape A L M) (frame_rank A L M hA) hL hD h

#print axioms exact_size

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectorSize
