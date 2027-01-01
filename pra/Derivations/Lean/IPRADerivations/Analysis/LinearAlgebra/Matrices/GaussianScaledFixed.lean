import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianReproducingKernel

/-! # Fixed columns after clearing a scalar

A matrix fixing Y also fixes any X with c X = s Y and c nonzero.
Only the scalar on X needs to be cancelled. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (canonical qzero)
open GaussianRationalRightMapRank (rightMap)
open SpreadMatrixTrace (same chain flip pre)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P X Y m k c s : PTm n}

theorem fixed_of_scale
    (eq : Γ ⊢[PRAAx] same (matScale c X m k) (matScale s Y m k) m k)
    (fixed : Γ ⊢[PRAAx] same (rightMap P Y m m k) Y m k)
    (hc : Γ ⊢[PRAAx] canonical c) (nz : Γ ⊢[PRAAx] neg (c ≐ qzero))
    (cx : Γ ⊢[PRAAx] canonicalCells X m k) :
    Γ ⊢[PRAAx] same (rightMap P X m m k) X m k := by
  refine GaussianReproducingKernel.cancel_scale hc nz (rightMap_canonical _ _ _ _ _) cx ?_
  exact ipra_chain chain with flip [← rightMap_scale_right c P X m m k, pre P m eq,
    rightMap_scale_right s P Y m m k, matScale_congr (.eqRefl s) fixed, ← eq]

#print axioms fixed_of_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra
