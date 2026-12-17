import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRowBuffer

/-! # Coefficient agreement under sums of derivations

When two buffers represent the same coefficients, each finite sum
of raising derivations has the same image at every degree. Thus
vanishing transfers even when the two horizons differ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticDivision (qmul_congr)
open SourceCoefficientReductionSemiColumn (rowVanishes vanishes_at)
open SourceCoefficientReductionSemiDerivation (raising_body_at raisingSum derivedRow derived_row_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (cB lB dB : PTm 2)

/-- Two buffers with the same coefficients have the same image under a finite sum of derivations,
at every degree. -/
theorem raising_sum_agreement (C N C' N' b y K d : PTm n) (h : Γ ⊢[PRAAx] sameCoefficients C N C' N') :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ raisingSum cB lB dB C' N' b y K d := by
  ipra_qsum_congr [ha] with [h] using [raisingSum]
  exact (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((qmul_congr (.eqRefl _) (qmul_congr (.eqRefl _) (same_coefficients_at _ _ _ _ _ h))).eqTrans
      (raising_body_at cB lB dB _ _ _ _ _ (var 0)).eqSymm)

/-- Every coefficient of a finite sum of derivations applied to a buffer that it kills is zero, at
every degree. -/
theorem killed_at (C N b y K d : PTm n) (h : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C N b y K) N) :
    Γ ⊢[PRAAx] raisingSum cB lB dB C N b y K d ≐ qzero :=
  (derived_row_coefficient cB lB dB C N b y K d).eqSymm.eqTrans (vanishes_at _ N d h)

/-- A finite sum of derivations that kills a buffer kills every buffer with the same
coefficients. -/
theorem derived_of_agreement (C N C' N' b y K : PTm n) (h : Γ ⊢[PRAAx] sameCoefficients C N C' N')
    (hC : Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C N b y K) N) :
    Γ ⊢[PRAAx] rowVanishes (derivedRow cB lB dB C' N' b y K) N' := by
  unfold rowVanishes
  ipra_enter [he] with [h, hC]
  exact (derived_row_coefficient cB lB dB _ _ _ _ _ (var 0)).eqTrans
    ((raising_sum_agreement cB lB dB _ _ _ _ _ _ _ (var 0) h).eqSymm.eqTrans
      (killed_at cB lB dB _ _ _ _ _ (var 0) hC))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiRowBuffer
