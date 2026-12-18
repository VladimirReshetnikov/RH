import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionErrors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularGaussian
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSpanOrbit

/-! # Reading a Gaussian matrix in a selected regular span

The kernel uses two copies of the regular representation. Read its
selected columns in the original coordinates, then interleave the
real and imaginary rows before comparing with the Gaussian matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span

open_ipra
open GaussianMatrixEnergy (realified sourceMetric)
open RationalIdentityMetric (sym pivots)
open RationalKroneckerProduct (symmetric_matKron)
open RationalMatrixAlgebra
open RationalPermutationMatrix (shuffle)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Span n) {A W s v b : PTm n}

def paired : Span n := { a with m := two }

def reads (A W s : PTm n) :=
  let e := a.paired
  let B := matMul e.basis A e.rows e.target (s*two)
  matEq (matMul (shuffle a.N two) B (a.N*two) e.rows (s*two))
    (realified W a.N s) (a.N*two) (s*two)

theorem gaussian_orbit (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (cols : Γ ⊢[PRAAx] a.reads A W s) (bound : Γ ⊢[PRAAx] gaussianBound W a.N s v b a.args) :
    let e := a.paired
    Γ ⊢[PRAAx] singleBound actions e.metric (sourceMetric s) A e.N e.target (s*two) v b e.actionCode :=
  a.paired.singleBound_of_columns hq hp (symmetric_matKron _ _ _ _ (sym s) (sym two))
    (positivePivots_matKron _ _ _ _ (sym s) (pivots s) (sym two) (pivots two))
    (matEq_refl _ _ _) (single_of_gaussian (d := a.d) (f := a.f) hq hp cols bound)

#print axioms gaussian_orbit

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular.Span
