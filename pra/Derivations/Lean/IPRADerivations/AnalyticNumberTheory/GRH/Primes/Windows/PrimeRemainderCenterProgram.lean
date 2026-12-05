import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalCenter

/-! Read the finite center observation stored by the literal source
constructor at its actual modulus, twist, stage and digit terms. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterProgram

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderTwistOrdinal (table)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n m : ℕ}

@[simp] theorem subst_twist_table (σ : Fin n → PTm m) (q d : PTm n) :
    Syn.subst σ (table q d) = table (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [table, LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence,
    GeneratedExponentTables.subst_count, PTm.subst_succ, subst_pairT]

@[simp] theorem subst_center (σ : Fin n → PTm m) (s q d J T : PTm n) :
    Syn.subst σ (center s q d J T) =
      center (Syn.subst σ s) (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ T) := by
  simp only [center, GaussianRationalQuotientPerturbation.quotient, GaussianRationalHorner.subst_qmul,
    GaussianRationalMetric.subst_qsub, GaussianRationalReciprocal.subst_reciprocal,
    GaussianRationalFiniteSum.subst_sum, GaussianRationalReciprocal.subst_qone,
    GeneratedExponentTables.subst_count, PTm.subst_succ, subst_pairT,
    StandardGaussianFiniteFolds.naturalPoint, GaussianRationalHorner.subst_ofGaussian,
    ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat, one,
    LeanProofs.IPRA.AnalyticNumberTheory.Totient.phi, subst_ap2, PTm.subst_zero]

/-- The exact center code used by `withOriginalCenter`, at the source
input, is the center expression in the finite Euler observation. -/
theorem original_center_at (data : Data) (s J : PTm 1) (x : PTm n) :
    scalarAt (center s data.arithmetic.modulus data.arithmetic.twist J
      (table data.arithmetic.modulus data.arithmetic.twist)) x =
    center (scalarAt s x) (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x)
      (scalarAt J x) (table (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x)) := by
  simp only [scalarAt, subst_center, subst_twist_table]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCenterProgram
