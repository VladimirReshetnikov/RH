import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePacket

/-! Use the computed monic root list itself as generator observations.
One numerical demand suffices for every label. The extra factor is
the residual numerator from the original monic root sampler. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bound_congr)
open TerminalLatticeMixed (scalarRead rootTests coefficientPacket)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalEulerQuotient (original subst_original)
open RationalGaussianEmbedding (embed embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianExactMonicSampleBounds (samples samples_length radius_positive)
open GaussianExactMonicSampleSeparation (sourceRadius requiredDenominator exact_sample_separation bezoutIdentity)
open GaussianRationalSeparatedDeflation (separation)
open GaussianPolynomialMonicCompanion (monic_head monic_length values_length)
open RationalMonicExactEmbeddingCap (residualNumerator pairGap pair_gap_positive actual_root_rows)
open TerminalGeneratorHankel (images)

open GaussianCoefficientNameBounds (bounded_radius_mono)
open RationalMonicEmbeddingUniformResidual (rootRows root_row_at subst_rootRows)

def points (F m S : PTm n) := samples (original F m) m S
def radius (F m : PTm n) := sourceRadius (original F m)
def cost (F m : PTm n) := residualNumerator (rows F m) m

ipra_subst points
ipra_subst radius
ipra_subst cost

theorem count (F m S : PTm n) : Γ ⊢[PRAAx] length (points F m S) ≐ m :=
  samples_length _ _ _

theorem at_scale (F m S : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] rootRows (rows F m) m (points F m S) (radius F m) (cost F m) S :=
  actual_root_rows _ _ _ hm hs

theorem point_bounds (F m S : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] images (points F m S) m (radius F m) := by
  have a := at_scale F m S hm hs
  unfold images
  ipra_enter [hi] with [a] using [subst_rootRows]
  exact (root_row_at _ _ _ _ _ _ _ a hi).andE₁

theorem test (F m S D : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hs : Γ ⊢[PRAAx] le one S) (hd : Γ ⊢[PRAAx] le one D)
    (p : Γ ⊢[PRAAx] le (cost F m * D) S) :
    Γ ⊢[PRAAx] rootTests (ascending F m) (points F m S) m D := by
  have a := at_scale F m S hm hs
  unfold rootTests
  ipra_enter [hi] with [a,hs,hd,p] using [subst_rootRows]
  ipra_scope i sh Δ shifting [F,m,S]
  have r := (root_row_at _ _ _ _ _ _ _ a hi).andE₂
  have z := discrepancy (Γ := Δ) F' m' (entry (points F' m' S') i)
  exact bound_congr z.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ hs hd (le_congr (.eqRefl _) (one_mul _).eqSymm p) r)

#print axioms point_bounds
#print axioms test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
