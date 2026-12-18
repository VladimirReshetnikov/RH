import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompressionOrbit

/-! # A two-query criterion using only the input compression

Test the Gram, stability, traces and full orbit moment before
clearing the denominators. Compute the selected determinant on the
resulting regular witness, including the common change of filling. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianMatrixEnergy (subst_columnGram subst_stableTranslations subst_ambientKernel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalPrimeValuation (nonzero)
open RationalProjectedEnergy.Regular (Span ambient_congr)
open RHEndpointUnit (cutoff)
open SpreadSplit.Bessel (subst_axisSums)

namespace GaussianWitness

variable (u : GaussianWitness) (r : Request)

theorem clearedWith_compression {c : PTm 1}
    (hc : [r.supplyGuard r.tailOrder] ⊢[PRAAx] nonzero c)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.compressionConditions r (u.generated r).W) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.clearedWith r c).compressionConditions r ((u.clearedWith r c).generated r).W := by
  have eq : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      (u.generated r).W ≐ ((u.clearedWith r c).generated r).W :=
    (Span.normalized_compensate u.data.projection.scale u.W
      (querySpan r u.data.projection.span).N u.s hc).eqSymm
  dsimp only [compressionConditions] at h ⊢
  ipra_rcases h as ⟨gram,stable,traces,moment⟩
  refine .andI ?_ (.andI ?_ (.andI ?_ (ambient_congr eq moment)))
  · ipra_rw [eq] at gram using [subst_columnGram]
    exact gram
  · ipra_rw [eq] at stable using [subst_stableTranslations]
    exact stable
  · dsimp only [compressionSums] at traces ⊢
    have same : (u.clearedWith r c).reference = u.reference := rfl
    rw [same]
    split <;> rename_i hcase
    · rw [if_pos hcase] at traces
      ipra_rw [eq] at traces using [subst_axisSums,subst_ambientKernel]
      exact traces
    · rw [if_neg hcase] at traces
      ipra_rw [eq] at traces using [subst_axisSums,subst_ambientKernel]
      exact traces

theorem cleared_compression
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.compressionConditions r (u.generated r).W) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (u.cleared r).compressionConditions r ((u.cleared r).generated r).W :=
  u.clearedWith_compression r (u.clearing_nonzero r) h

structure CompressionPlan extends Parameters where
  row : PTm 1
  column : PTm 1

variable (p : CompressionPlan) (y : PTm 1)

def compressionAt : Prop :=
  let R := (supplied y).actual cutoff y
  let v := u.seeded R p.extraCopies
  let g := (v.cleared R).compressedProjection R
  let S := R.movingInputs
  [R.supplyGuard R.tailOrder] ⊢[PRAAx] v.compressionConditions R (v.generated R).W ⋏
    u.data.liveFilling p.row p.column ⋏
    g.adjustedTests S (movingOrder R.tailOrder) (fieldDiscriminant S) p.limit p.precision

theorem at_compression (h : u.compressionAt p y) :
    let R := (supplied y).actual cutoff y
    let g := (u.pairedSource R p.extraCopies).compressedProjection R
    suppliedOrbit y (adjustedOrbit R g p.limit p.precision) := by
  intro R g
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) R.N := le_add_left _ _
  let v := u.seeded R p.extraCopies
  have fields := query_fields R v.data hN
  have orbit := (v.cleared R).orbit_of_compression R hN (u.paired_raw R p.extraCopies)
    (v.cleared_compression R h.andE₁)
  exact check_adjusted_orbit R g p.limit p.precision hN fields.andE₁.andE₁ fields.andE₂.andE₁
    orbit h.andE₂.andE₁ h.andE₂.andE₂

#print axioms clearedWith_compression
#print axioms cleared_compression
#print axioms at_compression

end GaussianWitness

theorem rh_of_compression (u v : GaussianWitness) (p q : GaussianWitness.CompressionPlan)
    (h : u.compressionAt p cutoff) (k : v.compressionAt q (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied_orbits _ _ (u.at_compression p cutoff h) (v.at_compression q (two*cutoff) k)

#print axioms rh_of_compression

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
