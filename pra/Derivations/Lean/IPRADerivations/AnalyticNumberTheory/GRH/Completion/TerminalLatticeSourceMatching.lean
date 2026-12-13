import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceMesh

/-! Select a root of the original polynomial near each sufficiently
accurate source label. The selector searches the actual solver list.
A two-sided correspondence follows from separation of the labels. -/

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

open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same distance_radius_mono
  distance_congr)
open TerminalGeneratorProduct (paired pairedAt pick)
open TerminalGeneratorSeparation (matching)
open TerminalGeneratorCover (permutation invert)
open TerminalGeneratorSide (cover)

open GaussianExactMonicSampleBounds (samples_coefficient_error)
open GaussianRationalReconstruction (reconstruct reconstruct_length product product_evaluation)
open GaussianRationalProductWitness (selected_range selected_distance)
open GaussianRationalHorner (evaluate)

def resolution (m H R : PTm n) := succ ((succ m*pw H m*one + one)*pw R m)
ipra_subst resolution

theorem small (F m H R S y : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hh : Γ ⊢[PRAAx] le one H) (hr : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] le (resolution m H R) S) (b : Γ ⊢[PRAAx] bounded y H one)
    (t : Γ ⊢[PRAAx] bounded (evaluate (original F m) y) one (resolution m H R)) :
    Γ ⊢[PRAAx] bounded (product (points F m S) m y) (pw one m) (pw R m) := by
  have hu : Γ ⊢[PRAAx] le one (resolution m H R) := Common.one_le_succ _
  have hp := le_trans hu hs
  have len : Γ ⊢[PRAAx] length (original F m) ≐ succ m := monic_length _ _ _
  have e := samples_coefficient_error (original F m) m S len (monic_head _ _ _) hm hp
  have d := GaussianRationalAllCoefficientPerturbation.evaluation_bound
    (reconstruct (points F m S) m m) (original F m) y m H one S
    (reconstruct_length _ _ _) len hh hp e b
  have a := GaussianRationalDistanceOrder.norm_from_distance_same hu
    (GaussianRationalDistanceOrder.distance_radius_mono_den hu hs d) t
  have r := GaussianCoefficientNameBounds.bounded_radius_mono _ (succ m*pw H m*one+one) _ one (pw R m)
    hu (pw_one_le hr m) (le_congr (.eqRefl _) (one_mul _).eqSymm (le_succ_self _)) a
  exact bound_congr (product_evaluation _ _ _) (GaussianPolynomialPerturbation.one_power m).eqSymm
    (.eqRefl _) r

theorem select (F A m H R S : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hh : Γ ⊢[PRAAx] le one H) (hr : Γ ⊢[PRAAx] le one R)
    (hs : Γ ⊢[PRAAx] le (resolution m H R) S)
    (b : Γ ⊢[PRAAx] images A m H)
    (t : Γ ⊢[PRAAx] rootTests (ascending F m) A m (resolution m H R)) :
    Γ ⊢[PRAAx] paired A (points F m S) m R := by
  unfold paired
  ipra_enter [hi] with [hm,hh,hr,hs,b,t]
  ipra_scope i sh Δ shifting [F,m,A]
  ipra_specialize b at i as u with [hi] using [images]
  ipra_specialize t at i as v with [hi] using [rootTests]
  have w := bound_congr (discrepancy F' m' (entry A' i)) (.eqRefl _) (.eqRefl _) v
  have r := small _ _ _ _ _ _ hm hh hr hs u w
  exact .andI (selected_range _ _ _ _ _ hm hr r) (selected_distance _ _ _ _ _ hm hr r)

theorem match_grid (F A m H Q R S : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (ha : Γ ⊢[PRAAx] length A ≐ m)
    (hh : Γ ⊢[PRAAx] le one H) (hq : Γ ⊢[PRAAx] le one Q)
    (late : Γ ⊢[PRAAx] lt (two*Q) R)
    (hs : Γ ⊢[PRAAx] le (resolution m H R) S) (b : Γ ⊢[PRAAx] images A m H)
    (sep : Γ ⊢[PRAAx] separation A Q)
    (t : Γ ⊢[PRAAx] rootTests (ascending F m) A m (resolution m H R)) :
    Γ ⊢[PRAAx] paired A (points F m S) m R ⋏ matching A (points F m S) m R ⋏
      cover A m (points F m S) R := by
  have hr := le_trans (Common.one_le_succ _) late
  have p := select _ _ _ _ _ _ hm hh hr hs b t
  have r := permutation _ _ _ _ _ ha hq hr sep late p
  exact .andI p (.andI r (invert _ _ _ _ hr p r))

#print axioms match_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
