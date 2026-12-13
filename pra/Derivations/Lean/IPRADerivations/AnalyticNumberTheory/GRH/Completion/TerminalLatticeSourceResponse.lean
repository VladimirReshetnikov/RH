import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceTracks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceNumerical

/-! Evaluate the first column of every power of a charged action
on the original labelled root grid. The residual comes directly from
the solver for the input coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeBlocks (ascending)
open TerminalLatticeMixed (monic rootTests demand_positive response_bound)

def responseCost (F c G m j D : PTm n) :=
  TerminalLatticeMixed.demandAt c (rows F m) G m j (radius F m) j D

def columnPower (F c G m j : PTm n) := orbit (action c (rows F m) G m) m j

ipra_subst responseCost [subst_rows]
ipra_subst columnPower [subst_rows]

theorem residual_at (F m u D i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le D u)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (monic (rows F m) m (entry (observed F m u) i)) one D := by
  have e := refined_roots F m u D hm rank hd hu
  ipra_specialize e at i as t with [hi] using [rootTests]
  exact GaussianRationalReciprocal.bound_congr (discrepancy F m _) (.eqRefl _) (.eqRefl _) t

theorem matched_power (F c G m j D u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (responseCost F c G m j D) u) :
    Γ ⊢[PRAAx] matched (observed F m u) (values F c G m u) (columnPower F c G m j) m j D := by
  have data := observed_data F m u hm rank
  have len := data.andE₁
  have h := data.andE₂.andE₁
  unfold matched
  ipra_enter [hi] with [hm,rank,shape,hd,hu,h,len] using [subst_rowShape]
  ipra_scope i sh Δ shifting [F,c,G,m,j,D,u]
  ipra_specialize h at i as b with [hi] using [images]
  exact response_bound c' (rows F' m') G' m' j' (radius F' m') (observed F' m' u') i j' D'
    (.andI hm (.andI (shaped _ _) shape)) len hi (le_refl _) b hd
    (residual_at _ _ _ _ _ hm rank (demand_positive _ _ _ _ _ _ _ _ hd) hu hi)

#print axioms residual_at
#print axioms matched_power

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
