import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceResponse

/-! The mixed sums on the labelled grid approximate the exact Hankel
action on the first column. The two errors come from the generator
traces and from the multiplication matrix of the other polynomial. -/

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

open TerminalLatticeSample (short_comparison)

def traceRate (F c G m j : PTm n) :=
  m * pw (radius F m) m + m * height (columnPower F c G m j) m

def powerCost (F c G m j d : PTm n) :=
  let D := succ (traceRate F c G m j)*d
  responseCost F c G m j D + traceCost F m D

ipra_subst traceRate
ipra_subst powerCost

theorem power_error (F c G m i j D u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one D)
    (hy : Γ ⊢[PRAAx] le (responseCost F c G m j D) u)
    (ht : Γ ⊢[PRAAx] le (traceCost F m D) u) :
    Γ ⊢[PRAAx] distanceBounded (jointAt F c G m i j u)
      (embed (exactMoment (moments F m) (columnPower F c G m j) m i)) (traceRate F c G m j) D := by
  have data := observed_data F m u hm rank
  have e := matched_power _ _ _ _ _ _ _ hm rank shape hd hy
  have a := joint_error _ _ _ _ _ _ _ _ hi (radius_one _ _) hd data.andE₂.andE₁ e
  have t := observed_tracks _ _ _ _ hm int rank hd ht
  exact distance_triangle_same _ _ _ _ _ _ hd (distance_symmetric _ _ _ _ hd a)
    (short_comparison _ _ _ _ _ _ data.andE₁ hi hd t)

theorem power_trace (F c G m i j d u : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (int : Γ ⊢[PRAAx] integers F m)
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m) (shape : Γ ⊢[PRAAx] rowShape G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hd : Γ ⊢[PRAAx] le one d)
    (hu : Γ ⊢[PRAAx] le (powerCost F c G m j d) u) :
    Γ ⊢[PRAAx] distanceBounded (jointAt F c G m i j u)
      (embed (exactMoment (moments F m) (columnPower F c G m j) m i)) one d := by
  have h := Common.one_le_mul _ _ (Common.one_le_succ (traceRate F c G m j)) hd
  exact distance_radius_mono _ _ _ _ _ _ h hd (by ipra_le sl (zero_le d))
    (power_error _ _ _ _ _ _ _ _ hm int rank shape hi h
      (le_trans (le_add_right _ _) hu) (le_trans (le_add_left _ _) hu))

#print axioms power_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
