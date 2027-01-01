import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceResponse

/-! # Sampling a square root of −1 in the labelled generator list

The same stage works at every label. Its lower bound is computed
before sampling, using the radius for the input polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (qone)
open RationalConstantEvaluation (value)
open RationalMonicProductResidual (demand imaginaryUnit demand_positive imaginary_precision)
open TerminalGeneratorHankel (images)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imaginaryCost (F J m D : PTm n) := demand F J m (radius F m) D

ipra_subst imaginaryCost [RationalMonicProductResidual.subst_demand,subst_radius]

theorem imaginary_sample (F J m u D i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (square : Γ ⊢[PRAAx] imaginaryUnit F J m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (imaginaryCost F J m D) u)
    (hi : Γ ⊢[PRAAx] lt i m) :
    let v := value J m (entry (observed F m u) i)
    Γ ⊢[PRAAx] distanceBounded (qmul v v) (qnegative qone) one D := by
  have data := (observed_data F m u hm rank).andE₂.andE₁
  ipra_specialize data at i as h with [hi] using [images]
  exact imaginary_precision F J m _ _ _ hm hd square h
    (residual_at _ _ _ _ _ hm rank (demand_positive _ _ _ _ _ hd) hu hi)

#print axioms subst_imaginaryCost
#print axioms imaginary_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
