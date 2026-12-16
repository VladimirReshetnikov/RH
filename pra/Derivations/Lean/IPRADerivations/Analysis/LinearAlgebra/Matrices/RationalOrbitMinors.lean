import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalResidueMinors
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCases

/-! # Closed part of a rational orbit from the failure of leading minors -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalNaturalKernel (relative_gram closed_bound minors)
open RationalClearedSums (weights)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalIndependentColumns (isometries)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadResidueReindex (translations)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerGram (cosets)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension (peak)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorBudget (admissible)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion (covers)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerScore (small)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution (boundedLeftInverse)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalPermutationSum (permutes subst_permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_row {p inv : PTm 2} {N z : PTm n}
    (h : Γ ⊢[PRAAx] permutes p inv N z) :
    Γ ⊢[PRAAx] boundedLeftInverse inv p N z := by
  unfold boundedLeftInverse
  ipra_enter [hi] with [h] using [subst_permutes,subst_inst2]
  exact .andI (range_at _ _ _ _ h.andE₂.andE₁ hi) (inverse_at _ _ _ _ _ h.andE₂.andE₂.andE₂ hi)

theorem inverse_translations {U p inv : PTm 2} {N m y u : PTm n}
    (act : Γ ⊢[PRAAx] leftAction U p inv N m y u) :
    Γ ⊢[PRAAx] translations inv p N u := by
  unfold translations
  ipra_enter [hi] using [LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthFiniteInvolution.subst_boundedLeftInverse]
  exact inverse_row (act.allOpen.wk.impE hi).andE₁

def minorData (inv f c rank a e D X Y K bad closed : PTm 2) (I N J b k q M r u z i t : PTm n) :=
  le one J ⋏ cosets inv f c N J u (pairT i z) ⋏ admissible b q k M r ⋏
    covers bad closed N M t ⋏ minors inv f rank a e D X Y K bad I N q M r u z i t

theorem orbit_closed {U p inv f c rank a e D X Y K bad closed : PTm 2}
    {G H A N m s y u I J b k q M r z t i : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (act : Γ ⊢[PRAAx] leftAction U p inv N m y u)
    (sel : Γ ⊢[PRAAx] i ≐ peak (weights (orbitTerm U)) f rank I N b k (weightData U G H A N m s y) z)
    (h : Γ ⊢[PRAAx] minorData inv f c rank a e D X Y K bad closed I N J b k q M r u z i t) :
    Γ ⊢[PRAAx] small (weights (orbitTerm U)) f closed N b (weightData U G H A N m s y) z i t := by
  unfold minorData at h
  ipra_rcases h as ⟨hJ,labels,adm,cover,tests⟩
  exact closed_bound gs gp hN hJ (inverse_translations act) (relative_gram A gs gp hs hp iso act)
    labels sel adm cover tests

#print axioms orbit_closed

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
