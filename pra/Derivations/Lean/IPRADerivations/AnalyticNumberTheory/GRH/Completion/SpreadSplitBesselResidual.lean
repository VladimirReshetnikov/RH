import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselConvex

/-! Transfer the scale-32 Gram estimate on the uncorrected
matrices to the single-level residual at scale 64. The level
price also pays for all coefficients in this transfer. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open SpreadGramError (centered)
open SpreadMatrixCompression renaming energy → massSq
open SpreadClassPairing (coeff)
open SpreadLevelScale (Level coefficient)
open SpreadOrthogonalProjector (gram)
open Labels.PrimeFactors (bits block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def before (U : PTm 2) (G K P z d M X : PTm n) :=
  let D := centered (gram X M d) (principal U G K P z d) d (num 32)
  positive (qsub (naturalPoint d) (massSq D d d))

theorem level_cap (L : Level n) (b d : PTm n) (level : Γ ⊢[PRAAx] L.tests b d) :
    Γ ⊢[PRAAx] capped coeff L.size two (pairT (coefficient b) L.projection) :=
  coeff_cap _ _ _ level.andE₁ level.andE₂.andE₂.andE₁ level.andE₂.andE₂.andE₂.andE₂.andE₁

theorem residual (U : PTm 2) (p r k s A m b d W z M X : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    let L := level U p r k s A m d W z
    (Γ ⊢[PRAAx] L.tests b d) →
    (Γ ⊢[PRAAx] le (reserve L.size d) W) →
    (Γ ⊢[PRAAx] originalDiagonal U L.size p r k s d W z) →
    (Γ ⊢[PRAAx] before U L.size (coefficient b) L.projection z d M X) →
    (Γ ⊢[PRAAx] L.residual b d M X) := by
  intro L good hw diag first
  have change := model_change U L.size (coefficient b) L.projection p r k s d W z
    hp hd hw (level_cap L b d good) diag
  exact combine (gram X M d) (principal U L.size (coefficient b) L.projection z d)
    (L.principal b d) d (num 32) hd (by ipra_le!) first (energy_paid _ d hd change)

theorem at_prime (U : PTm 2) (p r k s A m b H d z M X : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le one b)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m H) :
    let N := dimension r k
    let K := coefficient b
    let G := survivors p N s
    let W := reserve G d
    let L := level U p r k s A m d W z
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] originalDiagonal U G p r k s d W z) →
    (Γ ⊢[PRAAx] before U G K (RegularFrame.ideal p N s A m) z d M X) →
    (Γ ⊢[PRAAx] L.tests b d ⋏ L.residual b d M X) := by
  intro N K G W L size places diag obs
  have test := tests U p r k s A m b H d W z hp hb hh hd hn e size places
  exact .andI test (residual U p r k s A m b d W z M X hp.andE₁ hd test (le_refl _) diag obs)

#print axioms level_cap
#print axioms residual
#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
