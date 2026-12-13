import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableDecision

/-! Check prices on the unscaled action in any rational basis. A pole-free charged matrix works on the unit lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open RationalPrimeValuation (nonzero subst_nonzero ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedMatrix (lift subst_lift refl symm compose assoc trans mul same)
open TerminalIndexedCompanion (unit)
open TerminalIndexSplit (dilate subst_dilate scaleMatrix dilate_lift dilate_entry scaled_coordinates)
open TerminalWeightedOrbit (maps subst_maps)
open TerminalWeightedScalar (matrix row get subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem of_integral (p Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p Y m) :
    Γ ⊢[PRAAx] admits p Y m :=
  offer p Y (unit m) Y m (.andI (TerminalStandardPower.basis _ _ hp).andE₁
    (.andI h (symm (TerminalLatticeMap.identity p Y m hp).andE₂)))

theorem transport (A B U c m : PTm n) (e : Γ ⊢[PRAAx] maps A B U m) :
    Γ ⊢[PRAAx] maps (dilate c A m) B (dilate c U m) m := by
  have left := compose (dilate_lift (Γ := Γ) c A m) (refl (lift B m) m)
  have inner := compose (refl (scaleMatrix c m) m) e
  have step := trans (assoc (scaleMatrix c m) (lift A m) (lift B m) m) inner
  exact trans left (trans step (symm (scaled_coordinates B c U m)))

theorem scaled_integral (p c U m : PTm n) (h : Γ ⊢[PRAAx] matrix p c U m) :
    Γ ⊢[PRAAx] integralMatrix p (dilate c U m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [h] using [subst_dilate,subst_matrix]
  ipra_scope [i,j] sh Δ shifting [p,c,U,m]
  exact TerminalLocalCoefficient.transfer p' (dilate_entry c' U' m' i j hi hj)
    (get p' c' U' m' i j h hi hj)

theorem of_coordinates (p A B U c m : PTm n) (b : Γ ⊢[PRAAx] nonzero (determinant B m))
    (e : Γ ⊢[PRAAx] maps A B U m) (h : Γ ⊢[PRAAx] matrix p c U m) :
    Γ ⊢[PRAAx] admits p (dilate c A m) m :=
  offer p (dilate c A m) B (dilate c U m) m (.andI b (.andI (scaled_integral _ _ _ _ h) (transport A B U c m e)))

#print axioms of_integral
#print axioms transport
#print axioms scaled_integral
#print axioms of_coordinates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
