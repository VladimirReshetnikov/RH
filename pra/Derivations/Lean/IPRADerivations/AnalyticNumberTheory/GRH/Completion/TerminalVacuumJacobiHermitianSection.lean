import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiHermitianBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiChartTransitionInverse

/-! Untwist the actual rational theta values in principal CM
coordinates. The observed Hermitian factor evaluates
exp(-π|z|²/√d) at z = (a+βb)/N, with β = (1+i√d)/2. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianSection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianEulerDecayMesh (observation)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast multiply_equivalent)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_to_diagonal cross_trans)
open GaussianNameReciprocal (name_fast product_one)
open GaussianNameRingLaws (oneF one_fast one_name_cross multiply_one_left multiply_associative)
open TerminalVacuumJacobiChartOverlap (tF jF jData)
open TerminalVacuumJacobiChartTransitionInverse (radialHeight radial_apart)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiHermitianBasis (normNumerator exponentDenominator denominator_positive)
open TerminalVacuumJacobiTransitionName (radialData radialClock radial_name radial_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factorData (N d : PTm n) (a b : ZT n) :=
  radialData (exponentDenominator d N) (normNumerator d a b) d

def factorClock (d j : PTm n) (a b : ZT n) :=
  radialClock d (normNumerator d a b) j

def factorHeight (d : PTm n) (a b : ZT n) :=
  radialHeight d (normNumerator d a b)

def inverseF : PR 2 := GaussianNameReciprocal.nameF tF
def inverseData (N d : PTm n) (a b : ZT n) :=
  GaussianNameReciprocal.nameData (factorHeight d a b) (factorData N d a b)

def sectionF : PR 2 := multiplyF inverseF jF
def sectionData (N d : PTm n) (a b : ZT n) :=
  multiplyData inverseF jF (inverseData N d a b) (jData N d a b)

ipra_subst factorData
ipra_subst factorClock

/-- The actual Hilbert-point observation uses the positive real
Hermitian weight, at its computed CM and Taylor clocks. -/
theorem factor_at (N d j : PTm n) (a b : ZT n) :
    let p := factorClock d j a b
    Γ ⊢[PRAAx] ap2 tF j (factorData N d a b) ≐
      observation (numerator d p*normNumerator d a b) (denominator p*exponentDenominator d N) p :=
  radial_at (exponentDenominator d N) (normNumerator d a b) d j

theorem factor_name (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN tF (factorData N d a b) :=
  radial_name _ _ _ (denominator_positive d N hd hN) hd

theorem factor_apart (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart tF (factorHeight d a b) (factorData N d a b) :=
  radial_apart _ _ _ (denominator_positive d N hd hN) hd

theorem section_name (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN sectionF (sectionData N d a b) :=
  multiply_fast _ _ _ _ (name_fast tF _ _ (factor_name N d a b hN hd) (factor_apart N d a b hN hd))
    (TerminalVacuumJacobiPointName.point_name N d a b hN hd)

/-- Evaluating the Hermitian twisted translate at zero recovers the
actual normalized native Fourier value at independent clocks. -/
theorem twisted_at_zero (N d : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF tF sectionF) jF
      (multiplyData tF sectionF (factorData N d a b) (sectionData N d a b)) (jData N d a b) := by
  let x := factorData N d a b
  let y := inverseData N d a b
  let z := jData N d a b
  let U := multiplyData tF inverseF x y
  have hx := factor_name N d a b hN hd
  have hy := name_fast tF (factorHeight d a b) x hx (factor_apart N d a b hN hd)
  have hz := TerminalVacuumJacobiPointName.point_name N d a b hN hd
  have hxinv : Γ ⊢[PRAAx] crossEquivalent (multiplyF tF inverseF) oneF U z :=
    cross_trans _ _ _ _ _ _ (product_one tF _ x hx (factor_apart N d a b hN hd)) (one_name_cross x z)
  have normalized := multiply_equivalent (multiplyF tF inverseF) oneF jF jF U z z z
    (multiply_fast _ _ _ _ hx hy) (one_fast z) hz hz
    (cross_to_diagonal _ _ _ _ hxinv) (cross_to_diagonal _ _ _ _ (cross_refl _ _ hz))
  have assoc := cross_symm _ _ _ _ (multiply_associative tF inverseF jF x y z hx hy hz)
  exact cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ assoc normalized) (multiply_one_left jF z hz)

#print axioms factor_at
#print axioms factor_apart
#print axioms section_name
#print axioms twisted_at_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHermitianSection
