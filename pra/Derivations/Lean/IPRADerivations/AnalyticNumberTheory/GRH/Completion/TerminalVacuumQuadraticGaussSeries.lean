import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumQuadraticGaussGrid
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianSignedBoxSeries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Fermat

/-! # A reciprocal for the supported quadratic Gaussian series

Only the support and sign programs and a fixed change of coordinates
remain as parameters. The radius cutoff, number of terms, coefficient
arrays, phase evaluation program and inverse row budget are explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussSeries

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (word subst_word subst_size)
open GaussianNamedLeftInverse (inverse subst_inverse)
open GaussianNamedMatrixAction (matrix address subst_matrix)
open GaussianSignedShell (data invertible)
open GaussianSignedBoxSeries (base cutoff family subst_base)
open TerminalVacuumQuadraticGaussGrid (change limit limit_positive datum subst_datum shell_vector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def params (L P d y : PTm n) := pairT (pairT L P) (pairT d y)

def term (E : PTm 3) (t r p : PTm n) :=
  let L := fstT (fstT p)
  let P := sndT (fstT p)
  datum L P (fstT (sndT p)) (sndT (sndT p)) r (word E (L*phi P) r p t)

def request (E : PTm 3) : PTm 3 := term E (var 0) (var 1) (var 2)

def series (E S : PTm 3) (g : PR 2) (u : PTm 2) :=
  GaussianSignedBoxSeries.nameF E S (change g u) address (request E)

def args (h : PR 2) (v : PTm 2) (K L P d y z : PTm n) :=
  data (base (L*phi P) K (params L P d y) (limit h v K L P d z))

ipra_subst params
ipra_subst limit [TerminalVacuumQuadraticGaussMatrix.bound,TerminalVacuumQuadraticGaussBox.scale,
  GaussianNamedCyclotomicMeasure.subst_budget,TerminalVacuumQuadraticGaussBasis.subst_radius,
  GaussianCyclotomicRecovery.amplification,TerminalVacuumCyclotomicPrimitiveInverse.entryCap,
  TerminalVacuumCyclotomicPrimitiveCramer.coefficientCap,GaussianScalarCramerBound.subst_cost,
  TerminalVacuumCyclotomicPrimitiveCramer.subst_matrixCap,TerminalVacuumCyclotomicPrimitiveCramer.inverseCap,
  TerminalVacuumCyclotomicPairSeparation.denominator,TerminalVacuumCyclotomicPairSeparation.productDenominator,
  CharacterRootSeparation.separationDenominator,CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor,TerminalVacuumCyclotomicPowers.cap,
  phi,pw,two,one,subst_ap2,PTm.subst_num]

theorem request_at (E : PTm 3) (t r L P d y : PTm n) :
    Γ ⊢[PRAAx] inst3 (request E) t r (params L P d y) ≐
      datum L P d y r (word E (L*phi P) r (params L P d y) t) := by
  ipra_eval [request,term,params,subst_datum,subst_word,phi,subst_ap2]

theorem vectors (E : PTm 3) (g h : PR 2) (u v : PTm 2) (K L P d y z : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hg : Γ ⊢[PRAAx] matrix g u K (L*phi P) y) (hh : Γ ⊢[PRAAx] matrix h v (L*phi P) K z)
    (inv : Γ ⊢[PRAAx] inverse g h u v K (L*phi P) y z) :
    Γ ⊢[PRAAx] family E (change g u) address (request E) (L*phi P) K
      (params L P d y) (limit h v K L P d z) := by
  unfold family GaussianSignedBoxSeries.entries
  ipra_enter [ht] with [hP,hd,class7,hg,hh,inv] using [subst_size,subst_base,subst_limit,
    subst_params,GaussianEnergyShell.subst_vector,subst_inst3,phi,rem,subst_ap2,PTm.subst_num,
    Fermat.subst_prime,subst_matrix,subst_inverse]
  ipra_rw [request_at] using [GaussianEnergyShell.subst_vector]
  exact shell_vector E g h u v _ _ _ _ _ _ _ _ _ _ hP hd class7 hg hh inv (cutoff _ _ _ _) ht

theorem reciprocal (E S : PTm 3) (g h : PR 2) (u v : PTm 2) (K L P d y z : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (hg : Γ ⊢[PRAAx] matrix g u K (L*phi P) y) (hh : Γ ⊢[PRAAx] matrix h v (L*phi P) K z)
    (inv : Γ ⊢[PRAAx] inverse g h u v K (L*phi P) y z) :
    Γ ⊢[PRAAx] invertible (series E S g u) (args h v K L P d y z) :=
  GaussianSignedBoxSeries.inverse E S (change g u) address (request E) (L*phi P) K
    (params L P d y) (limit h v K L P d z) (limit_positive h v K L P d z)
    (vectors E g h u v K L P d y z hP hd class7 hg hh inv)

/-- The entire implication as a closed iPRA derivation, for any fixed
support, sign and matrix programs. -/
theorem reciprocal_closed (E S : PTm 3) (g h : PR 2) (u v : PTm 2) :
    let K : PTm 6 := var 0
    let L : PTm 6 := var 1
    let P : PTm 6 := var 2
    let d : PTm 6 := var 3
    let y : PTm 6 := var 4
    let z : PTm 6 := var 5
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6
      (le one P ⋏ Primes.prime d ⋏ (rem d (num 8) ≐ num 7) ⋏
        matrix g u K (L*phi P) y ⋏ matrix h v (L*phi P) K z ⋏ inverse g h u v K (L*phi P) y z ⟶
        invertible (series E S g u) (args h v K L P d y z)) := by
  refine closeUniv 6 (.impI ?_)
  ipra_branch inputs
  ipra_rcases inputs as ⟨hP,hd,class7,hg,hh,inv⟩
  exact reciprocal E S g h u v _ _ _ _ _ _ hP hd class7 hg hh inv

#print axioms request_at
#print axioms vectors
#print axioms reciprocal
#print axioms reciprocal_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumQuadraticGaussSeries
