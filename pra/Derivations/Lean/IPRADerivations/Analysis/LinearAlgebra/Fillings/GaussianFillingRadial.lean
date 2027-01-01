import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingNormalized
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoordinates
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayLowerCut
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianRadialSplit

/-! # Gaussian radial factors in the filling action

Take one matrix per group. At squared radius S/Q assume their total
energy is at most (T/U)(S/Q). The squared gain of the normalized
action is bounded by the row factorial coefficient, the scale
((1+1/L) T/U)^D and the square of a lower cut of exp(−S/(2(L+1)Q)).
This holds at every cut precision and every series degree at least D. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianEuclideanDistanceName (fraction)
open GaussianEulerDecayLowerCut (numerator subst_numerator dyadic)
open GaussianFillingOccupancy (assigned)
open GaussianMatrixEnergy (squaredGain)
open GaussianRadialSplit (scale scale_positive subst_scale)
open GaussianRationalMetric (squaredTolerance)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open SpreadMassFibers (covers subst_covers)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {D E W d M y N S Q T U L K i : PTm n} {g : PTm 2}

private def copyBody (g : PTm 2) : PTm 2 :=
  entry (fstT (var 1)) (inst2 g (var 0) (sndT (var 1)))

def byGroup (g : PTm 2) (W d y : PTm n) := sequence (copyBody g) d (pairT W y)

ipra_subst byGroup

theorem byGroup_at (g : PTm 2) (W y : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (byGroup g W d y) i ≐ entry W (inst2 g i y) := by
  ipra_seq hi [copyBody,subst_entry,subst_inst2]

theorem assigned_byGroup (W : PTm n) (c : Γ ⊢[PRAAx] covers g d M y) :
    Γ ⊢[PRAAx] assigned g d M y (byGroup g W d y) W := by
  unfold assigned
  ipra_enter [hi] with [c] using [subst_covers,subst_byGroup]
  ipra_scope j sh Δ
  refine .andI ?_ (byGroup_at _ _ _ hi)
  ipra_elim c at j with [hi] using [covers,subst_inst2]

def radialFactor (g : PTm 2) (D d M N y T U L : PTm n) :=
  growthFactor g D d M N y (T*succ L) (U*L)

def radialTop (L S Q p : PTm n) := numerator S (scale L * Q) (succ (succ p))
def radialDen (p : PTm n) := unit (succ (succ p))

def radialMatrix (g : PTm 2) (D W d y L S Q p K : PTm n) :=
  normalized D (byGroup g W d y) d (radialTop L S Q p) (radialDen p) (L*S) (scale L * Q) K

ipra_subst radialFactor
ipra_subst radialTop
ipra_subst radialDen
ipra_subst radialMatrix

theorem radialFactor_nonnegative (g : PTm 2) (D d M N y T : PTm n)
    (hu : Γ ⊢[PRAAx] le one U) (hl : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] rationalLE RationalGaussianEmbedding.scalarZero (radialFactor g D d M N y T U L) :=
  growthFactor_nonnegative _ _ _ _ _ _ _ (Common.one_le_mul _ _ hu hl)

theorem squaredGain_radial (p : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hn : Γ ⊢[PRAAx] dimensions D d N) (he : Γ ⊢[PRAAx] dimensions E M N)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (ht : Γ ⊢[PRAAx] le one T) (hu : Γ ⊢[PRAAx] le one U)
    (hl : Γ ⊢[PRAAx] le one L) (hq : Γ ⊢[PRAAx] le one Q)
    (total : Γ ⊢[PRAAx] rationalLE (familyEnergy E W M) (fraction (T*S) (U*Q)))
    (degree : Γ ⊢[PRAAx] le (heightSum D d) K) :
    let k := retainedFillingCount D d
    Γ ⊢[PRAAx] squaredGain (radialMatrix g D W d y L S Q p K) k k
      (multiply (radialFactor g D d M N y T U L) (squaredTolerance (radialTop L S Q p) (radialDen p))) := by
  have hv := Common.one_le_mul _ _ (scale_positive L) hq
  have den := (dyadic S _ p hv).andE₁
  refine squaredGain_normalized (radialTop L S Q p) hd hn he (assigned_byGroup W c) h
    (energyTotals_self E W M) (Common.one_le_mul _ _ hu hq)
    (Common.one_le_mul _ _ ht (Common.one_le_succ L)) (Common.one_le_mul _ _ hu hl)
    den hv total degree ?_
  unfold scale
  ipra_le!

#print axioms subst_byGroup
#print axioms byGroup_at
#print axioms assigned_byGroup
#print axioms subst_radialFactor
#print axioms subst_radialTop
#print axioms subst_radialDen
#print axioms subst_radialMatrix
#print axioms radialFactor_nonnegative
#print axioms squaredGain_radial

end LeanProofs.IPRA.Analysis.GaussianFillingAction
