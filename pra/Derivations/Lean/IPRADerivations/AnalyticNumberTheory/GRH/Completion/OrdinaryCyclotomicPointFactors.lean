import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxPointQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicBasisChange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryCyclotomicReader

/-! # Listing the local actions of two ordinary points

The target comes first and the source second. Their arbitrary support
cutoffs and their clearing factors need not agree. The paired basis
uses the quadratic coefficient of the selected twist. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 69000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicFrame (pairedBasis)
open CyclotomicPowerMatrix (subst_pairedConjugation)
open FinalLevelPlaceCount (fullCount)
open OrdinaryTraceExtension (cyclicData cyclic_paired_conjugation)
open OrdinaryTraceOrder (binaryIndex ternaryIndex level_conductor)
open OrdinaryTwistParameter (coefficient coefficient_spec)
open PrimeRemainderAdmissibleConductor (conductor)
open Ramanujan.TraceBox (targetPoint sourcePoint pointPair point_factors unitaryFactors
  listedActions point_translation)
open RationalKrylovMatrix (subst_krylov)
open RationalMatrixAlgebra (subst_matEq)
open RationalPositiveDefiniteInverse (subst_ratInv)
open RationalQuadratic (subst_outerChange)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d : PTm n}

theorem moving_paired_basis (X : PTm n) (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239) :
    let G := (cyclicData (binaryIndex X) (ternaryIndex X)).generator
    let O := atLevel d X
    Γ ⊢[PRAAx] pairedBasis O.E O.a O.C (coefficient d) (conductor (num 18480) X) G.T G.X := by
  have star := cyclic_paired_conjugation (binaryIndex X) (ternaryIndex X) (coefficient_spec res).andE₁
  dsimp only at star
  ipra_rw [level_conductor X] at star using [subst_matEq,subst_outerChange,subst_ratInv,
    subst_krylov,phi,subst_pairedConjugation]
  have tr := level_transport (Γ := Γ) X
  have act := moving_actions X res
  exact ipra_and [tr.andE₁,trace_basis_at_level d X res,act.andE₁,act.andE₂.andE₁,tr.andE₂,star]

def readerPair (X U V D t R u : PTm n) :=
  pointPair (levelBasis X) (fullCount (num 18480) X) U V D t R u

variable {Δ : List (Fm PTm 1)} {F G : PTm 2} {z X U V D R t u K : PTm 1}

theorem moving_factors (s K : PTm 1) (res : Δ ⊢[PRAAx] rem z (num 18480) ≐ num 9239)
    (f : Δ ⊢[PRAAx] movingPoint F z X U D t) (g : Δ ⊢[PRAAx] movingPoint G z X V R u) :
    Δ ⊢[PRAAx] unitaryFactors (targetPoint F) (sourcePoint G) (coefficient z) (conductor (num 18480) X)
      U V s (readerScale F X U D t) (readerScale G X V R u) K (readerPair X U V D t R u) :=
  point_factors s K (moving_paired_basis X res) f g

theorem moving_translation (s : PTm 1) (hk : Δ ⊢[PRAAx] le one K)
    (res : Δ ⊢[PRAAx] rem z (num 18480) ≐ num 9239)
    (f : Δ ⊢[PRAAx] movingPoint F z X U D t) (g : Δ ⊢[PRAAx] movingPoint G z X V R u) :
    Δ ⊢[PRAAx] listedActions (targetPoint F) (sourcePoint G) (coefficient z) (conductor (num 18480) X)
      U V s (readerScale F X U D t) (readerScale G X V R u) K (readerPair X U V D t R u) :=
  point_translation s hk (moving_paired_basis X res) f g

#print axioms moving_paired_basis
#print axioms moving_factors
#print axioms moving_translation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
