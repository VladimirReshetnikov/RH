import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeCharacteristic
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameRationalPath

/-! # A finite obstruction to powers of the rational characteristic polynomial

A monic proper power in prime dimension forces the mth power of
one integral scalar translate to vanish. The reduction at a single
split place rules out this translate. The prime used for reduction
need not be larger than the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 710000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCharacteristicVariation (powerPresentation prime_power_shift)
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t m i A B C R x k d e : PTm n} {U : PTm 2}

theorem liftedPath_no_proper_power (F : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] prime m)
    (ht : Γ ⊢[PRAAx] le one t) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : Γ ⊢[PRAAx] integralRect p A m m)
    (steps : Γ ⊢[PRAAx] formSteps U p m i x k)
    (loc : Γ ⊢[PRAAx] localPack p t m m A ≐
      mul (pw p t) m m m (liftedPath U (pw p t) p m i x k) B)
    (square : let Q := pw p t
      let Δ := lineScale Q m i p
      Γ ⊢[PRAAx] mul Q m m m Δ B ≐ mul Q m m m C Δ)
    (inv : Γ ⊢[PRAAx] mul (pw p t) m m m B R ≐ unit (pw p t) m)
    (he : Γ ⊢[PRAAx] le two e) :
    Γ ⊢[PRAAx] neg (powerPresentation A m F d e) := by
  ipra_enter [h] with [hp,hm,ht,hi,ha,steps,loc,square,inv,he]
  have r := prime_power_shift hp hm ha he h
  exact (liftedPath_translate_nonzero m hp ht hm.andE₁ hi ha r.andE₁ steps loc square inv).impE r.andE₂

#print axioms liftedPath_no_proper_power

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
