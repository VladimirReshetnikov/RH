import IPRADerivations.Analysis.Barnes.Taylor.Grids.EvenGrids.GaussianBarnesCanonicalFiniteTaylorEvenGridWindows
import IPRADerivations.Analysis.Barnes.Taylor.Grids.EvenGrids.GaussianBarnesCanonicalFiniteTaylorEvenGridLimit

/-!
# Fixed Barnes factorial quotient and the next mixed grid

Quadratic comparisons at both endpoints of the same finite product
yield a linear difference-quotient estimate after normalization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalFiniteTaylorGridIncrementRate

open_ipra
open ComplexLogarithmRemainder (add normSq)
open GaussianBarnesCanonicalFiniteTaylorEvenGridComparison (observed)
open GaussianBarnesCanonicalFiniteTaylorEvenGridLimit (quadraticClock uniformGain uniform_rate)
open GaussianBarnesCanonicalCofinalTaylorGridIncrementRate (increment_rate_of_endpoints step_width_of_small)
open GaussianBarnesCanonicalCofinalTaylorGridObservations (deadline)
open GaussianBarnesCanonicalFiniteTaylorGridObservations (literalGrid)
open GaussianBarnesCanonicalFiniteTaylorMixedGridPolynomial (mixedGrid)
open GaussianBarnesCanonicalHigherRows (previous)
open GaussianBarnesCanonicalLogCofinal (source)
open GaussianBarnesCanonicalWeightedTaylorBallSource (stepDivisor)
open GaussianL1 (norm1 normSq_le_norm1_square)
open GaussianRationalHorner (ofGaussian qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalReciprocal (reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "F" => GaussianBarnesCanonicalFixedTaylorDerivativeName.nameF
local notation "fd" => GaussianBarnesCanonicalFixedTaylorDerivativeName.data
local notation "gneg" => ComplexLogarithmRemainder.neg

local notation "evenClock" => GaussianBarnesCanonicalFiniteTaylorEvenGridLimit.observationClock

def observationClock (z h R B r M e : PTm n) : PTm n :=
  let p := quadraticClock B
  deadline p B e+(evenClock p z h R B r M e+evenClock p (add z h) h R B r M e)

def numerator (R M e h : PTm n) : PTm n := two*(uniformGain R M e+(uniformGain R M e+one))*norm1 h

theorem rate (z h R B r M J e t u v : PTm n) (hz : Γ ⊢[PRAAx] source z R B)
    (hw : Γ ⊢[PRAAx] source (add z h) R B) (hn : Γ ⊢[PRAAx] le one (normSq h))
    (hsmall : Γ ⊢[PRAAx] le ((e*stepDivisor R)*norm1 h) B)
    (hdeg : Γ ⊢[PRAAx] previous M ≐ succ e) (hJ : Γ ⊢[PRAAx] le e (previous J))
    (ht : Γ ⊢[PRAAx] le (observationClock z h R B r M e) t)
    (hu : Γ ⊢[PRAAx] le (quadraticClock B) u) (hv : Γ ⊢[PRAAx] le (quadraticClock B) v) : Γ ⊢[PRAAx]
    distanceBounded
      (qmul (reciprocal (ofGaussian h B))
        (qsub (natScale two (ap2 F v (fd (add z h) (R+one) B r J e)))
          (natScale two (ap2 F u (fd z (R+one) B r J e))))) (mixedGrid t z h R B r e) (numerator R M e h) B := by
  let k := quadraticClock B
  let Z := evenClock k z h R B r M e
  let Wclock := evenClock k (add z h) h R B r M e
  let K := deadline k B e
  have lateZ : Γ ⊢[PRAAx] le Z t := le_trans (le_add_right Z Wclock) (le_trans (le_add_left (Z+Wclock) K) ht)
  have lateW : Γ ⊢[PRAAx] le Wclock t := le_trans (le_add_left Wclock Z) (le_trans (le_add_left (Z+Wclock) K) ht)
  have lateK : Γ ⊢[PRAAx] le K t := le_trans (le_add_right K (Z+Wclock)) ht
  exact increment_rate_of_endpoints (literalGrid t z h R B r (succ e)) (literalGrid t (add z h) (gneg h) R B r (succ e))
    e h B (uniformGain R M e) (observed t z h R B r e) (observed t (add z h) h R B r e)
    (natScale two (ap2 F v (fd (add z h) (R+one) B r J e))) (natScale two (ap2 F u (fd z (R+one) B r J e)))
    hz.andE₁ hn (uniform_rate (add z h) h R B r M J e t v hw hn hsmall hdeg hJ lateW hv)
    (GaussianBarnesCanonicalFiniteTaylorEvenGridWindows.shifted_equal t z h R B r e)
    (uniform_rate z h R B r M J e t u hz hn hsmall hdeg hJ lateZ hu)
    (GaussianBarnesCanonicalFiniteTaylorEvenGridWindows.centered_rate k t z h R B (norm1 h) r e
      hz (normSq_le_norm1_square h) (step_width_of_small R e (norm1 h) B hsmall) hn lateK)

theorem actual_Barnes_finite_factorial_grid_increment_rate_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 11
    (let z := var 0
     let h := var 1
     let R := var 2
     let B := var 3
     let r := var 4
     let M := var 5
     let J := var 6
     let e := var 7
     let t := var 8
     let u := var 9
     let v := var 10
     (source z R B ⋏ source (add z h) R B ⋏ le one (normSq h) ⋏ le ((e*stepDivisor R)*norm1 h) B) ⟶
       (previous M ≐ succ e ⋏ le e (previous J)) ⟶
       (le (observationClock z h R B r M e) t ⋏ le (quadraticClock B) u ⋏ le (quadraticClock B) v) ⟶
       distanceBounded
         (qmul (reciprocal (ofGaussian h B))
           (qsub (natScale two (ap2 F v (fd (add z h) (R+one) B r J e)))
             (natScale two (ap2 F u (fd z (R+one) B r J e))))) (mixedGrid t z h R B r e) (numerator R M e h) B) :=
  closeUniv 11 (.impI (.impI (.impI (rate _ _ _ _ _ _ _ _ _ _ _
    Prf.hyp1.wk.andE₁ Prf.hyp1.wk.andE₂.andE₁ Prf.hyp1.wk.andE₂.andE₂.andE₁ Prf.hyp1.wk.andE₂.andE₂.andE₂
    Prf.hyp1.andE₁ Prf.hyp1.andE₂ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalFiniteTaylorGridIncrementRate
