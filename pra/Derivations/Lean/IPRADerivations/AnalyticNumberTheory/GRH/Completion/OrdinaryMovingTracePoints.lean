import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxBinaryCharacter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTwistParameter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumUnmovedSeries

/-! # Trace points at the selected discriminant

Both programs read the discriminant from the same parameter as the
Gaussian scale. The lifted root used in the support test therefore
agrees with the one used to form the integral columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root subst_root)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (accepts pairing subst_accepts subst_pairing wordData integralA integralB
    exactExponents character character_on_words)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (size word supported)
open GaussianSignedBoxPairing (table pairing_at)
open GaussianSignedBoxSeries (base)
open GaussianSignedShell (invertible)
open OrdinaryTwistParameter (coefficient subst_coefficient)
open TerminalVacuumUnmovedSeries (params args series reciprocal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def support : PTm 3 :=
  let L := fstT (fstT (var 2))
  let P := sndT (fstT (var 2))
  let d := fstT (sndT (var 2))
  let k := sndT (sndT (sndT (var 2)))
  accepts L (phi P) P (root (coefficient d) k) (var 1) (var 0)

def exponent : PTm 3 :=
  let L := fstT (fstT (var 2))
  let P := sndT (fstT (var 2))
  let d := fstT (sndT (var 2))
  let k := sndT (sndT (sndT (var 2)))
  pairing L (phi P) P (root (coefficient d) k)
    (fstT (var 0)) (sndT (var 0)) (fstT (var 1)) (sndT (var 1))

theorem support_at (L P d y k s w : PTm n) :
    Γ ⊢[PRAAx] inst3 support w s (params L P d y k) ≐
      accepts L (phi P) P (root (coefficient d) k) s w := by
  ipra_eval [support,params,subst_accepts,subst_root,subst_coefficient,phi,subst_ap2]

theorem exponent_at (L P d y k s w t v : PTm n) :
    Γ ⊢[PRAAx] inst3 exponent (pairT s w) (pairT t v) (params L P d y k) ≐
      pairing L (phi P) P (root (coefficient d) k) s w t v := by
  ipra_eval [exponent,params,subst_pairing,subst_root,subst_coefficient,phi,subst_ap2]

def occupied (L P d y k s i : PTm n) :=
  lt i (size support (L*phi P) s (params L P d y k))

def point (L P d y k s i : PTm n) :=
  let w := word support (L*phi P) s (params L P d y k) i
  wordData L (phi P) P (root (coefficient d) k) s w

def tableBit (L P d y k B s i t j : PTm n) :=
  let H := L*phi P
  let q := base H H (params L P d y k) B
  inst3 (table support exponent) (GaussianSignedBoxPoints.position support s i q)
    (GaussianSignedBoxPoints.position support t j q) q

theorem selected (L P d y k s i : PTm n)
    (hi : Γ ⊢[PRAAx] occupied L P d y k s i) :
    let w := word support (L*phi P) s (params L P d y k) i
    Γ ⊢[PRAAx] le one (accepts L (phi P) P (root (coefficient d) k) s w) :=
  le_congr (.eqRefl _) (support_at L P d y k s _) (supported hi).andE₂

theorem character_on_points (L P d y k B s i t j : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (coefficient d) k))
    (even : Γ ⊢[PRAAx] dvd two (coefficient d))
    (hi : Γ ⊢[PRAAx] occupied L P d y k s i) (hj : Γ ⊢[PRAAx] occupied L P d y k t j) :
    let x := point L P d y k s i
    let v := point L P d y k t j
    Γ ⊢[PRAAx] exactExponents integralA integralB L (phi P) P (coefficient d) x v ⋏
      tableBit L P d y k B s i t j ≐ character integralA integralB L (phi P) P (coefficient d) x v := by
  have h := character_on_words L (phi P) P (coefficient d) k s _ t _ hp hd even
    (selected L P d y k s i hi) (selected L P d y k t j hj)
  have pair := pairing_at support exponent (L*phi P) (L*phi P) (params L P d y k) B s t i j hi hj
  exact .andI h.andE₁ (pair.eqTrans ((exponent_at L P d y k s _ t _).eqTrans h.andE₂))

theorem moving_reciprocal (L P d k : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] Primes.prime d)
    (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7) :
    Γ ⊢[PRAAx] invertible (series support exponent) (args L P d k) :=
  reciprocal support exponent L P d k hp hd class7

#print axioms support_at
#print axioms exponent_at
#print axioms selected
#print axioms character_on_points
#print axioms moving_reciprocal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
