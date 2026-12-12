import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTraceComparison

/-! Feed the checks on the two original amplitude traces or on
the scalar means into the one-prime cost estimate. All projection
coefficients and the reference character are handled internally. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadSingular (field)
open SpreadClassPairing (character)
open SpreadClassMass (price)
open SpreadRestriction (inclusion)
open SpreadMatrixCompression renaming energy → massSq
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (bits block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_comparison (D E loc back forward backward localMatrix : PTm 2)
    (p r k s A m b H T l M Y y C J w h : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le two b)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one (T*l)) (hj : Γ ⊢[PRAAx] le one J)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m H) :
    let d := T*l
    let N := dimension r k
    let K := coefficient b
    let G := survivors p N s
    let B := C*G
    let u := blockData p N s (layout T l w)
    let F := packedRows E B d h
    let U := remainderModel (amplitude D) E
    let z := rawData d (frameData Y M d y) h
    let P := RegularFrame.ideal p N s A m
    let X := columns D Y G P M d b y
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] traceComparison (amplitude D) E p r k s d (frameData Y M d y) h) →
    (Γ ⊢[PRAAx] unitary D G M (parameters p N s) y) →
    (Γ ⊢[PRAAx] inclusion loc back J B u) →
    (Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F B (d*d))) →
    (Γ ⊢[PRAAx] remainderAction (onBlocks translate) loc E forward backward localMatrix
      J G T l u h) →
    (Γ ⊢[PRAAx] paid X (principal U G K P z d) M d) := by
  intro d N K G B u F U z P X size places test
  have cap := prime_cap p r k s A m b H hp (le_trans Common.one_le_two hb) hh hn e size places
  have e' := comparison (amplitude D) E p r k s A m K d (frameData Y M d y) h hp hd cap test
  exact prime_rational D E loc back forward backward localMatrix p r k s A m b H T l M Y y C J w h
    hp hb hh hd hj hn e size places e'

#print axioms prime_comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
