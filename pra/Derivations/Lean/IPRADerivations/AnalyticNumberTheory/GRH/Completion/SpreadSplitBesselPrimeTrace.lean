import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTracePaid

/-! One scalar inequality on the weighted trace replaces
every individual diagonal condition. Apply the error allowance
to the uncorrected model itself at scale 32. -/

set_option autoImplicit false
set_option maxHeartbeats 255000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadSingular (field)
open SpreadOrthogonalProjector (gram)
open SpreadClassMass (price)
open SpreadRestriction (inclusion)
open SpreadMatrixCompression renaming energy → massSq
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (bits block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_trace (D E loc back forward backward localMatrix : PTm 2)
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
    let W := reserve G d
    let P := RegularFrame.ideal p N s A m
    let L := level U p r k s A m d W z
    let X := columns D Y G P M d b y
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] traceCost (principal U G K P z d) (L.principal b d) d) →
    (Γ ⊢[PRAAx] unitary D G M (parameters p N s) y) →
    (Γ ⊢[PRAAx] inclusion loc back J B u) →
    (Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F B (d*d))) →
    (Γ ⊢[PRAAx] remainderAction (onBlocks translate) loc E forward backward localMatrix
      J G T l u h) →
    (Γ ⊢[PRAAx] paid X (principal U G K P z d) M d) := by
  intro d N K G B u F U z W P L X size places diag rep hr budget cov
  have first := before_remainder D E loc back forward backward localMatrix p r k s A m b T l M Y y
    C J w h hp hb hd hj hn rep hr budget cov
  have good := tests U p r k s A m b H d W z hp (le_trans Common.one_le_two hb) hh hd hn e size places
  exact trace_paid L U G P z b d M X good diag first

#print axioms prime_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
