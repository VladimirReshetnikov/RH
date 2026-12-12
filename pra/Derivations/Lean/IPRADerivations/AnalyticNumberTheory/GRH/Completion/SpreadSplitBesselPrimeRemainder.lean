import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRemainderOrbit

/-! The split-prime estimate with a single family of matrices
on the product. Supply the complementary terms, their moment
and one slice law. The uncorrected model is computed from that
same family on the first block and the compressed action. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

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

theorem before_remainder (D E loc back forward backward localMatrix : PTm 2)
    (p r k s A m b T l M Y y C J w h : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le two b)
    (hd : Γ ⊢[PRAAx] le one (T*l)) (hj : Γ ⊢[PRAAx] le one J)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) :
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
    (Γ ⊢[PRAAx] unitary D G M (parameters p N s) y) →
    (Γ ⊢[PRAAx] inclusion loc back J B u) →
    (Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F B (d*d))) →
    (Γ ⊢[PRAAx] remainderAction (onBlocks translate) loc E forward backward localMatrix
      J G T l u h) →
    (Γ ⊢[PRAAx] before U G K P z d M X) := by
  intro d N K G B u F U z P X rep hr budget cov
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have dims := layout_at (Γ := Γ) p N s T l w
  have act := block_action p N s C (layout T l w) f
  have rows := remainder_orbits hd dims.andE₁ dims.andE₂ hr act cov
  have law := orbit_law _ _ _ _ _ _ _ P _ _ _ _ _ _ _ hr act rows
  have paid : Γ ⊢[PRAAx] price (J*d) (pw b (num 12))
      (massSq (packedRows (stars E) B d (pairT d h)) B (d*d)) := by
    ipra_rw [packed_moment E B d h hd] using [SpreadClassMass.subst_price]
    exact budget
  have hq := error_projection _ _ p N s A m B u f act
  exact before_of_frame loc back _ U (translates forward localMatrix) D (stars E)
    G b P z d M X _ _ B J u Y y (pairT d h) hb hd hj hq hr paid law
    (remainder_errors _ _ _ _ _ _ hd) (ideal_action D p N s A m M y f rep)
    (SpreadInducedAction.same_self _ _ _)

theorem prime_remainder (D E loc back forward backward localMatrix : PTm 2)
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
    (Γ ⊢[PRAAx] weightedDiagonal U G K P p r k s d W z) →
    (Γ ⊢[PRAAx] unitary D G M (parameters p N s) y) →
    (Γ ⊢[PRAAx] inclusion loc back J B u) →
    (Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F B (d*d))) →
    (Γ ⊢[PRAAx] remainderAction (onBlocks translate) loc E forward backward localMatrix
      J G T l u h) →
    (Γ ⊢[PRAAx] L.tests b d ⋏ L.residual b d M X) := by
  intro d N K G B u F U z W P L X size places diag rep hr budget cov
  have first := before_remainder D E loc back forward backward localMatrix p r k s A m b T l M Y y
    C J w h hp hb hd hj hn rep hr budget cov
  have good := tests U p r k s A m b H d W z hp (le_trans Common.one_le_two hb) hh hd hn e size places
  have change := weighted_change U G K P p r k s d W z hd (le_refl _) diag
  exact .andI good (combine (gram X M d) (principal U G K P z d) (L.principal b d)
    d (num 32) hd (by ipra_le!) first (energy_paid _ d hd change))

#print axioms before_remainder
#print axioms prime_remainder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
