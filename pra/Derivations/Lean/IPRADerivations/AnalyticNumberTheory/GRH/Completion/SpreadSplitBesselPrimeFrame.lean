import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselTransfer

/-! Apply the split-level tests to the actual projected columns.
The inputs concern a unitary representation, its original
amplitudes, the unprojected moment and the diagonal identity. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadSingular (field)
open SpreadProjectionPairing (orthogonal)
open SpreadClassMass (price)
open SpreadRestriction (inclusion)
open SpreadMatrixCompression renaming energy → massSq
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (bits block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_frame (U D V T loc back moveIndex : PTm 2)
    (p r k s A m b H d z M Y y Q F B J u t : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le two b)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m H)
    (hq : Γ ⊢[PRAAx] orthogonal Q B) (hr : Γ ⊢[PRAAx] inclusion loc back J B u)
    (budget : Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F B (d*d))) :
    let N := dimension r k
    let K := coefficient b
    let G := survivors p N s
    let W := reserve G d
    let P := RegularFrame.ideal p N s A m
    let L := level U p r k s A m d W z
    let X := columns D Y G P M d b y
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] originalDiagonal U G p r k s d W z) →
    (Γ ⊢[PRAAx] unitary D G M (parameters p N s) y) →
    (Γ ⊢[PRAAx] product_law loc moveIndex V T Q (weights firstRow G P) F B J G d u t) →
    (Γ ⊢[PRAAx] errors (amplitude D) U T G d (frameData Y M d y) z t) →
    (Γ ⊢[PRAAx] L.tests b d ⋏ L.residual b d M X) := by
  intro N K G W P L X size places diag rep law err
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have act := ideal_action D p N s A m M y f rep
  have first := before_of_frame loc back moveIndex U V D T G b P z d M X Q F B J u Y y t
    hb hd hj hq hr budget law err act (SpreadInducedAction.same_self _ _ _)
  exact at_prime U p r k s A m b H d z M X hp (le_trans Common.one_le_two hb) hh hd hn e
    size places diag first

#print axioms prime_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
