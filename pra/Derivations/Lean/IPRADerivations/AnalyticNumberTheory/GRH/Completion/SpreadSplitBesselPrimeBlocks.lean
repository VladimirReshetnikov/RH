import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselBlockAction

/-! Apply the split-level estimate with an arbitrary finite set
of blocks at the other prime. Translation, its inverse and the
full error projection are now computed inside the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open SpreadSingular (field)
open SpreadClassMass (price)
open SpreadRestriction (inclusion)
open SpreadMatrixCompression renaming energy → massSq
open SpreadLevelScale (coefficient)
open Labels.PrimeFactors (bits block)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_blocks (U D V T loc back : PTm 2)
    (p r k s A m b H d z M Y y F C J w t : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le two b)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one d) (hj : Γ ⊢[PRAAx] le one J)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m H) :
    let N := dimension r k
    let K := coefficient b
    let G := survivors p N s
    let B := C*G
    let u := blockData p N s w
    let W := reserve G d
    let P := RegularFrame.ideal p N s A m
    let L := level U p r k s A m d W z
    let X := columns D Y G P M d b y
    (Γ ⊢[PRAAx] le (K*K*s*(one+H+two*N)) p) →
    (Γ ⊢[PRAAx] le (block p N*bits (K*K)) s) →
    (Γ ⊢[PRAAx] originalDiagonal U G p r k s d W z) →
    (Γ ⊢[PRAAx] unitary D G M (parameters p N s) y) →
    (Γ ⊢[PRAAx] inclusion loc back J B u) →
    (Γ ⊢[PRAAx] price (J*d) (pw b (num 12)) (massSq F B (d*d))) →
    (Γ ⊢[PRAAx] orbitValues (onBlocks translate) loc V T F J G d u t) →
    (Γ ⊢[PRAAx] errors (amplitude D) U T G d (frameData Y M d y) z t) →
    (Γ ⊢[PRAAx] L.tests b d ⋏ L.residual b d M X) := by
  intro N K G B u W P L X size places diag rep hr budget cov err
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have act := block_action p N s C w f
  have hq := error_projection _ _ p N s A m B u f act
  have law := orbit_law _ _ _ _ _ _ _ P _ _ _ _ _ _ _ hr act cov
  exact prime_frame U D V T loc back _ p r k s A m b H d z M Y y _ F B J u t
    hp hb hh hd hj hn e hq hr budget size places diag rep law err

#print axioms prime_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
