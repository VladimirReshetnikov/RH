import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselWeightedModel

/-! The split estimate only needs a bound on the diagonal
after averaging with the projection coefficients. No original
diagonal equation for each group element is required. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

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

theorem prime_weighted (U D V R S loc back forward backward : PTm 2)
    (p r k s A m b H T l z M Y y C J w h v : PTm n)
    (hp : Γ ⊢[PRAAx] Primes.prime p) (hb : Γ ⊢[PRAAx] le two b)
    (hh : Γ ⊢[PRAAx] le one H) (hd : Γ ⊢[PRAAx] le one (T*l)) (hj : Γ ⊢[PRAAx] le one J)
    (hn : Γ ⊢[PRAAx] le two (dimension r k)) (e : Γ ⊢[PRAAx] complement p r k s A m H) :
    let d := T*l
    let N := dimension r k
    let K := coefficient b
    let G := survivors p N s
    let B := C*G
    let u := blockData p N s w
    let F := rawTable R S B d h v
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
    (Γ ⊢[PRAAx] classAction (onBlocks translate) loc V R S (atInverse (amplitude D)) (stars U)
      forward backward J G T l u h v (pairT (parameters p N s) (frameData Y M d y)) (pairT d z)) →
    (Γ ⊢[PRAAx] L.tests b d ⋏ L.residual b d M X) := by
  intro d N K G B u F W P L X size places diag rep hr budget cov
  have f : Γ ⊢[PRAAx] field p N := .andI hp.andE₁ (.andI (le_trans Common.one_le_two hn) hp)
  have left := reverse_action (onBlocks translate) loc V R S D U p N s M d Y y J u h v z
    f rep (class_action cov)
  have paid := adjoint_budget R S B d h v _ _ hd budget
  have act := block_action p N s C w f
  have hq := error_projection _ _ p N s A m B u f act
  have rows := raw_orbits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hr act left
  have law := orbit_law _ _ _ _ _ _ _ P _ _ _ _ _ _ _ hr act rows
  have first := before_of_frame loc back _ U V D _ G b P z d M X _ _ B J u Y y _
    hb hd hj hq hr paid law (raw_errors _ _ _ _ _ _) (ideal_action D p N s A m M y f rep)
    (SpreadInducedAction.same_self _ _ _)
  have good := tests U p r k s A m b H d W z hp (le_trans Common.one_le_two hb) hh hd hn e size places
  have change := weighted_change U G K P p r k s d W z hd (le_refl _) diag
  exact .andI good (combine (gram X M d) (principal U G K P z d) (L.principal b d)
    d (num 32) hd (by ipra_le!) first (energy_paid _ d hd change))

#print axioms prime_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
