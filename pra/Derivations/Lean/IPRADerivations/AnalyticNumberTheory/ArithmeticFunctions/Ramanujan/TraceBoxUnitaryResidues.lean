import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicInverseMod
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxFrameRestriction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.QuadraticClassPacking

/-! # Invariance of the two unitary tests under local congruence

Coefficients can be replaced simultaneously at every prime. The
frame parameters may change along with the matrix programs, as
long as they give the same order, dimensions and local residues. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
  (frameTests subst_frameTests adjoint inverse_columns_mod frameArgs diagonalArgs orderField targetField sourceField
    order_field target_field source_field)
open LeanProofs.IPRA.Algebra.QuadraticPrincipalIdeal (liftZ)
open LeanProofs.IPRA.QBody (rectMod localRect subst_localRect local_rect_at localWord local_word_iff)
open ModularArithmetic.PrimePowerCRT (part_positive subst_primePart)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pairTests (X Y : QBody) (e f : ZT n) (T P U V z K p : PTm n) :=
  frameTests X (adjoint X orderField targetField) Y (adjoint Y orderField sourceField)
    e f T P U V (frameArgs P U V z) K p

ipra_subst pairTests [subst_frameTests,frameArgs,subst_pairT]

theorem pair_tests_mod (X Y R S : QBody) (e f : ZT n) (T P U V x y K p q : PTm n)
    (hk : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] le one P)
    (r : Γ ⊢[PRAAx] rectMod X R K (U*U) (phi P)
      (pairT p (frameArgs P U V x)) (pairT q (frameArgs P U V y)))
    (s : Γ ⊢[PRAAx] rectMod Y S K (V*V) (phi P)
      (pairT p (frameArgs P U V x)) (pairT q (frameArgs P U V y)))
    (h : Γ ⊢[PRAAx] pairTests X Y e f T P U V x K p) :
    Γ ⊢[PRAAx] pairTests R S e f T P U V y K q :=
  .andI
    (inverse_columns_mod X R orderField targetField _ _ e P U V _ _ p q K hk hp
      (order_field _ _ _ _) (target_field _ _ _ _) (order_field _ _ _ _) (target_field _ _ _ _)
      r h.andE₁)
    (inverse_columns_mod Y S orderField sourceField _ _ f P V U _ _ p q K hk hp
      (order_field _ _ _ _) (source_field _ _ _ _) (order_field _ _ _ _) (source_field _ _ _ _)
      s h.andE₂)

theorem unitary_of_local (X Y R S : QBody) (T P U V a L H K x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P)
    (r : Γ ⊢[PRAAx] localRect X R K (U*U) (phi P)
      (translatedFrame T P U V a K x) (translatedFrame T P U V a K y))
    (s : Γ ⊢[PRAAx] localRect Y S K (V*V) (phi P)
      (translatedFrame T P U V a K x) (translatedFrame T P U V a K y))
    (h : Γ ⊢[PRAAx] unitaryFactors X Y T P U V a L H K x) :
    Γ ⊢[PRAAx] unitaryFactors R S T P U V a L H K y := by
  unfold unitaryFactors frameFactors
  ipra_enter [hl,hr,hd] with [hp,r,s] using
    [subst_localRect,translatedFrame,frameArgs,diagonalArgs,subst_pairT,phi,subst_primePart]
  have u := ((h.allOpen.wk2.wk.impE hl).impE hr).impE hd
  simp only [Syn.shift,translatedFrame,frameArgs,diagonalArgs,subst_pairT,liftZ,ZT.subst_mul,ZT.subst_ofNat] at u
  have hk := part_positive _ (Syn.shift K) hr
  have f := local_rect_at X R _ _ _ _ _ _ r hl hr
  have g := local_rect_at Y S _ _ _ _ _ _ s hl hr
  exact pair_tests_mod X Y R S _ _ _ _ _ _ _ _ _ _ _ hk hp f g u

theorem unitary_word_iff (X Y R S : QBody) (T P U V a L H K x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] le one K)
    (r : Γ ⊢[PRAAx] localWord X K (U*U) (phi P) (translatedFrame T P U V a K x) ≐
      localWord R K (U*U) (phi P) (translatedFrame T P U V a K y))
    (s : Γ ⊢[PRAAx] localWord Y K (V*V) (phi P) (translatedFrame T P U V a K x) ≐
      localWord S K (V*V) (phi P) (translatedFrame T P U V a K y)) :
    Γ ⊢[PRAAx] Fm.iff (unitaryFactors X Y T P U V a L H K x)
      (unitaryFactors R S T P U V a L H K y) := by
  have eq (A B : QBody) (M z w : PTm n) := local_word_iff A B K M (phi P)
    (translatedFrame T P U V a K z) (translatedFrame T P U V a K w) hk
  exact .iffI
    (.impI (unitary_of_local X Y R S T P U V a L H K x y hp.wk
      ((eq X R _ x y).iffMp r).wk ((eq Y S _ x y).iffMp s).wk .hyp0))
    (.impI (unitary_of_local R S X Y T P U V a L H K y x hp.wk
      ((eq R X _ y x).iffMp r.eqSymm).wk ((eq S Y _ y x).iffMp s.eqSymm).wk .hyp0))

#print axioms subst_pairTests
#print axioms pair_tests_mod
#print axioms unitary_of_local
#print axioms unitary_word_iff

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
