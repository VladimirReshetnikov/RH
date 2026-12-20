import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRealComparison
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadTranslatedOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBundleEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedPayment

/-! A moment bound on the full family suffices for the compressed
translates. Compute each reference moment in its own coordinate
system and cancel the common number of left translates. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCompressedMoment

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE transitive)
open SpreadGreedyStack (target)
open SpreadGramEntries (Coordinates)
open SpreadOrthogonalProjector (gram)
open SpreadProjectionPairing (orthogonal)
open SpreadTranslatedTable (reference)
open SpreadTranslatedArray (coordinates cost funded all_blocks)
open SpreadTranslateBundle (total image compression)
open SpreadTranslatedMoment (fourth moment budget cleared)
open SpreadTranslatedUnitary (recorded action orbit)
open SpreadRealTrace (reads change_read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem capture (X : Coordinates) (T : PTm 3) (p inv U : PTm 2) (G L d x E : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (r : Γ ⊢[PRAAx] recorded X T G L d x E)
    (a : Γ ⊢[PRAAx] action T p inv U G L d x) :
    Γ ⊢[PRAAx] reads (total T G L d x)
      (ZT.ofNat (G*ap2 (sumF (reference X)) (d*(G*d)) x)) (fourth E) := by
  have hG := le_congr (.eqRefl one) r.andE₁ (Common.one_le_succ _)
  have t := r.andE₂.andE₂.andE₂
  refine change_read (.eqRefl _) ?_ (SpreadTranslateBundle.value X T _ _ _ _ _ _ t.andE₁ t.andE₂
    hd (Common.one_le_mul G d hG hd))
  rw [ZT.toZ_ofNat,ZT.toZ_ofNat]
  exact natEq (orbit X T p inv U _ _ _ _ _ r a)

theorem compare (X Y : Coordinates) (T S : PTm 3) (p inv U q rev V : PTm 2)
    (R G L M d x y E F : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] orthogonal (gram R L M) M)
    (e : Γ ⊢[PRAAx] image T S R G L M d x y)
    (r : Γ ⊢[PRAAx] recorded X T G L d x E) (s : Γ ⊢[PRAAx] recorded Y S G M d y F)
    (a : Γ ⊢[PRAAx] action T p inv U G L d x) (b : Γ ⊢[PRAAx] action S q rev V G M d y) :
    Γ ⊢[PRAAx] rationalLE (moment T G L d x) (moment S G M d y) := by
  have u := capture X T p inv U G L d x E hd r a
  have v := capture Y S q rev V G M d y F hd s b
  unfold recorded at r s
  ipra_rcases r as ⟨hG,hL,hx,hE,rows⟩
  ipra_rcases s as ⟨hG',hM,hy,hF,cols⟩
  have h2 := Common.one_le_mul _ _ hE hE
  have k2 := Common.one_le_mul _ _ hF hF
  exact GaussianRealComparison.transfer _ _ _ _ _ _ _ _ _
    (le_congr (.eqRefl _) hG (Common.one_le_succ _)) (Common.one_le_mul _ _ h2 h2)
    (Common.one_le_mul _ _ k2 k2) (cleared X T _ _ _ _ _ hG hL hx hE rows hd)
    (cleared Y S _ _ _ _ _ hG' hM hy hF cols hd) u v
    (compression T S R G L M d x y hd hp e)

theorem generated (T : PTm 3) (G L d x : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (hL : Γ ⊢[PRAAx] target x ≐ L)
    (hx : Γ ⊢[PRAAx] fstT (sndT x) ≐ d) :
    Γ ⊢[PRAAx] recorded (coordinates T) T G L d x (cost T G L d x) :=
  .andI hG (.andI hL (.andI hx (.andI (funded _ _ _ _ _) (all_blocks T G L d x hG hL hx zero))))

theorem inherit_budget (T S : PTm 3) (p inv U q rev V : PTm 2)
    (R G L M d x y A H D : PTm n)
    (hG : Γ ⊢[PRAAx] succ (fstT x) ≐ G) (hL : Γ ⊢[PRAAx] target x ≐ L)
    (hx : Γ ⊢[PRAAx] fstT (sndT x) ≐ d)
    (hG' : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hM : Γ ⊢[PRAAx] target y ≐ M)
    (hy : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] orthogonal (gram R L M) M)
    (e : Γ ⊢[PRAAx] image T S R G L M d x y)
    (a : Γ ⊢[PRAAx] action T p inv U G L d x) (b : Γ ⊢[PRAAx] action S q rev V G M d y)
    (bound : Γ ⊢[PRAAx] budget S G M d y A H D) :
    Γ ⊢[PRAAx] budget T G L d x A H D :=
  transitive (compare _ _ T S p inv U q rev V R G L M d x y _ _ hd hp e
    (generated T G L d x hG hL hx) (generated S G M d y hG' hM hy) a b) bound

#print axioms inherit_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCompressedMoment
