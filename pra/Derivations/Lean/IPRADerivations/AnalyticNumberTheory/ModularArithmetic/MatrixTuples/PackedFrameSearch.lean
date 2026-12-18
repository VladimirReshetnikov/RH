import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalSelectors
import IPRADerivations.Foundations.BoundedReflection

/-! # A bounded test for split injections of residue matrices -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (wit one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t l d M L V R : PTm n}

private def leftTest : PTm 2 :=
  let a := fstT (var 1)
  let p := fstT (fstT a)
  let t := sndT (fstT a)
  let l := fstT (sndT a)
  eqb (mul p l t l (var 0) (sndT (var 1))) (unit p l)

def frameTest (p t l M : PTm n) := exB leftTest (size p l t) (dims p t l zero M)
def frameInverse (p t l M : PTm n) := wit leftTest (size p l t) (dims p t l zero M)

ipra_subst frameTest [exB,allB,subst_size,subst_dims]
ipra_subst frameInverse [wit,Search.mu,subst_size,subst_dims,subst_ap2]

private theorem leftTest_at (p t l M L : PTm n) :
    Γ ⊢[PRAAx] inst2 leftTest L (dims p t l zero M) ≐ eqb (mul p l t l L M) (unit p l) := by
  unfold dims
  ipra_eval [leftTest,subst_eqb,subst_mul,subst_unit]

theorem frameTest_of (hl : Γ ⊢[PRAAx] lt L (size p l t))
    (e : Γ ⊢[PRAAx] mul p l t l L M ≐ unit p l) :
    Γ ⊢[PRAAx] frameTest p t l M ≐ one := by
  have a := (leftTest_at _ _ _ _ _).eqTrans (eqb_of_eq e)
  exact ex_intro _ (.impI (one_ne_zero _ (a.wk.eqSymm.eqTrans .hyp0))) hl

theorem frameInverse_spec (h : Γ ⊢[PRAAx] frameTest p t l M ≐ one) :
    Γ ⊢[PRAAx] lt (frameInverse p t l M) (size p l t) ⋏
      mul p l t l (frameInverse p t l M) M ≐ unit p l := by
  have a := ex_elim _ h
  exact .andI a.andE₁ (eq_of_eqb_ne (.impI (a.andE₂.wk.impE ((leftTest_at _ _ _ _ _).eqTrans .hyp0))))

theorem frameTest_cases (p t l M : PTm n) :
    Γ ⊢[PRAAx] (frameTest p t l M ≐ zero) ⋎ (frameTest p t l M ≐ one) :=
  ex_cases _ _ _

theorem horizontal_frame (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (h : Γ ⊢[PRAAx] frameTest p t l M ≐ one) (hr : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d)
    (hz : Γ ⊢[PRAAx] mul p d t l R M ≐ zero) :
    Γ ⊢[PRAAx] frameTest p t N (horizontal p t l M V) ≐ one :=
  frameTest_of (extendInverse_lt _ _ _ _ (le_trans Common.one_le_two hp) hn)
    (extendInverse_mul hp hn hm hv (frameInverse_spec h).andE₂ hr hz)

theorem horizontal_frame_parts (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (h : Γ ⊢[PRAAx] frameTest p t N (horizontal p t l M V) ≐ one) :
    let R := lowerPart p l d t (frameInverse p t N (horizontal p t l M V))
    Γ ⊢[PRAAx] (frameTest p t l M ≐ one) ⋏ (mul p d t l R M ≐ zero) ⋏ mul p d t d R V ≐ unit p d := by
  have a := frameInverse_spec h
  have b := horizontal_inverse_parts hp hn hm hv a.andE₁ a.andE₂
  exact .andI (frameTest_of (upperPart_lt _ _ _ _ (le_trans Common.one_le_two hp)) b.andE₁.andE₁) b.andE₂

#print axioms horizontal_frame
#print axioms horizontal_frame_parts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
