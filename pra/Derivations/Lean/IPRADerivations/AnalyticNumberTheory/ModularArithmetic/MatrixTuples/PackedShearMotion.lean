import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearReversal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMovedBlocks

/-! # Action of a bounded shear in a fixed local frame

For a label R modulo p and solution z modulo p^(a+1), move the
action by the lift of z divided by p^a. The diagonal residues at
p^(a+1) are unchanged. The action modulo p changes by the label. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (embed compress)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a e m b r A B C D U K R z : PTm n}

def frameMove (p a m b r K B C D U R z : PTm n) :=
  let k := a+one
  let W := localPack p k b b (compress C B K m b b)
  let T := localPack p k r r (compress U D K m r r)
  shearMove p (pw p k) b r W T (pw p a) R z

def destination (p a m b r K B U z : PTm n) :=
  let Z := rationalLift (pw p (a+one)) b r z
  movedAction K (fractionalMove p a B U Z m b r) m

ipra_subst frameMove [subst_shearMove,subst_localPack,subst_ap2,RationalRadicalConjugacy.subst_compress]
ipra_subst destination [subst_rationalLift,subst_ap2,subst_movedAction,subst_fractionalMove]

theorem frameMove_action (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (f : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+one))))
    (move : Γ ⊢[PRAAx] frameMove p a m b r K B C D U R z) :
    let K' := destination p a m b r K B U z
    let Y := embed B U (rationalLift p b r R) m b r
    let k := a+one
    Γ ⊢[PRAAx] integralRect p K' m m ⋏ modAt p one K' (matMul K (RationalRadicalConjugacy.shear Y m) m m m) m m ⋏
      localPack p k b b (compress C B K' m b b) ≐ localPack p k b b (compress C B K m b b) ⋏
      localPack p k r r (compress U D K' m r r) ≐ localPack p k r r (compress U D K m r r) ⋏
      matEq (compress U B K' m r b) (compress U B K m r b) r b := by
  unfold plane at f
  ipra_obtain ⟨ib,ic,id,iu,cb,ud,_,ub,part,_⟩ := f
  have w := compress_integral hp ic ib ik
  have t := compress_integral hp iu id ik
  have hk := le_add_left (Γ := Γ) one a
  have sol := solves_of_packed_shear (pw p a) R hp hk w t move.andE₂.andE₁ move.andE₂.andE₂
  have clear := clear_fractionalMove a B U (rationalLift (pw p (a+one)) b r z) m b r hp
  have pair := shear_reduction hp ik ib ic id iu (integral_rationalLift p b r R hp) part corner clear sol
  have ix := pair.andE₁
  ipra_obtain ⟨top,bot,low⟩ := moved_blocks hp sol.andE₁ ub cb ud corner
  have left := localPack_eq_of_modAt hp (compress_integral hp ic ib ix) w top
  have right := localPack_eq_of_modAt hp (compress_integral hp iu id ix) t bot
  exact .andI ix (.andI pair.andE₂ (.andI left (.andI right low)))

theorem frameMove_reverse (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (f : Γ ⊢[PRAAx] plane p e (a+one) A m b r B C D U)
    (corner : Γ ⊢[PRAAx] bound p (compress U B K m r b) r b (ZT.ofNat (a+(a+one))))
    (move : Γ ⊢[PRAAx] frameMove p a m b r K B C D U R z) :
    let P := pw p (a+one)
    let K' := destination p a m b r K B U z
    let S := sub p b r zero R
    let y := sub P b r zero z
    Γ ⊢[PRAAx] frameMove p a m b r K' B C D U S y ⋏ sub p b r zero S ≐ R ⋏ sub P b r zero y ≐ z := by
  have h := frameMove_action hp ik f corner move
  have big := le_trans hp.andE₁ (le_base_pw (le_add_left one a))
  have eq := (pw_add (Γ := Γ) p a one).eqTrans (congrMul (.eqRefl _) (pw_one p))
  have rev := shearMove_reverse big hp.andE₁ eq move
  refine .andI ?_ rev.andE₂
  dsimp only [frameMove]
  ipra_rw [h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂.andE₁] using [subst_shearMove]
  exact rev.andE₁

#print axioms frameMove_action
#print axioms frameMove_reverse

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
