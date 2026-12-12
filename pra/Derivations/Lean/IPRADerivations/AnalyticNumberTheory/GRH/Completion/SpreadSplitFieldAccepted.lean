import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitConjugate

/-! Read the first root of an accepted word. It gives both an
intrinsic certificate of primitivity and the exact descended
coefficient word used to realize that unit exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive

open_ipra exports
open WordField (evaluation valid generator subst_valid subst_generator)
open Totient (totBody inst2_tot phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H g w : PTm n}

def accepted (p d H g w : PTm n) :=
  lt w (pw p d) ⋏ neg (inst2 (rootTest evaluation) w (pairT (WordField.size p d) (WordField.args p d H g)) ≐ zero)
def tag (p d H g w : PTm n) :=
  root evaluation (WordField.size p d) w (WordField.args p d H g)

ipra_subst accepted [WordField.subst_args,WordField.subst_size]
ipra_subst tag [subst_root,WordField.subst_args,WordField.subst_size]

theorem accepted_root (h : Γ ⊢[PRAAx] accepted p d H g w) :
    let a := tag p d H g w
    let m := WordField.size p d
    Γ ⊢[PRAAx] lt a m ⋏ gcd a m ≐ one ⋏ WordField.atPower p d H g w a ≐ zero := by
  ipra_obtain ⟨ha,u,z⟩ := root_spec _ _ _ _ h.andE₂
  exact .andI ha (.andI (unit_of_bit _ _ u) ((WordField.evaluate _ _ _ _ _ _).eqSymm.eqTrans z))

theorem realizes_root (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hw : Γ ⊢[PRAAx] accepted p d H g w) :
    Γ ⊢[PRAAx] WordField.OrbitRead.realization p d H w (WordField.power p d H g (tag p d H g w)) := by
  ipra_obtain ⟨_,u,z⟩ := accepted_root hw
  exact .andI h (.andI hw.andE₁ (.andI (WordField.OrbitRead.unit_power h hg u) z))

theorem accepted_primitive (h : Γ ⊢[PRAAx] valid p d H) (hg : Γ ⊢[PRAAx] generator p d H g)
    (hw : Γ ⊢[PRAAx] accepted p d H g w) :
    Γ ⊢[PRAAx] WordField.OrbitRead.primitive p d w ⋏
      w ≐ WordField.Monic.encode p d H (WordField.power p d H g (tag p d H g w)) :=
  let a := realizes_root h hg hw
  .andI (WordField.OrbitRead.full a) (WordField.OrbitRead.canonical a)

#print axioms accepted_root
#print axioms accepted_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive
