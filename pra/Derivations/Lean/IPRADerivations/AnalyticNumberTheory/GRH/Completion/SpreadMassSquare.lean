import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadMassNeighbors
import IPRADerivations.Core.BlockRepeat

/-!
# Replicated orbit count for the square shell

For the proposed neighbor construction, the marks in rank i+1 are
vectors of norm p². Give each rank-i class D copies, indexed by the
reverse label, where D is the degree budget of SpreadMassNeighbors.
The tag of a mark is class · D + label. In particular, the owner in
the transport test is required to recover the *original* ambient
class from the complement and the label together.

The hypotheses below do not assume an equality of class masses.
They require the transport data of SpreadMassOrbit.valid, the
weights of the replicated classes, and a lower bound on the number
of vectors of norm p² averaged with the ambient weights. It suffices
to have half the predicted lower density, allowing finite precision.
The construction of the labels, transports and square-shell lower
bound is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassSquare

open_ipra
open LeanProofs.IPRA.BlockRepeat (repeatOffsetBody repeatOffsetData repeat_offset_at sum_repeat_offset_le)
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadMassOrbit (Classes mass marked valid double_count)
open SpreadMassNeighbors (degree shellScale positive allowance)
open SpreadMassClocks (top bottom)
open FinalLevelPiBracket (numerator denominator precision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def copies (C : Classes) (base : PTm 2) (J D x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift J*Syn.shift D) ⟶
    (inst2 C.source (var 0) (Syn.shift x) ≐ inst2 base (quo (var 0) (Syn.shift D)) (Syn.shift y)))

def shell (C : Classes) (N x p D f i Z R a : PTm n) :=
  SpreadMassFormula.lower (two*mass (marked C) N x) (mass C.ambient N x*shellScale p i f)
    D f i Z R (numerator (precision a)) (denominator (precision a))

ipra_subst copies [Syn.subst_shift,Syn.shift_subst]

theorem repeated (C : Classes) (base : PTm 2) (J D x y : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] copies C base J D x y) :
    Γ ⊢[PRAAx] le (mass C.source (J*D) x) (D*mass base J y) := by
  have e : Γ ⊢[PRAAx] ap2 (sumF (repeatOffsetBody base)) (J*D) (repeatOffsetData D zero y) ≐
      mass C.source (J*D) x := by
    apply sum_congr_bounded
    ipra_enter [hi] using [BlockRepeat.subst_repeatOffsetData]
    refine (repeat_offset_at _ _ _ _ _).eqTrans ?_
    ipra_rw [zero_add]
    exact (h.allOpen.wk.impE hi).eqSymm
  exact le_congr e (.eqRefl _) (sum_repeat_offset_le base J D zero (J*D) y hd
    (le_congr (zero_add _).eqSymm (.eqRefl _) (le_refl _)))

theorem shell_upper (C : Classes) (base : PTm 2) (N J x y p i f : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one i)
    (room : Γ ⊢[PRAAx] le (succ (num 4*f)) p)
    (orbits : Γ ⊢[PRAAx] valid C N (J*degree p i f) x)
    (read : Γ ⊢[PRAAx] copies C base J (degree p i f) x y) :
    Γ ⊢[PRAAx] le (mass (marked C) N x) (two*shellScale p i f*mass base J y) :=
  le_trans (double_count _ _ _ _ orbits) (le_trans
    (repeated C base J _ x y (positive _ _ _) read)
    (mul_le_mul_right _ (allowance p i f hp hi room)))

theorem estimate (C : Classes) (base : PTm 2) (N J x y p D f i Z R W a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one i)
    (room : Γ ⊢[PRAAx] le (succ (num 4*f)) p)
    (hf : Γ ⊢[PRAAx] le one f) (hd : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] le one Z) (half : Γ ⊢[PRAAx] le R (two*Z))
    (orbits : Γ ⊢[PRAAx] valid C N (J*degree p i f) x)
    (read : Γ ⊢[PRAAx] copies C base J (degree p i f) x y)
    (density : Γ ⊢[PRAAx] shell C N x p D f i Z R a) :
    Γ ⊢[PRAAx] SpreadMassStep.bound (num 4*mass base J y) (mass C.ambient N x)
      (top D f W a) (bottom W a) (f*succ i) (pw (fact i) f) := by
  have e := shell_upper _ _ _ _ _ _ _ _ _ hp hi room orbits read
  have transfer : Γ ⊢[PRAAx] le (two*mass (marked C) N x) (num 4*mass base J y*shellScale p i f) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two e)
  have bound := SpreadMassFormula.cleared _ _ _ _ _ W _ _ _ _ _ hf hd hz half transfer density
  have pos : Γ ⊢[PRAAx] le one (shellScale p i f) := pw_one_le (le_trans Common.one_le_two hp) _
  apply Common.mul_cancel_le pos
  unfold top bottom
  exact le_congr (by ipra_ring) (by ipra_ring) bound

#print axioms estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassSquare
