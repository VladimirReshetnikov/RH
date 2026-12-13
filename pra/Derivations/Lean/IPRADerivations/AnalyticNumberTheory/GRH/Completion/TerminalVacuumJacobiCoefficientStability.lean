import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.AlgebraTactics

/-! Finite stability of the one-variable coefficient recurrence.
A shared multiplier and a controlled first coefficient determine a
whole prefix, with a computable precision allowance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoefficientStability

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalDistanceOrder (distance_radius_mono_same distance_triangle_same distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def allowance (M B E i : PTm n) := pw (succ M) i*(B+two*E)

def row (f g m : PTm 2) (x M E D i : PTm n) : Fm PTm n :=
  let w := inst2 m i x
  bounded w M one ⋏
    distanceBounded (inst2 f (succ i) x) (qmul w (inst2 f i x)) E D ⋏
    distanceBounded (inst2 g (succ i) x) (qmul w (inst2 g i x)) E D

def recurrence (f g m : PTm 2) (x M E D K : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift K) ⟶ row f g m (Syn.shift x) (Syn.shift M) (Syn.shift E) (Syn.shift D) (var 0))

def comparison (f g : PTm 2) (x M B E D i : PTm n) : Fm PTm n :=
  distanceBounded (inst2 f i x) (inst2 g i x) (allowance M B E i) D

ipra_subst allowance [pw]
ipra_subst row
ipra_subst recurrence [Syn.subst_shift,Syn.shift_subst]
ipra_subst comparison

private theorem row_at (f g m : PTm 2) (x M E D K i : PTm n)
    (h : Γ ⊢[PRAAx] recurrence f g m x M E D K) (hi : Γ ⊢[PRAAx] lt i K) :
    Γ ⊢[PRAAx] row f g m x M E D i := by
  unfold recurrence at h
  ipra_specialize h at i as here with [hi] using [subst_row]
  exact here

private theorem pay_successor (M B E i : PTm n) :
    Γ ⊢[PRAAx] le ((E+M*allowance M B E i)+E) (allowance M B E (succ i)) := by
  let U := pw (succ M) i
  have power : Γ ⊢[PRAAx] le one U := pw_one_le (Common.one_le_succ _) _
  have expand : Γ ⊢[PRAAx] allowance M B E (succ i) ≐ (U*succ M)*(B+two*E) :=
    congrMul (pw_succ _ _) (.eqRefl _)
  refine le_congr (.eqRefl _) expand.eqSymm ?_
  change Γ ⊢[PRAAx] le ((E+M*(U*(B+two*E)))+E) ((U*succ M)*(B+two*E))
  ipra_le 2*𝔞 E*sl power+𝔞 U*𝔞 B

private theorem advance (f g m : PTm 2) (x M B E D i : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] row f g m x M E D i)
    (old : Γ ⊢[PRAAx] comparison f g x M B E D i) :
    Γ ⊢[PRAAx] comparison f g x M B E D (succ i) := by
  ipra_obtain ⟨hm,hf,hg⟩ := h
  have mid := distance_mul_left_one hD hm old
  have first := distance_triangle_same _ _ _ _ _ _ hD hf mid
  have last := distance_triangle_same _ _ _ _ _ _ hD first (distance_symmetric _ _ _ _ hD hg)
  exact distance_radius_mono_same hD (pay_successor M B E i) last

/-- Two finite Fourier coefficient sequences satisfying the same
approximate recurrence remain close through the requested last index. -/
theorem compare_prefix (f g m : PTm 2) (x M B E D K : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (initial : Γ ⊢[PRAAx] distanceBounded (inst2 f zero x) (inst2 g zero x) B D)
    (h : Γ ⊢[PRAAx] recurrence f g m x M E D K) :
    Γ ⊢[PRAAx] comparison f g x M B E D K := by
  ipra_induct_upto K (by simp [comparison,distanceBounded,bounded,RationalArgmin.rationalLE,le_QF])
    using [subst_comparison,subst_recurrence]
  · have fit : Γ ⊢[PRAAx] le B (allowance M B E zero) := by
      unfold allowance
      apply le_congr (.eqRefl _) ((congrMul (pw_zero (succ M)) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
      ipra_le!
    exact distance_radius_mono_same hD fit initial
  · let sh := fun (u : PTm n) => Syn.shift u
    let i : PTm (n+1) := var 0
    let before := comparison f g (sh x) (sh M) (sh B) (sh E) (sh D) i
    let Δ := lt i (sh K) :: before :: Γ.map Fm.shift
    have positive : Δ ⊢[PRAAx] le one (sh D) := (Order.shift_one_le hD).wk.wk
    have rows : Δ ⊢[PRAAx] recurrence f g m (sh x) (sh M) (sh E) (sh D) (sh K) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_recurrence] using h.shift.wk.wk (ψ := lt i (sh K))
    exact advance f g m (sh x) (sh M) (sh B) (sh E) (sh D) i positive
      (row_at f g m (sh x) (sh M) (sh E) (sh D) (sh K) i rows Prf.hyp0) Prf.hyp1

#print axioms compare_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCoefficientStability
