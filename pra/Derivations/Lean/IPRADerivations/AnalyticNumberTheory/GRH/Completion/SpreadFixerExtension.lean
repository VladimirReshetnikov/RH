import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadResidueEstimate

/-! A vector stabilizer inside the selected fixer lies in a
refinement assigning one further place. Pointwise containment and
maximality alone give its required weighted mass bound. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension

open_ipra
open SpreadResidueOrbit (stabilizes subst_stabilizes fixed_at)
open SpreadResidueCount (restrict restrict_at)
open SpreadFixerChoice (mass choice extension)
open SpreadMinorBudget (scale allowance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def contains (f X : PTm 2) (G u v t : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    le (stabilizes X (var 0) (Syn.shift t)*inst2 f (var 0) (Syn.shift u))
      (inst2 f (var 0) (Syn.shift v)))

def child (f rank next X : PTm 2) (I G z i t : PTm n) :=
  let j := inst2 next t (pairT i z)
  lt j (succ I) ⋏ lt (inst2 rank i z) (inst2 rank j z) ⋏
    contains f X G (pairT i z) (pairT j z) t

def peak (w f rank : PTm 2) (I G b k y z : PTm n) :=
  choice w f rank I G (scale b k) y z

def cap (w f : PTm 2) (G b k y z i : PTm n) := allowance b k (mass w f G y z i)

ipra_subst contains [Syn.subst_shift,Syn.shift_subst]
ipra_subst child
ipra_subst peak
ipra_subst cap

theorem subset (w f X : PTm 2) (G y z i j t : PTm n)
    (h : Γ ⊢[PRAAx] contains f X G (pairT i z) (pairT j z) t) :
    Γ ⊢[PRAAx] le (SpreadResidueOrbit.mass (restrict w f) X G (pairT y (pairT i z)) t)
      (mass w f G y z j) := by
  unfold SpreadResidueOrbit.mass mass SpreadResidueCount.total
  ipra_sum_lin on G [hs]
  ipra_rw [fixed_at (restrict w f) X _ _ _,restrict_at w f _ _ _,restrict_at w f _ _ _]
    using [subst_stabilizes]
  have e := h.allOpen.wk.impE hs
  simp only [Syn.shift, subst_pairT] at e
  exact le_congr (mul_assoc _ _ _) (.eqRefl _) (mul_le_mul_right _ e)

theorem pay (w f rank next X : PTm 2) (I G b k y z i t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (hi : Γ ⊢[PRAAx] i ≐ peak w f rank I G b k y z)
    (h : Γ ⊢[PRAAx] child f rank next X I G z i t) :
    Γ ⊢[PRAAx] le (SpreadResidueOrbit.mass (restrict w f) X G (pairT y (pairT i z)) t)
      (cap w f G b k y z i) := by
  ipra_rw [hi] at h using [subst_child,subst_peak]
  ipra_rw [hi] using [subst_cap,SpreadResidueOrbit.subst_mass,subst_peak]
  exact ((extension w f rank I G b k y z _ _ hb h.andE₁).impE h.andE₂.andE₁).impE
    (subset w f X _ _ _ _ _ _ h.andE₂.andE₂)

#print axioms pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadFixerExtension
