import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumScale

/-! A common rational scalar can be applied after summing the natural inputs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_scaled_natural (f g : PTm 2) (x y N c : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ multiply (Syn.shift c) (natCode (inst2 g (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] RationalFiniteSum.sum f N x ≐ multiply c (natCode (ap2 (sumF g) N y)) := by
  refine (sum_scaled_target f g x y N zero zero zero zero c ?_).eqTrans
    (onTarget_hit _ _ _ _ _ (le_refl _) (.eqRefl _))
  ipra_enter [hi] using [subst_onTarget,subst_multiply,subst_natCode]
  exact (h.allOpen.wk.impE hi).eqTrans (onTarget_hit _ _ _ _ _ (le_refl _) (.eqRefl _)).eqSymm

#print axioms sum_scaled_natural

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
