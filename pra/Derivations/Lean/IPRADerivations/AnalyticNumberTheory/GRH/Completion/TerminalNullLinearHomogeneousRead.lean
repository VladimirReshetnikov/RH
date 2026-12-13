import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousInterchange

/-! Two passes of univariate coefficient uniqueness recover each cell
of a rectangular power series, including noncanonical encodings. -/

set_option autoImplicit false
set_option maxHeartbeats 1090000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def iteratedAgree (f g : PTm 2) (A B x u z : PTm n) :=
  seriesAgree (axisBody f) (axisBody g) A (pairT B (pairT x z)) (pairT B (pairT u z))
ipra_subst iteratedAgree [subst_seriesAgree]

theorem axis_unique (f g : PTm 2) (A B x u z i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i A)
    (h : Γ ⊢[PRAAx] iteratedAgree f g A B x u z) :
    Γ ⊢[PRAAx] seriesValue f B (pairT i x) z ≐ seriesValue g B (pairT i u) z := by
  have result := series_unique _ _ _ _ _ _ hi h
  have hf := (recode_congr (axis_body_at (Γ := Γ) f B x z i)).eqTrans
    (recode_eq _ (GaussianRationalFiniteSum.sum_canonical _ _ _))
  have hg := (recode_congr (axis_body_at (Γ := Γ) g B u z i)).eqTrans
    (recode_eq _ (GaussianRationalFiniteSum.sum_canonical _ _ _))
  exact hf.eqSymm.eqTrans (result.eqTrans hg)

theorem iterated_unique (f g : PTm 2) (A B x u i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i A) (hj : Γ ⊢[PRAAx] lt j B)
    (h : Γ ⊢[PRAAx] Fm.all
      (iteratedAgree f g (Syn.shift A) (Syn.shift B) (Syn.shift x) (Syn.shift u) (var 0))) :
    Γ ⊢[PRAAx] recode (inst2 f j (pairT i x)) ≐ recode (inst2 g j (pairT i u)) := by
  refine series_unique _ _ _ _ _ _ hj ?_
  unfold seriesAgree
  ipra_enter [] with [hi] using [subst_pairT]
  exact axis_unique _ _ _ _ _ _ _ _ hi h.allOpen

#print axioms axis_unique
#print axioms iterated_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
