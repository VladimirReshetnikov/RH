import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearHomogeneousSeries

/-! A finite power series determines each of its coefficients up to
canonical recoding. It suffices to specialize at the ordinary finite grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianTranslatedNonconstant (recode recode_congr)
open GaussianRationalGridCoefficientEquality (gridEqual coefficient_recode_equal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def seriesAgree (f g : PTm 2) (M x y : PTm n) := Fm.all
  (seriesValue f (Syn.shift M) (Syn.shift x) (var 0) ≐
   seriesValue g (Syn.shift M) (Syn.shift y) (var 0))
ipra_subst seriesAgree [subst_seriesValue,Syn.subst_shift,Syn.shift_subst]

theorem series_agree_at (f g : PTm 2) (M x y z : PTm n) (h : Γ ⊢[PRAAx] seriesAgree f g M x y) :
    Γ ⊢[PRAAx] seriesValue f M x z ≐ seriesValue g M y z := by
  ipra_simpa_inst [Fm.subst_eq,subst_seriesValue] using h.allE z

theorem series_unique (f g : PTm 2) (M x y i : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (h : Γ ⊢[PRAAx] seriesAgree f g M x y) :
    Γ ⊢[PRAAx] recode (inst2 f i x) ≐ recode (inst2 g i y) := by
  let D := pred M
  have hm : Γ ⊢[PRAAx] M ≐ succ D :=
    RationalIntegerNormalization.positive_form (le_trans (Common.one_le_succ i) hi)
  have hid := Order.le_of_lt_succ (lt_congr (.eqRefl _) hm hi)
  have h' := h
  ipra_rw [hm] at h' using [subst_seriesAgree]
  have grid : Γ ⊢[PRAAx] gridEqual (seriesBuffer f D x) (seriesBuffer g D y) D := by
    ipra_enter [_hj] with [h'] using [subst_seriesBuffer,subst_seriesAgree]
    exact (series_buffer_value _ _ _ _).eqTrans
      ((series_agree_at _ _ _ _ _ _ h').eqTrans (series_buffer_value _ _ _ _).eqSymm)
  refine (recode_congr (series_buffer_read _ _ _ _ hid).eqSymm).eqTrans ?_
  refine Prf.eqTrans ?_ (recode_congr (series_buffer_read _ _ _ _ hid))
  exact coefficient_recode_equal _ _ _ _ (series_buffer_length _ _ _) (series_buffer_length _ _ _)
    grid (Common.monus_le_self D i)

#print axioms series_agree_at
#print axioms series_unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
