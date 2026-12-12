import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldRoots

/-! A monic word evaluating to the orbit product has the
prescribed first root. The search for earlier unit roots can
be discharged using separation from all earlier powers. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels

open_ipra exports
open SpreadSingular (size subst_size opposite partition)
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (sel sel_spec sel_rank rank_lt_size eqK_ne eq_of_eqK)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (exB wit ex_intro ex_elim ex_none ex_cases inst2_sgB)
open Totient (phi totBody inst2_tot)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Primitive

theorem initial_root {p d H g w a : PTm n} (h : Γ ⊢[PRAAx] WordField.valid p d H)
    (hg : Γ ⊢[PRAAx] WordField.generator p d H g)
    (ha : Γ ⊢[PRAAx] lt a (WordField.size p d))
    (f : Γ ⊢[PRAAx] leader p (WordField.size p d) d a ≐ a)
    (hw : Γ ⊢[PRAAx] lt w (pw p d)) (ok : Γ ⊢[PRAAx] factors p d H g w a) :
    Γ ⊢[PRAAx] starts WordField.evaluation (pw p d) (WordField.size p d) (WordField.args p d H g) w a := by
  refine .andI hw (.andI ((factor_at ok (le_refl a)).eqTrans ?_) ?_)
  · have e := WordField.vanishes h (WordField.power_lt h g a) (pred d)
    ipra_rw [(Common.pos_of_one_le h.andE₂.andE₁).eqSymm] at e using [WordField.subst_product]
    exact e
  ipra_cases (ex_cases (rootBit WordField.evaluation) a
    (pairT (WordField.size p d) (pairT w (WordField.args p d H g)))) as [miss,hit] with [h,hg,ha,f,ok]
  · exact miss
  ipra_obtain ⟨hb,nz⟩ := ex_elim _ hit
  have e := factor_at ok (le_of_lt hb)
  have ne := (WordField.nonzero h (WordField.power_lt h _ _) d (avoids_earlier h hg ha f hb)).andE₂
  have t := eqb_of_ne (Prf.impI (ne.wk.impE (e.wk.eqSymm.eqTrans .hyp0)))
  exact .botE _ (nz.impE ((bit_at _ _ _ _ _).eqTrans
    ((congrMul (.eqRefl _) t).eqTrans (mul_zero _))))

#print axioms initial_root

end Primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels
