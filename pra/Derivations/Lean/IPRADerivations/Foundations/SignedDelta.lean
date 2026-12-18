import IPRADerivations.Foundations.SignedIncidence
import IPRADerivations.Core.RewriteTactics

/-! # A single occupied entry in a signed incidence sum -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedIncidence

open_ipra exports
open NaturalGram (terms terms_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M i x y : PTm n} {g : PTm 2}

private theorem single (f : PTm 2) (hi : Γ ⊢[PRAAx] lt i M)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ eqb (Syn.shift i) (var 0))) :
    Γ ⊢[PRAAx] ap2 (sumF (terms f g)) M (pairT x y) ≐ inst2 f i x := by
  refine Prf.eqTrans ?_ (sum_delta f hi)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj]
  refine (terms_at _ _ _ _ _).eqTrans ((mul_comm _ _).eqTrans ?_)
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2]
  exact congrMul (h.allOpen.wk.impE hj) (.eqRefl _)

theorem sum_delta_weight (f : ZB) (hi : Γ ⊢[PRAAx] lt i M)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 g (var 0) (Syn.shift y) ≐ eqb (Syn.shift i) (var 0))) :
    Γ ⊢[PRAAx] ZT.eq ((weighted f g).sum M (pairT x y)) (f.val i x) := by
  apply ZT.derive
  simp only [weighted,ZB.toZ_sum,ZB.toZ_val]
  rw [natEq (single f.pos hi h),natEq (single f.neg hi h)]

#print axioms sum_delta_weight

end LeanProofs.IPRA.Foundations.SignedIncidence
