import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.Search
import IPRADerivations.Core.SubstCommand

/-! # Finding a translate of a residue by an even power

The support bit records whether x p^(2i) is congruent to one for
some i < e. The associated index gives the first such translate.
The test also works at modulus one. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def body : PTm 2 :=
  let x := fstT (var 1)
  let p := fstT (sndT (var 1))
  let q := sndT (sndT (var 1))
  monus one (eqb (rem (x*pw p (two*var 0)) q) (rem one q))

def index (p q e x : PTm n) := Search.mu body e (pairT x (pairT p q))
def support (p q e x : PTm n) := monus one (eqb (index p q e x) e)

ipra_subst index [Search.mu,subst_ap2,subst_pairT]
ipra_subst support [subst_index,subst_eqb]

private theorem at_index (p q x i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (pairT x (pairT p q)) ≐
      monus one (eqb (rem (x*pw p (two*i)) q) (rem one q)) := by
  simp only [body,inst2,rem,pw,two,one,subst_ap2,subst_fstT,subst_sndT,subst_eqb,
    PTm.subst_monus,PTm.subst_mul,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair x (pairT p q),snd_pair x (pairT p q),fst_pair p q,snd_pair p q]
    using [subst_fstT,subst_sndT,rem,pw,subst_eqb]

theorem support_bit (p q e x : PTm n) :
    Γ ⊢[PRAAx] (support p q e x ≐ zero) ⋎ (support p q e x ≐ one) := by
  ipra_cases (eq_or_ne (index p q e x) e) as [off,live]
  · exact .orI₁ (Common.eqb_compl_zero_of_eq off)
  · exact .orI₂ (Common.eqb_compl_one_of_ne live)

theorem support_of_hit (p q e x i : PTm n) (hi : Γ ⊢[PRAAx] lt i e)
    (hit : Γ ⊢[PRAAx] rem (x*pw p (two*i)) q ≐ rem one q) :
    Γ ⊢[PRAAx] support p q e x ≐ one := by
  have zeroAt := (at_index p q x i).eqTrans (Common.eqb_compl_zero_of_eq hit)
  exact Common.eqb_compl_one_of_ne (Common.ne_of_lt (Search.search_found zeroAt hi).andE₁)

theorem witness (p q e x : PTm n) (live : Γ ⊢[PRAAx] support p q e x ≐ one) :
    let i := index p q e x
    Γ ⊢[PRAAx] lt i e ⋏ rem (x*pw p (two*i)) q ≐ rem one q := by
  intro i
  have spec := Search.search_spec (Γ := Γ) (f := body) e zero (pairT x (pairT p q))
  have small : Γ ⊢[PRAAx] lt i e := by
    ipra_cases (lt_or_eq_of_le spec.andE₁) as [before,last] with [live]
    · exact before
    · exact succ_ne_zero' _ (live.eqSymm.eqTrans (Common.eqb_compl_zero_of_eq last))
  exact .andI small (Common.eq_of_eqb_compl_zero
    ((at_index p q x i).eqSymm.eqTrans (spec.andE₂.andE₁.impE small)))

private theorem first_translate (p x : PTm n) : Γ ⊢[PRAAx] x*pw p (two*zero) ≐ x :=
  (congrMul (.eqRefl _) ((congrAp2 powF (mul_zero two) (.eqRefl p)).eqTrans (pw_zero _))).eqTrans
    (Common.mul_one_right _)

theorem support_one (p q e x : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hx : Γ ⊢[PRAAx] rem x q ≐ rem one q) :
    Γ ⊢[PRAAx] support p q e x ≐ one :=
  support_of_hit p q e x zero he ((rem_of_eq (first_translate p x)).eqTrans hx)

theorem support_at_one (p q x : PTm n) :
    Γ ⊢[PRAAx] support p q one x ≐ eqb (rem x q) (rem one q) := by
  ipra_cases (eq_or_ne (rem x q) (rem one q)) as [yes,no]
  · exact (support_one p q one x (le_refl _) yes).eqTrans (eqb_of_eq yes).eqSymm
  ipra_cases (support_bit p q one x) as [off,live] with [no]
  · exact off.eqTrans (eqb_of_ne no).eqSymm
  · have hit := witness p q one x live
    have z := le_antisymm (Common.le_of_lt_succ hit.andE₁) (zero_le _)
    have val := (congrMul (.eqRefl x) (congrAp2 powF (congrMul (.eqRefl two) z)
      (.eqRefl p))).eqTrans (first_translate p x)
    exact .botE _ (no.impE ((rem_of_eq val.eqSymm).eqTrans hit.andE₂))

#print axioms subst_index
#print axioms subst_support
#print axioms support_bit
#print axioms support_of_hit
#print axioms witness
#print axioms support_one
#print axioms support_at_one

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
