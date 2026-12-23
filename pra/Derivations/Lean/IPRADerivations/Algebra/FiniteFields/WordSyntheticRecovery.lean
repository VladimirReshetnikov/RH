import IPRADerivations.Algebra.FiniteFields.WordSyntheticQuotient
import IPRADerivations.Algebra.PolynomialWords.PolyMonomial

/-! # Recovery from a vanishing synthetic quotient

The quotient stores all nonempty proper Horner prefixes. If the final
value also vanishes, consecutive zero prefixes force every digit to
vanish, including the constant coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Algebra.FiniteFields.RootBound

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H x r u L k : PTm n}

private theorem prefix_zero (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d))
    (root : Γ ⊢[PRAAx] scan p d H x r u (succ L) (succ L) ≐ zero)
    (qz : Γ ⊢[PRAAx] quotient p d H x r u L ≐ zero) (hk : Γ ⊢[PRAAx] le k (succ L)) :
    Γ ⊢[PRAAx] scan p d H x r u (succ L) k ≐ zero := by
  ipra_cases (lt_or_eq_of_le hk) as [ltK,last] with [h,hr,small,root,qz]
  · ipra_cases (zero_or_succ k) as [z,s] with [h,hr,small,ltK,qz]
    · ipra_rw [z,start] using [subst_scan]
    · have prev := le_congr s (.eqRefl _) (Order.le_of_lt_succ ltK)
      have i := Common.monus_succ_lt L _ prev
      have read := quotient_at h hr small x u i
      ipra_rw [qz,coef_zero_word (pw_one_le (pos h) d),Common.monus_monus_of_le prev,← s]
        at read using [subst_coef,subst_scan]
      exact read.eqSymm
  · ipra_rw [last] using [subst_scan]
    exact root

theorem digit_zero (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d))
    (root : Γ ⊢[PRAAx] scan p d H x r u (succ L) (succ L) ≐ zero)
    (qz : Γ ⊢[PRAAx] quotient p d H x r u L ≐ zero) (hk : Γ ⊢[PRAAx] lt k (succ L)) :
    Γ ⊢[PRAAx] coef r u k ≐ zero := by
  have live := Order.le_of_lt_succ hk
  have fit : Γ ⊢[PRAAx] le (monus L k) L := Common.monus_le_self _ _
  have before := prefix_zero h hr small root qz (le_trans fit (le_succ_self _))
  have after := prefix_zero h hr small root qz (Order.succ_le_succ fit)
  have eq := (scan_next p d H x r u (succ L) (monus L k)).eqSymm.eqTrans after
  ipra_rw [before,comm h zero x,right_zero h x,succ_monus_succ,Common.monus_monus_of_le live]
    at eq using [subst_plus,subst_mul,subst_coef]
  exact (zero_plus h (lt_of_lt_of_le (coef_lt _ _ _ hr) small)).eqSymm.eqTrans eq

theorem recover_zero (h : Γ ⊢[PRAAx] valid p d H) (hr : Γ ⊢[PRAAx] le one r)
    (small : Γ ⊢[PRAAx] le r (pw p d)) (hu : Γ ⊢[PRAAx] lt u (pw r (succ L)))
    (root : Γ ⊢[PRAAx] scan p d H x r u (succ L) (succ L) ≐ zero)
    (qz : Γ ⊢[PRAAx] quotient p d H x r u L ≐ zero) :
    Γ ⊢[PRAAx] u ≐ zero := by
  have digits : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ L)) ⟶
      coef (Syn.shift r) (Syn.shift u) (var 0) ≐ coef (Syn.shift r) (Syn.shift zero) (var 0)) := by
    ipra_enter [i] with [h,hr,small,root,qz] using [subst_valid,subst_scan,subst_quotient,subst_coef,pw]
    exact (digit_zero h hr small root qz i).eqTrans (coef_zero_word hr _).eqSymm
  exact word_ext hr hu (zero_lt_pw hr _) (digits.allOpen.wk.impE Prf.hyp0)

#print axioms digit_zero
#print axioms recover_zero

end LeanProofs.IPRA.Algebra.FiniteFields.RootBound
