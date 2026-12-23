import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.EvenPowerSupportExchange

/-! # Decoding restricted row choices

A supported code is either absent or unchanged. The two orientations
are disjoint even if some payloads are zero. Positive payloads suffice
to cover all dyadically marked labels in the class of one. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Algebra.FiniteSeries (positiveGaps positive_gap_at)
open ClassOneMarks (coversMarks liveSite liveMask subst_liveSite)
open ReducedResidues (dyadicMarks subst_dyadicMarks dyadic_mark_bit dyadic_pair label
  forwardTable forward_label oppositeCodes opposite_first)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem supported_code_at (p q e D V s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] entry (supportTable p q e D (oriented p D V)) s ≐
      support p q e (label D s) * (entry (dyadicMarks p D) s * entry V s) :=
  (table_at _ _ _ _ _ s hs).eqTrans (congrMul (.eqRefl _) (oriented_at p D V s hs))

theorem supported_code_choice (p q e D V s : PTm n) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let M := supportTable p q e D (oriented p D V)
    Γ ⊢[PRAAx] entry M s ≐ zero ⋎ entry M s ≐ entry V s := by
  intro M
  have read := supported_code_at p q e D V s hs
  ipra_rcases support_bit p q e (label D s) as off | active with [read,hs]
  · exact .orI₁ (read.eqTrans (mul_eq_zero_of_left off))
  · have keep := read.eqTrans ((congrMul active (.eqRefl _)).eqTrans (one_mul _))
    ipra_rcases dyadic_mark_bit p D s hs as low | high with [keep]
    · exact .orI₁ (keep.eqTrans (mul_eq_zero_of_left low))
    · exact .orI₂ (keep.eqTrans ((congrMul high (.eqRefl _)).eqTrans (one_mul _)))

theorem supported_disjoint (p q e D V s k : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (small : Γ ⊢[PRAAx] neg (dvd (pw two k) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two k) D)
    (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let M := supportTable p q e D (oriented p D V)
    Γ ⊢[PRAAx] entry M s ≐ zero ⋎ entry (oppositeCodes p D M) s ≐ zero := by
  intro M
  let E := positiveGaps two (one : PTm n)
  let t := entry (entry (forwardTable p D E one) zero) s
  have z : Γ ⊢[PRAAx] lt zero one := le_refl _
  have ht : Γ ⊢[PRAAx] lt t (phi D) := (forward_label p D E one zero s hD cop z hs).andE₁
  have flip := dyadic_pair p D E one zero s k hD cop small large z hs (positive_gap_at _ _ _ z)
  have a := supported_code_at p q e D V s hs
  have b := (opposite_first p D M one s (le_refl _) hs).eqTrans (supported_code_at p q e D V t ht)
  ipra_rcases dyadic_mark_bit p D s hs as low | high with [flip,a,b]
  · exact .orI₁ (a.eqTrans (mul_eq_zero_of_right (mul_eq_zero_of_left low)))
  · have gone := add_left_cancel (flip.eqTrans (high.eqSymm.eqTrans (add_zero _).eqSymm))
    exact .orI₂ (b.eqTrans (mul_eq_zero_of_right (mul_eq_zero_of_left gone)))

theorem supported_covers_dyadic (p q e D V : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (positive : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (phi D)) ⟶
      neg (entry (Syn.shift V) (var 0) ≐ zero))) :
    Γ ⊢[PRAAx] coversMarks q D (supportTable p q e D (oriented p D V)) (dyadicMarks p D) := by
  refine support_covers _ _ _ _ _ _ he ?_
  unfold coversMarks
  ipra_enter [hs] using [subst_oriented,subst_liveSite,subst_dyadicMarks,subst_entry,phi,subst_ap2]
  ipra_scope s sh Δ shifting [p,D,V]
  have range : Δ ⊢[PRAAx] lt s (Syn.shift (phi D)) := by
    simpa only [Syn.shift,phi,subst_ap2] using hs
  have nz := positive.allOpen.wk.impE range
  have read := oriented_at p' D' V' s hs
  ipra_rcases dyadic_mark_bit p' D' s hs as low | high with [read,nz]
  · exact mul_eq_zero_of_right low
  · have code := read.eqTrans ((congrMul high (.eqRefl _)).eqTrans (one_mul _))
    unfold liveSite liveMask
    ipra_rw [code,eqb_of_ne nz,mul_zero,zero_mul]

#print axioms supported_code_at
#print axioms supported_code_choice
#print axioms supported_disjoint
#print axioms supported_covers_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.EvenPowerSupport
