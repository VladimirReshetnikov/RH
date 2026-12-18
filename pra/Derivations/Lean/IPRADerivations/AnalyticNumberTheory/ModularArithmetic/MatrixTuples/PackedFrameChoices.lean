import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesCount

/-! # The number of intertwiner choices outside a split companion frame -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_zero_word)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l k d T B M L R V z : PTm n} {S : PTm 2}

theorem unit_ne_zero (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] neg (unit p d ≐ zero) := by
  have e := (unit_at hp hd hd).eqTrans (eqb_of_eq (.eqRefl _))
  ipra_enter [a] with [e,hp]
  refine one_ne_zero _ (e.eqSymm.eqTrans ?_)
  ipra_rw [a] using [subst_entry]
  exact coef_zero_word (le_trans Common.one_le_two hp) _

theorem outside_of_splitter (L : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (tv : Γ ⊢[PRAAx] mul p t t d T V ≐ mul p t d d V B)
    (hm : Γ ⊢[PRAAx] mul p d t l R M ≐ zero)
    (hr : Γ ⊢[PRAAx] mul p d t d R V ≐ unit p d) :
    Γ ⊢[PRAAx] neg (inst2 outsideTest V (filterData p t d T B (residual p t l M L)) ≐ zero) := by
  refine outside_of tv ?_
  ipra_enter [h] with [hp,hd,hv,hm,hr]
  have a := le_trans Common.one_le_two hp
  refine (unit_ne_zero hp hd).impE (hr.eqSymm.eqTrans ?_)
  exact (mul_eq _ _ _ _ (.eqRefl _) (residual_factor hp hv h).eqSymm).eqTrans
    ((mul_assoc _ _ _ _ _ _ _ a).eqSymm.eqTrans
      ((mul_eq _ _ _ _ hm (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ a)))

theorem frame_choices (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] rowChart S p d B z) (hm : Γ ⊢[PRAAx] lt M (size p t (d*k)))
    (hl : Γ ⊢[PRAAx] mul p (d*k) t (d*k) L M ≐ unit p (d*k))
    (tm : Γ ⊢[PRAAx] mul p t t (d*k) T M ≐ mul p t (d*k) (d*k) M (copies p d k B)) :
    Γ ⊢[PRAAx] outsideCount p t d T B (residual p t (d*k) M L) ≐
      monus (homCount p t d T B) (pw (pw p d) k) :=
  (outside_count d B hp hm hl tm).eqTrans
    (congrMonus (.eqRefl _) (copies_count _ (le_trans Common.one_le_two hp) hd hc))

#print axioms outside_of_splitter
#print axioms frame_choices

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
