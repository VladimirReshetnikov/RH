import IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.SubstCommand

/-! # Summing a sequence with each valuation repeated M times

The entries need only agree as extended rational valuations. The
length and multiplicity may vanish and the terms may be infinite. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations

open_ipra
open private valShiftBody_eval from IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {x y K M i v : PTm n}

def valCopies (f : PTm 2) (x M i v : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    valEq (inst2 f (Syn.shift M * Syn.shift i + var 0) (Syn.shift x)) (Syn.shift v))
ipra_subst valCopies [subst_valEq,subst_inst2,Syn.subst_shift,Syn.shift_subst]

def valRepeated (f g : PTm 2) (x y K M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    valCopies f (Syn.shift x) (Syn.shift M) (var 0) (inst2 g (var 0) (Syn.shift y)))
ipra_subst valRepeated [subst_valCopies,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem valSum_copies (h : Γ ⊢[PRAAx] valCopies f x M i v) :
    Γ ⊢[PRAAx] valEq (valSum (valShiftBody f) M (pairT (M*i) x)) (valNatMul M v) := by
  refine valSum_const _ _ _ _ ?_
  ipra_enter [hj] with [h] using [subst_valCopies,subst_valEq,subst_inst2]
  ipra_scope j sh _
  refine valEq_trans (valEq_of_eq (valShiftBody_eval _ _ _ _)) ?_
  ipra_elim h at j with [hj] using [valCopies,subst_valEq,subst_inst2]

theorem valSum_repeated (h : Γ ⊢[PRAAx] valRepeated f g x y K M) :
    Γ ⊢[PRAAx] valEq (valSum f (M*K) x) (valNatMul M (valSum g K y)) := by
  ipra_induct_upto K using [subst_valEq,subst_valSum,subst_valNatMul]
  · ipra_rw [mul_zero,valSum_zero,valSum_zero] using [subst_valEq,subst_valSum,subst_valNatMul]
    refine valEq_symm (valEq_trans (valNatMul_valFin M zero (le_refl one)) ?_)
    exact valEq_valFin _ _ _ _ (le_refl _) (le_refl _) (by ipra_ring)
  · ipra_step [ih,hi] with [h] using [subst_valRepeated,subst_valEq,subst_valSum,subst_valNatMul]
    ipra_scope i sh Δ
    ipra_specialize h at i as q with [hi] using [valRepeated,subst_valCopies,subst_inst2]
    have e : Δ ⊢[PRAAx] sh M * succ i ≐ sh M * i + sh M := by ipra_ring
    ipra_rw [e,valSum_succ] using [subst_valEq,subst_valSum,subst_valNatMul]
    exact valEq_trans (valSum_shift_split _ _ _ _) (valEq_trans
      (valAdd_congr ih (valSum_copies q)) (valEq_symm (valNatMul_distrib_add _ _ _)))

#print axioms valSum_copies
#print axioms valSum_repeated

end LeanProofs.IPRA.Analysis.Polynomials.Valuations
