import IPRADerivations.Analysis.Polynomials.Valuations.SymmetricLoss

/-!
# Restricting a sum bound to an initial segment

If each of n terms is at least b, and their sum is at most nb+d,
then the first k terms sum to at most kb+d for every k≤n.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations

open_ipra
open private valShiftBody_eval from IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {a b k m x : PTm n}

theorem valSum_lower (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (Syn.shift b) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] valLE (valNatMul m b) (valSum f m x) := by
  have c := valSum_const (Γ := Γ) (var 1) m b b (by
    ipra_enter [hi] using [subst_valEq,subst_inst2]
    exact valEq_refl _)
  exact valLE_trans c.andE₂ (valSum_mono (var 1) _ _ _ _ h)

private def boundedBelow (f : PTm 2) (m b x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ valLE (Syn.shift b) (inst2 f (var 0) (Syn.shift x)))
ipra_subst boundedBelow [subst_valLE,subst_inst2,Syn.subst_shift,Syn.shift_subst]

private theorem tail_at {i : PTm n} (hk : Γ ⊢[PRAAx] le k m)
    (h : Γ ⊢[PRAAx] boundedBelow f m b x) (hi : Γ ⊢[PRAAx] lt i (monus m k)) :
    Γ ⊢[PRAAx] valLE b (inst2 (valShiftBody f) i (pairT k x)) := by
  have e : Γ ⊢[PRAAx] lt (k+i) m := by ipra_le sl hi with natEq (eq_add_of_le hk)
  ipra_specialize h at (k+i) as z with [e] using [boundedBelow,subst_valLE,subst_inst2]
  ipra_rw [valShiftBody_eval] using [subst_valLE]
  exact z

private theorem tail_lower (hk : Γ ⊢[PRAAx] le k m)
    (h : Γ ⊢[PRAAx] boundedBelow f m b x) :
    Γ ⊢[PRAAx] valLE (valNatMul (monus m k) b)
      (valSum (valShiftBody f) (monus m k) (pairT k x)) := by
  refine valSum_lower ?_
  ipra_enter [hi] with [hk,h] using [subst_valLE,subst_inst2,subst_boundedBelow]
  exact tail_at hk h hi

theorem valSum_prefix_excess (hk : Γ ⊢[PRAAx] le k m) (hb : Γ ⊢[PRAAx] valIsFin b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      valLE (Syn.shift b) (inst2 f (var 0) (Syn.shift x))))
    (total : Γ ⊢[PRAAx] valLE (valSum f m x) (valAdd (valNatMul m b) a)) :
    Γ ⊢[PRAAx] valLE (valSum f k x) (valAdd (valNatMul k b) a) := by
  have r := tail_lower hk h
  refine valAdd_cancel_le_right (valNatMul_isFin (k := monus m k) hb)
    (valLE_trans (valAdd_mono (valLE_refl _) r) ?_)
  ipra_rw [eq_add_of_le hk] at total using [subst_valLE,subst_valAdd,subst_valSum,subst_valNatMul]
  exact valLE_trans (valSum_shift_split _ _ _ _).andE₂ (valLE_trans total
    (valLE_trans (valAdd_mono (valNatMul_add _ _ _).andE₁ (valLE_refl _))
      (SymmetricLoss.swap _ _ _).andE₁))

#print axioms valSum_lower
#print axioms valSum_prefix_excess

end LeanProofs.IPRA.Analysis.Polynomials.Valuations
