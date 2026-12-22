import IPRADerivations.Foundations.NaturalGram
import IPRADerivations.Foundations.FamilyComposition

/-! # Weighting a histogram

Summing a function against the multiplicities of a bounded family
equals summing the function over that family, including repetitions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open NaturalGram (dot terms_at sum_columns column_dot)
open FamilyComposition (mapFamily map_family_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def hits (g : PTm 2) : PTm 3 := eqb (inst2 g (var 1) (var 2)) (var 0)

def count (g : PTm 2) (J y u : PTm n) := inst2 (oB (hits g)) u (pairT J y)
ipra_subst count [subst_inst2]

theorem count_sum (g : PTm 2) (J y u : PTm n) :
    Γ ⊢[PRAAx] count g J y u ≐ ap2 (sumF (rowB (hits g))) J (pairT u y) :=
  oB_at _ _ _ _

private theorem hit_at (g : PTm 2) (u i y : PTm n) :
    Γ ⊢[PRAAx] inst3 (hits g) u i y ≐ eqb (inst2 g i y) u := by
  ipra_eval! [hits,subst_inst2,subst_eqb]

theorem indicator_at (g : PTm 2) (u i y : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (hits g)) i (pairT u y) ≐ eqb (inst2 g i y) u :=
  (Fubini.row_pt _ _ _ _).eqTrans (hit_at _ _ _ _)

theorem delta_at (f : PTm 2) (u i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (dB f) i (pairT u x) ≐ eqb u i * inst2 f i x := by
  rw [inst2_dB]
  ipra_rw [fst_pair,snd_pair] using [subst_inst2]

private theorem column (f g : PTm 2) (N i x y : PTm n)
    (hi : Γ ⊢[PRAAx] lt (inst2 g i y) N) :
    Γ ⊢[PRAAx] dot f (colB (hits g)) N x (pairT i y) ≐ inst2 f (inst2 g i y) x := by
  refine Prf.eqTrans ?_ (sum_delta f (x := x) hi)
  unfold dot
  apply sum_congr_bounded
  ipra_enter [_hu] using [subst_inst2]
  ipra_rw [terms_at,Fubini.col_pt,hit_at,delta_at,mul_comm]

theorem weighted_count (f g : PTm 2) (N J x y : PTm n)
    (fit : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift N))) :
    Γ ⊢[PRAAx] dot f (oB (hits g)) N x (pairT J y) ≐
      ap2 (sumF (mapFamily f g)) J (pairT x y) := by
  refine (sum_columns _ _ _ _ _ _).eqTrans (sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hi]
  exact (column_dot _ _ _ _ _ _).eqTrans
    ((column _ _ _ _ _ _ (fit.allOpen.wk.impE hi)).eqTrans (map_family_at _ _ _ _ _).eqSymm)

#print axioms count_sum
#print axioms indicator_at
#print axioms weighted_count

end LeanProofs.IPRA.Foundations.NaturalHistogram
