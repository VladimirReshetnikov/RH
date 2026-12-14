import IPRADerivations.Algebra.FiniteSeries.JetMapSums
import IPRADerivations.Algebra.FiniteSeries.ActionAdd
import IPRADerivations.Algebra.FiniteSeries.Extend
import IPRADerivations.Algebra.FiniteSeries.SumDelta

/-! # Project a sum supported at two consecutive indices

After mapping the summands, discard the zero tail and separate the
last surviving index. The remaining sum has a single nonzero slot.
Only its value needs to be fixed by addition of the zero table. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def mappedSummand (f g : PTm 2) : PTm 2 :=
  jetMap f (fstT (var 1)) (fstT (sndT (var 1))) (inst2 g (var 0) (sndT (sndT (var 1))))

private theorem mapped_summand_at (f g : PTm 2) (N x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mappedSummand f g) i (pairT N (pairT x y)) ≐
      jetMap f N x (inst2 g i y) := by
  ipra_eval [mappedSummand,subst_jetMap,subst_inst2]
  exact jet_map_congr f N x (congrInst2 g (.eqRefl i)
    (snd_pair N (pairT x y)).sndE)

variable [Coefficients]

theorem jet_map_sum_pair (f g : PTm 2) (Q D R S p I r s x N m y j A B : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (live : Γ ⊢[PRAAx] lt (succ j) m)
    (first : Γ ⊢[PRAAx] jetMap f N x (inst2 g j y) ≐ A)
    (second : Γ ⊢[PRAAx] jetMap f N x (inst2 g (succ j) y) ≐ B)
    (norm : Γ ⊢[PRAAx] jetAdd p I N (jetZero p I N) A ≐ A)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      neg (var 0 ≐ succ (Syn.shift j)) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 g (var 0) (Syn.shift y)) ≐
        jetZero (Syn.shift p) (Syn.shift I) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetMap f N x (jetSum g Q D N m y) ≐ jetAdd p I N A B := by
  let u := mappedSummand f g
  let z := pairT N (pairT x y)
  refine (jet_map_sum f g u Q D R S p I r s x N m y z hom ?_).eqTrans ?_
  · ipra_enter [_hi] using [z,subst_pairT,subst_jetMap,subst_inst2]
    exact (mapped_summand_at _ _ _ _ _ _).eqSymm
  refine (jet_sum_extend u p I N (succ (succ j)) m z hp live ?_).eqTrans ?_
  · ipra_enter [hi,late] using [z,subst_pairT,subst_inst2,subst_jetZero]
    have hit := off.allOpen.wk2.impE hi
    refine (mapped_summand_at _ _ _ _ _ _).eqTrans ?_
    exact (hit.impE (Order.ne_symm (Common.ne_of_lt (le_of_lt late)))).impE
      (Order.ne_symm (Common.ne_of_lt late))
  refine (jet_sum_succ u p I N (succ j) z).eqTrans (jet_add_congr _ _ _ ?_
    ((mapped_summand_at f g N x y (succ j)).eqTrans second))
  refine (jet_sum_delta u p I N (succ j) z j hp (le_refl _) ?_).eqTrans ?_
  · ipra_enter [hi,ne] with [live] using [z,subst_pairT,subst_inst2,subst_jetZero]
    have hit := off.allOpen.wk2.impE (lt_of_lt_of_le hi (le_of_lt live))
    exact (mapped_summand_at _ _ _ _ _ _).eqTrans
      ((hit.impE (Order.ne_symm ne)).impE (Common.ne_of_lt hi))
  exact (jet_add_congr _ _ _ (.eqRefl _) ((mapped_summand_at f g N x y j).eqTrans first)).eqTrans norm

theorem jet_map_sum_pair_act (f g : PTm 2) (Q D R S p I r s x N m y j C A B Z : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hom : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (live : Γ ⊢[PRAAx] lt (succ j) m)
    (first : Γ ⊢[PRAAx] jetMap f N x (inst2 g j y) ≐ jetAct p I r s N C A)
    (second : Γ ⊢[PRAAx] jetMap f N x (inst2 g (succ j) y) ≐ jetAct p I r s N B Z)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
      neg (var 0 ≐ succ (Syn.shift j)) ⟶
      jetMap f (Syn.shift N) (Syn.shift x) (inst2 g (var 0) (Syn.shift y)) ≐
        jetZero (Syn.shift p) (Syn.shift I) (Syn.shift N))) :
    Γ ⊢[PRAAx] jetMap f N x (jetSum g Q D N m y) ≐
      jetAdd p I N (jetAct p I r s N C A) (jetAct p I r s N B Z) :=
  jet_map_sum_pair f g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hom live first second
    (jet_zero_add_act _ _ _ _ _ _ _ hp) off

#print axioms jet_map_sum_pair
#print axioms jet_map_sum_pair_act

end LeanProofs.IPRA.Algebra.FiniteSeries
