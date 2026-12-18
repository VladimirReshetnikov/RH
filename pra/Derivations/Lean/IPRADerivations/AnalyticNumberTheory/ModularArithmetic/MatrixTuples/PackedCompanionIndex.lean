import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCornerReflection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowWords

/-! # Indexing companion matrices with a fixed constant coefficient -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (fst_lt pair_eta)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B : PTm n}

def companionIndex (p N A : PTm n) := quo (row p N N A (pred N)) p

ipra_subst companionIndex [subst_row]

theorem companionIndex_lt (A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (companionIndex p N A) (pw p (pred N)) := by
  have e := (congrAp2 powF (Common.pos_of_one_le hn) (.eqRefl p)).eqTrans (pw_succ _ _)
  exact fst_lt (Common.pos_of_one_le hp) (lt_congr (.eqRefl _) e (row_lt _ _ _ _ hp))

theorem last_row_parts (A : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] row p N N A (pred N) ≐ companionIndex p N A*p+corner p N A := by
  refine (pair_eta (Common.pos_of_one_le hp) _).eqTrans (congrAdd (.eqRefl _) ?_)
  refine Prf.eqTrans ?_ (row_digit _ hp (Common.pred_lt (Common.pos_of_one_le hn)) hn)
  exact congrAp2 remF ((Division.quo_eq_mul (.eqRefl (succ zero)) (IPRA.one_mul _).eqSymm).eqSymm.eqTrans
    (congrAp2 quoF (.eqRefl _) (pw_zero _).eqSymm)) (.eqRefl _)

theorem companion_ext (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hb : Γ ⊢[PRAAx] lt B (size p N N))
    (a : Γ ⊢[PRAAx] companion p N A) (b : Γ ⊢[PRAAx] companion p N B)
    (f : Γ ⊢[PRAAx] coefficient p N A ≐ coefficient p N B)
    (g : Γ ⊢[PRAAx] companionIndex p N A ≐ companionIndex p N B) :
    Γ ⊢[PRAAx] A ≐ B := by
  have u := le_trans Common.one_le_two hp
  have r := companion_head hp ha hb a b
  have e := (last_row_parts _ u hn).eqTrans
    ((congrAdd (congrMul g (.eqRefl p)) (corner_of_coefficient_eq u f)).eqTrans
      (last_row_parts _ u hn).eqSymm)
  refine ext_rows u ha hb ?_
  unfold agreeRows
  ipra_enter [hi] with [hn,r,e] using [subst_row,subst_sameHead]
  ipra_cases (lt_or_eq_of_le hi) as [s,last] with [hn,r,e]
  · exact sameHead_at r s
  ipra_rw [succ_inj (last.eqTrans (Common.pos_of_one_le hn))] using [subst_row]
  exact e

#print axioms companionIndex_lt
#print axioms companion_ext

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
