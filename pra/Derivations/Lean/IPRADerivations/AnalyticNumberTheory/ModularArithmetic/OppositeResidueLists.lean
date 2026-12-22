import IPRADerivations.Foundations.SequenceMembership
import IPRADerivations.Core.Gcd
import IPRADerivations.Core.LogicTactics

/-! # Opposite residues and the class of minus one

For a modulus at least three the classes of one and minus one
are disjoint. If all entries of a list lie in the latter class,
opposite labels cannot both be selected. Repeated entries are allowed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.OppositeResidueLists

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.SequenceMembership (selected count_zero)
open LeanProofs.IPRA.Signum (sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def minusList (q xs : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift xs)) ⟶
    dvd (Syn.shift q) (entry (Syn.shift xs) (var 0)+one))

ipra_subst minusList [Syn.subst_shift,Syn.shift_subst,subst_entry,subst_length,dvd,rem]

theorem selected_zero {q xs u : PTm n} (rows : Γ ⊢[PRAAx] minusList q xs)
    (absent : Γ ⊢[PRAAx] neg (dvd q (u+one))) :
    Γ ⊢[PRAAx] selected xs u ≐ zero := by
  refine (Common.congrSg (count_zero xs u ?_)).eqTrans sg_zero
  ipra_enter [hi,hit] with [absent] using [subst_entry,subst_length,dvd,rem]
  exact absent.impE (dvd_congr (congrAdd hit (.eqRefl one)) (rows.allOpen.wk2.impE hi))

theorem opposite_of_minus {q u v : PTm n} (opp : Γ ⊢[PRAAx] dvd q (u+v))
    (minus : Γ ⊢[PRAAx] dvd q (v+one)) : Γ ⊢[PRAAx] rem u q ≐ rem one q :=
  (rem_add_of_dvd u minus).eqSymm.eqTrans
    ((rem_of_eq (by ipra_ring : Γ ⊢[PRAAx] u+(v+one) ≐ one+(u+v))).eqTrans (rem_add_of_dvd one opp))

theorem not_both_one {q u v : PTm n} (hq : Γ ⊢[PRAAx] le (num 3) q)
    (opp : Γ ⊢[PRAAx] dvd q (u+v)) (pos : Γ ⊢[PRAAx] rem u q ≐ rem one q) :
    Γ ⊢[PRAAx] neg (rem v q ≐ rem one q) := by
  ipra_enter [other] with [hq,opp,pos]
  have twoDvd : _ ⊢[PRAAx] dvd q two :=
    (rem_of_eq (succ_eq_add_one one)).eqTrans ((Division.rem_add_congr_all pos other).eqSymm.eqTrans opp)
  exact le_lt_absurd _ (dvd_le_of_pos twoDvd (Common.succ_pos one)) hq

/-- One class mask vanishes, as does the opposite selection bit. -/
theorem opposite_labels {q xs u v : PTm n} (hq : Γ ⊢[PRAAx] le (num 3) q)
    (rows : Γ ⊢[PRAAx] minusList q xs) (opp : Γ ⊢[PRAAx] dvd q (u+v)) :
    Γ ⊢[PRAAx] ((eqb (rem u q) (rem one q) ≐ zero) ⋏ selected xs v ≐ zero) ⋎
      ((eqb (rem v q) (rem one q) ≐ zero) ⋏ selected xs u ≐ zero) := by
  ipra_cases (eq_or_ne (rem u q) (rem one q)) as [pos,other] with [hq,rows,opp]
  · have miss := not_both_one hq opp pos
    refine .orI₂ (.andI (eqb_of_ne miss) (selected_zero rows ?_))
    exact .impI (miss.wk.impE (opposite_of_minus (dvd_congr (add_comm _ _) opp.wk) Prf.hyp0))
  · exact .orI₁ (.andI (eqb_of_ne other)
      (selected_zero rows (.impI (other.wk.impE (opposite_of_minus opp.wk Prf.hyp0)))))

#print axioms selected_zero
#print axioms opposite_labels

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.OppositeResidueLists
