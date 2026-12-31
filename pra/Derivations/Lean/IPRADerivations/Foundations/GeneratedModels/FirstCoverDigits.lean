import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.ProdLemmas
import IPRADerivations.Foundations.GeneratedModels.FirstCoverReaders
import IPRADerivations.Foundations.GeneratedModels.FirstCoverSimultaneous
import IPRADerivations.Foundations.TerminalLiftTuple

/-! # Reading first-cover representatives from a mixed-radix tuple

Any in-range tuple gives a retained row at every stage before the end.
Completeness is needed only for lookup in the other direction, starting
from a raw row that can be arbitrarily far beyond the common cutoff. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftTuple (count digit subst_digit valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The existence of a tuple already implies positivity of each radix. -/
theorem digit_bound {r : PTm 2} {z p j m : PTm n}
    (hp : Γ ⊢[PRAAx] lt p (count r z m)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (digit r z p j) (inst2 r j z) :=
  valid r z p j (OrderTactics.one_le_of_mul_left
    (le_congr (.eqRefl one) (prod_factor_at r (x := z) hj) (le_trans (Common.one_le_succ p) hp)))

def digitRow (R : PTm 3) (tag : PTm 2) (b y : PTm 1) (z p j : PTm n) :=
  inst2 (representative R tag b y) (pairT j (digit (radix R tag b y) z p j)) z

ipra_subst digitRow [subst_inst2,subst_pairT,subst_digit]

variable {M : PRAModel} {x : M.V} {R : PTm 3} {tag : PTm 2}
variable {N b y z p j m a v : PTm 1}

theorem representative_spec (ha : lt a (inst2 (radix R tag b y) j z) ∈ theory M x) :
    let t := pairT (inst2 tag j z) (inst1 y z)
    let u := inst2 (representative R tag b y) (pairT j a) z
    lt u (inst1 b z) ∈ theory M x ∧ Matches M x R t u u ∧
      (inst2 (index R tag b y) (pairT j u) z ≐ a) ∈ theory M x := by
  intro t u
  rw [radix_at_input] at ha
  obtain ⟨hb,hit,_⟩ := entry_spec ha
  have eq : (u ≐ entry R (inst1 b z) t a) ∈ theory M x := by
    ipra_derive []
    exact representative_at_input R tag b y j a z
  refine ⟨ipra_fact [hb,eq] => lt_congr eq.eqSymm (.eqRefl _) hb,?_,?_⟩
  · unfold Matches at hit ⊢
    ipra_derive [eq,hit]
    exact (congrInst3 R eq eq (.eqRefl t)).eqTrans hit
  · ipra_derive [eq,back := code_entry ha]
    exact (congrInst2 (index R tag b y) (congrPairT (.eqRefl j) eq) (.eqRefl z)).eqTrans
      ((index_at_input R tag b y j _ z).eqTrans back)

theorem digit_spec_at_input (hp : lt p (count (radix R tag b y) z m) ∈ theory M x)
    (hj : lt j m ∈ theory M x) :
    let t := pairT (inst2 tag j z) (inst1 y z)
    let u := digitRow R tag b y z p j
    lt u (inst1 b z) ∈ theory M x ∧ Matches M x R t u u ∧
      (inst2 (index R tag b y) (pairT j u) z ≐ digit (radix R tag b y) z p j) ∈ theory M x :=
  representative_spec (ipra_fact [hp,hj] => digit_bound hp hj)

theorem digit_spec (hp : lt p (count (radix R tag b y) (var 0) m) ∈ theory M x)
    (hj : lt j m ∈ theory M x) :
    let t := pairT (inst2 tag j (var 0)) y
    let u := digitRow R tag b y (var 0) p j
    lt u b ∈ theory M x ∧ Matches M x R t u u ∧
      (inst2 (index R tag b y) (pairT j u) (var 0) ≐
        digit (radix R tag b y) (var 0) p j) ∈ theory M x := by
  simpa only [inst1_var] using digit_spec_at_input hp hj

theorem Simultaneous.index_spec (s : Simultaneous M x R N b y)
    (ht : lt (inst2 tag j (var 0)) N ∈ theory M x)
    (hv : Matches M x R (pairT (inst2 tag j (var 0)) y) v v) :
    let a := inst2 (index R tag b y) (pairT j v) (var 0)
    lt a (inst2 (radix R tag b y) j (var 0)) ∈ theory M x ∧
      Matches M x R (pairT (inst2 tag j (var 0)) y)
        (inst2 (representative R tag b y) (pairT j a) (var 0)) v := by
  intro a
  obtain ⟨bound,hit⟩ := (s _ ht).code_spec hv
  constructor
  · rw [radix_at]
    ipra_derive [bound]
    exact lt_congr (index_at R tag b y j v).eqSymm (.eqRefl _) bound
  · unfold Matches at hit ⊢
    ipra_derive [hit]
    exact (congrInst3 R ((congrInst2 (representative R tag b y)
      (congrPairT (.eqRefl j) (index_at R tag b y j v)) (.eqRefl (var 0))).eqTrans
      (representative_at R tag b y j _)) (.eqRefl v) (.eqRefl _)).eqTrans hit

/-- A raw row belongs to the class at stage j exactly when its binary
index agrees with the tuple's digit. -/
theorem Simultaneous.digit_iff (s : Simultaneous M x R N b y)
    (ht : lt (inst2 tag j (var 0)) N ∈ theory M x)
    (symm : SymmetricOnSelf M x R (pairT (inst2 tag j (var 0)) y))
    (hv : Matches M x R (pairT (inst2 tag j (var 0)) y) v v)
    (hp : lt p (count (radix R tag b y) (var 0) m) ∈ theory M x)
    (hj : lt j m ∈ theory M x) :
    Matches M x R (pairT (inst2 tag j (var 0)) y) (digitRow R tag b y (var 0) p j) v ↔
      (inst2 (index R tag b y) (pairT j v) (var 0) ≐
        digit (radix R tag b y) (var 0) p j) ∈ theory M x := by
  let a := digit (radix R tag b y) (var 0) p j
  have ha := ipra_fact [hp,hj] => digit_bound hp hj
  rw [radix_at] at ha
  have matchAt := (s _ ht).index_iff symm hv ha
  constructor
  · intro hit
    have rel : Matches M x R (pairT (inst2 tag j (var 0)) y)
        (entry R b (pairT (inst2 tag j (var 0)) y) a) v := by
      unfold Matches at hit ⊢
      ipra_derive [hit]
      exact (congrInst3 R (representative_at R tag b y j a).eqSymm
        (.eqRefl v) (.eqRefl _)).eqTrans hit
    exact ipra_fact [e := matchAt.mp rel] => (index_at R tag b y j v).eqTrans e.eqSymm
  intro eq
  have hit := matchAt.mpr (ipra_fact [eq] => eq.eqSymm.eqTrans (index_at R tag b y j v))
  unfold Matches at hit ⊢
  ipra_derive [hit]
  exact (congrInst3 R (representative_at R tag b y j a) (.eqRefl v) (.eqRefl _)).eqTrans hit

#print axioms digit_bound
#print axioms subst_digitRow
#print axioms representative_spec
#print axioms digit_spec_at_input
#print axioms digit_spec
#print axioms Simultaneous.index_spec
#print axioms Simultaneous.digit_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
