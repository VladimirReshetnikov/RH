import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidues
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.LogicTactics

/-! # Exponents indexed by reduced residues

The increasing list of unit labels and the selector on the totient
test return the same exponent. Apply any word program to this
exponent and an independent parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimitiveResidues

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_rank rank_lt_size sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (list_length list_lookup)
open LeanProofs.IPRA.Foundations.BoundedReflection (wit one_ne_zero)
open ReducedResidues (label count_exact)
open Totient (phi totBody inst2_tot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponent (m i : PTm n) := sel totBody i m m
ipra_subst exponent [sel,wit]

theorem unit_count (m : PTm n) : Γ ⊢[PRAAx] rank totBody m m ≐ phi m :=
  (list_length totBody m m).eqSymm.eqTrans (count_exact m)

theorem label_exponent (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi m)) :
    Γ ⊢[PRAAx] label m i ≐ exponent m i :=
  list_lookup totBody m m i (lt_congr (.eqRefl _) (unit_count m).eqSymm hi)

theorem unit_at (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi m)) :
    let a := exponent m i
    Γ ⊢[PRAAx] lt a m ⋏ gcd a m ≐ one ⋏ rank totBody a m ≐ i := by
  ipra_rcases sel_spec totBody (lt_congr (.eqRefl _) (unit_count m).eqSymm hi) as ⟨ha,b,r⟩
  rw [inst2_tot] at b
  exact .andI ha (.andI (Common.eq_of_eqb_ne b) r)

theorem unit_rank (m a : PTm n) (ha : Γ ⊢[PRAAx] lt a m) (u : Γ ⊢[PRAAx] gcd a m ≐ one) :
    let i := rank totBody a m
    Γ ⊢[PRAAx] lt i (phi m) ⋏ exponent m i ≐ a := by
  have ok : Γ ⊢[PRAAx] neg (inst2 totBody a m ≐ zero) := by
    rw [inst2_tot]
    exact .impI (one_ne_zero _ ((eqb_of_eq u.wk).eqSymm.eqTrans Prf.hyp0))
  exact .andI (lt_congr (.eqRefl _) (unit_count m) (rank_lt_size _ ha ok)) (sel_rank _ ha ok)

def words (F : PTm 2) : PTm 2 :=
  inst2 F (exponent (fstT (var 1)) (var 0)) (sndT (var 1))

def source (m x : PTm n) := pairT (phi m) (pairT m x)
ipra_subst source [phi]

theorem words_at (F : PTm 2) (m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (words F) i (pairT m x) ≐ inst2 F (exponent m i) x := by
  ipra_eval [words,subst_inst2,subst_exponent]
  refine congrInst2 F ?_ ?_
  · ipra_pair_simp using [subst_exponent]
  · ipra_pair_simp

#print axioms subst_exponent
#print axioms subst_source
#print axioms unit_count
#print axioms label_exponent
#print axioms unit_at
#print axioms unit_rank
#print axioms words_at

end LeanProofs.IPRA.AnalyticNumberTheory.PrimitiveResidues
