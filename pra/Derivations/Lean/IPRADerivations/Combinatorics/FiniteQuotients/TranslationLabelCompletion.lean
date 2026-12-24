import IPRADerivations.Combinatorics.FiniteQuotients.TranslationLabelSurjection

/-! # A cyclic completion law for quotient labels

Suppose the table induces an operation g on labels with g(g(i,j),i) = j.
This recovers the input of each row from its output. Moreover any row
labeled g(i,j) sends the whole fiber of i to that of j. For example,
in an abelian group one can use g(i,j) = −i−j. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Combinatorics.TranslationLabels

open_ipra
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto subst_boundedInto bounded_into_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} (T : PTm 3) (f : PTm 2) (g : PTm 3)
variable {N R x y a i j k : PTm n}

def hasLabel (N y i : PTm n) :=
  Fm.ex (lt (var 0) (Syn.shift N) ⋏ inst2 f (var 0) (Syn.shift y) ≐ Syn.shift i)

def onto (N R y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ hasLabel f (Syn.shift N) (Syn.shift y) (var 0))

def completionRow (R y i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶
    let z := inst3 g (Syn.shift i) (var 0) (Syn.shift y)
    lt z (Syn.shift R) ⋏ inst3 g z (Syn.shift i) (Syn.shift y) ≐ var 0)

def completion (R y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift R) ⟶ completionRow g (Syn.shift R) (Syn.shift y) (var 0))

def realizesRow (N x y a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    let z := inst3 T (Syn.shift a) (var 0) (Syn.shift x)
    lt z (Syn.shift N) ⋏ inst2 f z (Syn.shift y) ≐
      inst3 g (inst2 f (Syn.shift a) (Syn.shift y)) (inst2 f (var 0) (Syn.shift y)) (Syn.shift y))

def realizes (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    realizesRow T f g (Syn.shift N) (Syn.shift x) (Syn.shift y) (var 0))

ipra_subst hasLabel [Fm.subst_ex,subst_inst2]
ipra_subst onto [subst_hasLabel]
ipra_subst completionRow [subst_inst3]
ipra_subst completion [subst_completionRow]
ipra_subst realizesRow [subst_inst2,subst_inst3]
ipra_subst realizes [subst_realizesRow]

theorem hasLabel_of_eq (ha : Γ ⊢[PRAAx] lt a N) (hit : Γ ⊢[PRAAx] inst2 f a y ≐ i) :
    Γ ⊢[PRAAx] hasLabel f N y i := by
  unfold hasLabel
  ipra_witness a using [subst_lt,subst_inst2]
  exact .andI ha hit

theorem onto_at (h : Γ ⊢[PRAAx] onto f N R y) (hi : Γ ⊢[PRAAx] lt i R) :
    Γ ⊢[PRAAx] Fm.ex (lt (var 0) (Syn.shift N) ⋏ inst2 f (var 0) (Syn.shift y) ≐ Syn.shift i) := by
  change Γ ⊢[PRAAx] hasLabel f N y i
  ipra_elim h at i with [hi] using [onto,subst_hasLabel]

theorem completion_at (h : Γ ⊢[PRAAx] completion g R y)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] lt (inst3 g i j y) R ⋏ inst3 g (inst3 g i j y) i y ≐ j := by
  ipra_elim h at i with [hi] using [completion,subst_completionRow]
    at j with [hj] using [completionRow,subst_inst3]

theorem realizes_at (h : Γ ⊢[PRAAx] realizes T f g N x y)
    (ha : Γ ⊢[PRAAx] lt a N) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] lt (inst3 T a k x) N ⋏ inst2 f (inst3 T a k x) y ≐
      inst3 g (inst2 f a y) (inst2 f k y) y := by
  ipra_elim h at a with [ha] using [realizes,subst_realizesRow]
    at k with [hk] using [realizesRow,subst_inst2,subst_inst3]

theorem completion_eqb (law : Γ ⊢[PRAAx] completion g R y) (ha : Γ ⊢[PRAAx] lt a R)
    (hi : Γ ⊢[PRAAx] lt i R) (hj : Γ ⊢[PRAAx] lt j R) :
    Γ ⊢[PRAAx] eqb (inst3 g a i y) (inst3 g a j y) ≐ eqb i j := by
  refine Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE ?_))) (.impI ?_)
  · exact congrInst3 g (.eqRefl _) Prf.hyp0 (.eqRefl _)
  · exact (completion_at g law ha hi).andE₂.wk.eqSymm.eqTrans
      ((congrInst3 g Prf.hyp0 (.eqRefl _) (.eqRefl _)).eqTrans (completion_at g law ha hj).andE₂.wk)

theorem compatible_of_completion (hf : Γ ⊢[PRAAx] boundedInto f N R y)
    (law : Γ ⊢[PRAAx] completion g R y) (h : Γ ⊢[PRAAx] realizes T f g N x y) :
    Γ ⊢[PRAAx] compatible T f N x y := by
  unfold compatible
  ipra_enter [ha] with [hf,law,h] using
    [subst_compatibleRow,subst_boundedInto,subst_completion,subst_realizes]
  refine .andI ?_ ?_
  · unfold rowBound
    ipra_enter [hk] with [h,ha] using [subst_realizes,subst_inst3]
    exact (realizes_at T f g h ha hk).andE₁
  · unfold preservesAt
    ipra_enter [hi,hj] with [hf,law,h,ha] using
      [subst_boundedInto,subst_completion,subst_realizes,subst_sameLabel,subst_inst3]
    refine (Common.congrEqb (realizes_at T f g h ha hi).andE₂
      (realizes_at T f g h ha hj).andE₂).eqTrans ?_
    exact completion_eqb g law (bounded_into_at f _ _ _ _ hf ha)
      (bounded_into_at f _ _ _ _ hf hi) (bounded_into_at f _ _ _ _ hf hj)

theorem transitive_of_completion (sur : Γ ⊢[PRAAx] onto f N R y)
    (law : Γ ⊢[PRAAx] completion g R y) (h : Γ ⊢[PRAAx] realizes T f g N x y) :
    Γ ⊢[PRAAx] transitive T f N R x y := by
  unfold transitive reachesAll
  ipra_enter [hi,hj] with [sur,law,h] using
    [subst_onto,subst_completion,subst_realizes,subst_reaches]
  have pair := completion_at g law hi hj
  ipra_obtain ⟨ha,pre⟩ := onto_at f sur pair.andE₁ with [h,back := pair.andE₂]
    using [subst_realizes,subst_reaches,subst_inst2,subst_inst3]
  unfold reaches
  ipra_witness (var 0) using [subst_lt,subst_sends]
  refine .andI ha ?_
  unfold sends
  ipra_enter [hk,hit] with [h,ha,pre,back] using [subst_realizes,subst_inst2,subst_inst3]
  exact (realizes_at T f g h ha hk).andE₂.eqTrans ((congrInst3 g pre hit (.eqRefl _)).eqTrans back)

theorem dvd_order_of_completion (hN : Γ ⊢[PRAAx] le one N)
    (hf : Γ ⊢[PRAAx] boundedInto f N R y) (sur : Γ ⊢[PRAAx] onto f N R y)
    (law : Γ ⊢[PRAAx] completion g R y) (h : Γ ⊢[PRAAx] realizes T f g N x y) :
    Γ ⊢[PRAAx] dvd R (order T N x) :=
  dvd_order T f hN hf (compatible_of_completion T f g hf law h)
    (transitive_of_completion T f g sur law h)

#print axioms hasLabel_of_eq
#print axioms onto_at
#print axioms completion_at
#print axioms realizes_at
#print axioms completion_eqb
#print axioms compatible_of_completion
#print axioms transitive_of_completion
#print axioms dvd_order_of_completion

end LeanProofs.IPRA.Combinatorics.TranslationLabels
