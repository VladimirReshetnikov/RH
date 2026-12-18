import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularReindex
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalPermutationSum

/-! A pair of inverse multipliers permutes the actual survivor
indices. The programs may store the multiplier data with any
additional inputs needed by the averaging formulas. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def realizes (P : PTm 2) (p N s a b z : PTm n) :=
  Fm.all (inst2 P (var 0) (Syn.shift z) ≐
    transportIndex (Syn.shift p) (Syn.shift N) (Syn.shift s) (Syn.shift a) (Syn.shift b) (var 0))

ipra_subst realizes [Syn.subst_shift,Syn.shift_subst]

theorem run (P : PTm 2) (p N s a b z i : PTm n)
    (h : Γ ⊢[PRAAx] realizes P p N s a b z) :
    Γ ⊢[PRAAx] inst2 P i z ≐ transportIndex p N s a b i := by
  ipra_elim h at i using [realizes,subst_transportIndex]

theorem in_range (P : PTm 2) (p N s a b z : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (h : Γ ⊢[PRAAx] realizes P p N s a b z) :
    Γ ⊢[PRAAx] boundedRange P (survivors p N s) z := by
  unfold boundedRange
  ipra_enter [hi] with [f,ha,hb,h] using [subst_field,subst_belongs,subst_realizes,subst_survivors]
  exact lt_congr (run _ _ _ _ _ _ _ _ h).eqSymm (.eqRefl _) (transport_read _ _ _ _ _ _ f ha hb hi).andE₁

theorem returns (P Q : PTm 2) (p N s a b c d z : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (l : Γ ⊢[PRAAx] product p N s c a ≐ identity p N s)
    (r : Γ ⊢[PRAAx] product p N s b d ≐ identity p N s)
    (h : Γ ⊢[PRAAx] realizes P p N s a b z) (k : Γ ⊢[PRAAx] realizes Q p N s c d z) :
    Γ ⊢[PRAAx] inverseLaw P Q (survivors p N s) z := by
  unfold inverseLaw
  ipra_enter [hi] with [f,ha,hb,l,r,h,k] using
    [subst_field,subst_belongs,subst_realizes,subst_survivors,subst_product,subst_identity]
  exact (congrInst2 _ (run _ _ _ _ _ _ _ _ h) (.eqRefl _)).eqTrans
    ((run _ _ _ _ _ _ _ _ k).eqTrans (transport_cancel _ _ _ _ _ _ _ _ f ha hb l r hi))

theorem permutation_of_pair (P Q : PTm 2) (p N s a b c d z : PTm n) (f : Γ ⊢[PRAAx] field p N)
    (ha : Γ ⊢[PRAAx] belongs p N s a) (hb : Γ ⊢[PRAAx] belongs p N s b)
    (hc : Γ ⊢[PRAAx] belongs p N s c) (hd : Γ ⊢[PRAAx] belongs p N s d)
    (ca : Γ ⊢[PRAAx] product p N s c a ≐ identity p N s)
    (bd : Γ ⊢[PRAAx] product p N s b d ≐ identity p N s)
    (ac : Γ ⊢[PRAAx] product p N s a c ≐ identity p N s)
    (db : Γ ⊢[PRAAx] product p N s d b ≐ identity p N s)
    (h : Γ ⊢[PRAAx] realizes P p N s a b z) (k : Γ ⊢[PRAAx] realizes Q p N s c d z) :
    Γ ⊢[PRAAx] contract P Q (survivors p N s) z := by
  unfold contract
  ipra_split!
  · exact in_range _ _ _ _ _ _ _ f ha hb h
  · exact in_range _ _ _ _ _ _ _ f hc hd k
  · exact returns _ _ _ _ _ _ _ _ _ _ f ha hb ca bd h k
  · exact returns _ _ _ _ _ _ _ _ _ _ f hc hd ac db k h

#print axioms in_range
#print axioms returns
#print axioms permutation_of_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
