import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitSupportPair

/-! Read one forced matrix entry from the actual acceptance bit.
Every conjugated dual matrix accepted at scalar d has the
specified multiple of B on the transpose of the support. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def changedDual (X : PTm 2) (p N s z d g : PTm n) :=
  let r := groupWord p N s g
  twoSided p N s (reciprocal p N s r) r (inst2 X (quo d (pred p)) z)

ipra_subst changedDual [quo,subst_ap2]

theorem accepted_cell (D : PTm 3) (E X : PTm 2) (p N s m z B d g t r c : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] lt t s)
    (hr : Γ ⊢[PRAAx] lt r N) (hc : Γ ⊢[PRAAx] lt c N)
    (back : Γ ⊢[PRAAx] returnsEntries D E N s m z)
    (low : Γ ⊢[PRAAx] lt (inst3 D c r (pairT t z)) m) :
    let w := payload p N s m B z
    (Γ ⊢[PRAAx] accepted (matrixCode D) (formCode D) X (pw p m) d g (data p N s w) ≐ one) →
    (Γ ⊢[PRAAx] cell p N (changedDual X p N s w d g) t r c ≐
      rem (cell p N B t r c * succ (rem d (pred p))) p) := by
  intro w h
  let i := testWord D p m z t r c
  let a := changedDual X p N s w d g
  have hi : Γ ⊢[PRAAx] lt i (pw p m) := unit_lt _ _ _ hp
  have e := agrees _ _ _ _ _ _ _ _ _ _ _ h hi
  have u := (form_code D p N s m B z i).eqTrans (test_pair D E p N s m z B t r c hp ht hr hc back low)
  refine (test_pair D E p N s m z a t r c hp ht hr hc back low).eqSymm.eqTrans ?_
  refine (pair_congr p N s (.eqRefl a) (matrix_code D p N s m B z i).eqSymm).eqTrans (e.eqSymm.eqTrans ?_)
  exact congrAp2 remF (congrMul u (.eqRefl _)) (.eqRefl _)

#print axioms accepted_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
