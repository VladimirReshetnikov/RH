import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernel
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms

/-! # Comparing masked rational sums by a common set of tags

For each tag, either both lists discard its entire fiber, or both
retain the whole fiber and the unmasked weights there have equal
sums. Fiber sizes, signed weights and list lengths may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalFiberSum

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open GaussianRationalFubini (row_body_at row_entry)
open RationalArithmetic (select select_zero select_one subst_select)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalKernel (sum_eq)
open RationalSumZero (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {t u A B V W : PTm 2} {N M K x y k : PTm n}

def maskWeights (A V : PTm 2) : PTm 2 := select A scalarZero V

theorem maskWeights_at (A V : PTm 2) (i x : PTm n) :
    inst2 (maskWeights A V) i x = select (inst2 A i x) scalarZero (inst2 V i x) := by
  simp only [maskWeights,inst2,subst_select,subst_scalarZero]

def fiberMask (t A : PTm 2) (N x k b : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ (inst2 t (var 0) (Syn.shift x) ≐ Syn.shift k) ⟶
    inst2 A (var 0) (Syn.shift x) ≐ Syn.shift b)

ipra_subst fiberMask [Syn.subst_shift,Syn.shift_subst,subst_inst2]

theorem masked_group_zero (V : PTm 2) (h : Γ ⊢[PRAAx] fiberMask t A N x k zero) :
    Γ ⊢[PRAAx] inst2 (grouped t (maskWeights A V)) k (pairT N x) ≐ scalarZero := by
  refine (grouped_at _ _ _ _ _).eqTrans (sum_of_zero _ _ _ ?_)
  ipra_enter [hi] using [subst_inst2,subst_pairT,subst_scalarZero]
  ipra_scope i _ _ shifting [k,x]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ?_
  have off := h.allOpen.wk.impE hi
  rw [show Syn.shift (zero : PTm n) = zero by simp [Syn.shift]] at off
  ipra_cases (eq_or_ne k' (inst2 t i x')) as [hit,miss] with [off]
  · rw [send_at,maskWeights_at]
    exact (select_one _ scalarZero _ (eqb_of_eq hit.eqSymm)).eqTrans
      (select_zero _ scalarZero _ (off.impE hit.eqSymm))
  exact send_miss _ miss

theorem masked_group_one (V : PTm 2) (h : Γ ⊢[PRAAx] fiberMask t A N x k one) :
    Γ ⊢[PRAAx] inst2 (grouped t (maskWeights A V)) k (pairT N x) ≐
      inst2 (grouped t V) k (pairT N x) := by
  refine (grouped_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (grouped_at _ _ _ _ _).eqSymm)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_inst2,subst_pairT]
  ipra_scope i _ _ shifting [k,x]
  rw [← row_body_at,← row_body_at]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  have on := h.allOpen.wk.impE hi
  rw [show Syn.shift (one : PTm n) = one by simp [Syn.shift]] at on
  ipra_cases (eq_or_ne k' (inst2 t i x')) as [hit,miss] with [on]
  · rw [send_at,send_at,maskWeights_at]
    have yes := eqb_of_eq hit.eqSymm
    exact ipra_chain [select_one _ scalarZero _ yes,select_one _ scalarZero _ (on.impE hit.eqSymm),
      ← select_one _ scalarZero _ yes]
  exact (send_miss _ miss).eqTrans (send_miss _ miss).eqSymm

def fullFiber (t A V u B W : PTm 2) (N x M y k : PTm n) :=
  fiberMask t A N x k one ⋏ fiberMask u B M y k one ⋏
    inst2 (grouped t V) k (pairT N x) ≐ inst2 (grouped u W) k (pairT M y)

def commonFiber (t A V u B W : PTm 2) (N x M y k : PTm n) :=
  (fiberMask t A N x k zero ⋏ fiberMask u B M y k zero) ⋎ fullFiber t A V u B W N x M y k

ipra_subst fullFiber [subst_fiberMask,subst_inst2,subst_pairT]
ipra_subst commonFiber [subst_fiberMask,subst_fullFiber]

theorem fullFiber.masked_eq (h : Γ ⊢[PRAAx] fullFiber t A V u B W N x M y k) :
    Γ ⊢[PRAAx] inst2 (grouped t (maskWeights A V)) k (pairT N x) ≐
      inst2 (grouped u (maskWeights B W)) k (pairT M y) :=
  ipra_chain [masked_group_one V h.andE₁,h.andE₂.andE₂,← masked_group_one W h.andE₂.andE₁]

theorem commonFiber.masked_eq (h : Γ ⊢[PRAAx] commonFiber t A V u B W N x M y k) :
    Γ ⊢[PRAAx] inst2 (grouped t (maskWeights A V)) k (pairT N x) ≐
      inst2 (grouped u (maskWeights B W)) k (pairT M y) := by
  ipra_cases h as [off,on]
  · exact (masked_group_zero V off.andE₁).eqTrans (masked_group_zero W off.andE₂).eqSymm
  exact fullFiber.masked_eq on

theorem masked_total_eq (left : Γ ⊢[PRAAx] covers t N K x)
    (right : Γ ⊢[PRAAx] covers u M K y)
    (fibers : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift K) ⟶
      commonFiber t A V u B W (Syn.shift N) (Syn.shift x) (Syn.shift M) (Syn.shift y) (var 0))) :
    Γ ⊢[PRAAx] sum (maskWeights A V) N x ≐ sum (maskWeights B W) M y := by
  refine (total _ left).eqSymm.eqTrans (Prf.eqTrans ?_ (total _ right))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_pairT,subst_inst2]
  exact commonFiber.masked_eq (fibers.allOpen.wk.impE hk)

/-- Check a retained fiber at the tag of each retained input.
An omitted input has mask zero. The second branch includes the
fact that the current input has mask one. -/
def selectedFibers (t A V u B W : PTm 2) (N x M y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    ((inst2 A (var 0) (Syn.shift x) ≐ zero) ⋎
      fullFiber t A V u B W (Syn.shift N) (Syn.shift x) (Syn.shift M) (Syn.shift y)
        (inst2 t (var 0) (Syn.shift x))))

ipra_subst selectedFibers [Syn.subst_shift,Syn.shift_subst,subst_fullFiber,subst_inst2]

private theorem off_of_disagreement (h : Γ ⊢[PRAAx] selectedFibers t A V u B W N x M y)
    (ne : Γ ⊢[PRAAx] neg (inst2 (grouped t (maskWeights A V)) k (pairT N x) ≐
      inst2 (grouped u (maskWeights B W)) k (pairT M y))) :
    Γ ⊢[PRAAx] fiberMask t A N x k zero := by
  unfold fiberMask
  ipra_enter [hi,hit] with [ne] using [neg,subst_inst2,subst_pairT]
  have test := h.allOpen.wk.wk.impE hi
  ipra_cases test as [off,full] with [ne,hit]
  · exact off
  apply Prf.botE _
  exact ne.impE (ipra_chain [congrInst2 _ hit.eqSymm (.eqRefl _),fullFiber.masked_eq full,
    congrInst2 _ hit (.eqRefl _)])

/-- If the masked sums on a fiber differed, neither list could
contain a retained input there. Both sums would then vanish. -/
theorem selectedFibers.masked_eq (k : PTm n)
    (l : Γ ⊢[PRAAx] selectedFibers t A V u B W N x M y)
    (r : Γ ⊢[PRAAx] selectedFibers u B W t A V M y N x) :
    Γ ⊢[PRAAx] inst2 (grouped t (maskWeights A V)) k (pairT N x) ≐
      inst2 (grouped u (maskWeights B W)) k (pairT M y) := by
  ipra_cases (eq_or_ne (inst2 (grouped t (maskWeights A V)) k (pairT N x))
    (inst2 (grouped u (maskWeights B W)) k (pairT M y))) as [eq,ne] with [l,r]
  · exact eq
  exact (masked_group_zero V (off_of_disagreement l ne)).eqTrans
    (masked_group_zero W (off_of_disagreement r (Order.ne_symm ne))).eqSymm

theorem masked_total_eq_of_selected (left : Γ ⊢[PRAAx] covers t N K x)
    (right : Γ ⊢[PRAAx] covers u M K y)
    (l : Γ ⊢[PRAAx] selectedFibers t A V u B W N x M y)
    (r : Γ ⊢[PRAAx] selectedFibers u B W t A V M y N x) :
    Γ ⊢[PRAAx] sum (maskWeights A V) N x ≐ sum (maskWeights B W) M y := by
  refine (total _ left).eqSymm.eqTrans (Prf.eqTrans ?_ (total _ right))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hk] with [l,r] using [subst_selectedFibers,subst_pairT,subst_inst2]
  exact selectedFibers.masked_eq _ l r

#print axioms masked_group_zero
#print axioms masked_group_one
#print axioms fullFiber.masked_eq
#print axioms commonFiber.masked_eq
#print axioms masked_total_eq
#print axioms selectedFibers.masked_eq
#print axioms masked_total_eq_of_selected

end LeanProofs.IPRA.Analysis.RationalFiberSum
