import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Products on the strict triangle of lift squares

The row with index i has m − (i + 1) entries. The multiplication,
congruence and nonvanishing rules below test only those entries. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalLiftChainExchange

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalPrimeValuation (nonzero subst_nonzero)
open private rowBody triBody inst2_rowBody inst2_triBody from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 3} {i m x : PTm n}

def triangleEq (f g : PTm 3) (m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (monus (Syn.shift m) (succ (var 0)))) ⟶
      rationalEq (inst3 f (var 1) (var 0) (Syn.shift (Syn.shift x)))
        (inst3 g (var 1) (var 0) (Syn.shift (Syn.shift x)))))

def triangleRegular (f : PTm 3) (m x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (monus (Syn.shift m) (succ (var 0)))) ⟶
      nonzero (inst3 f (var 1) (var 0) (Syn.shift (Syn.shift x)))))

theorem rowProd_mul (f g : PTm 3) (i m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (rowProd (multiply f g) i m x)
      (multiply (rowProd f i m x) (rowProd g i m x)) := by
  have e : rowBody (multiply f g) = mulBody (rowBody f) (rowBody g) := by
    simp only [rowBody,mulBody,inst3,subst_multiply]
  unfold rowProd
  rw [e]
  exact ratProd_mul (rowBody f) (rowBody g) m (pairT i x)

theorem triProd_mul (f g : PTm 3) (i m x : PTm n) :
    Γ ⊢[PRAAx] rationalEq (triProd (multiply f g) i m x)
      (multiply (triProd f i m x) (triProd g i m x)) := by
  refine rationalEq_trans (ratProd_congr_bounded _ (mulBody (triBody f) (triBody g)) m _
    (pairT i (pairT m x)) ?_) (ratProd_mul _ _ _ _)
  ipra_enter [_hi]
  simp only [triBody,inst2,subst_rowProd]
  exact rowProd_mul f g _ _ _

theorem rowProd_eq (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalEq (inst3 f (Syn.shift i) (var 0) (Syn.shift x))
      (inst3 g (Syn.shift i) (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalEq (rowProd f i m x) (rowProd g i m x) := by
  apply ratProd_congr_bounded
  ipra_enter [hj]
  exact rationalEq_trans (rationalEq_of_eq (inst2_rowBody f _ _ _))
    (rationalEq_trans (h.allOpen.wk.impE hj) (rationalEq_of_eq (inst2_rowBody g _ _ _).eqSymm))

private theorem triBody_at (f : PTm 3) (i m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (triBody f) i (pairT zero (pairT m x)) ≐ rowProd f i (monus m (succ i)) x :=
  (inst2_triBody f i zero m x).eqTrans (rowProd_congr f (zero_add i) (.eqRefl _) (.eqRefl _))

theorem triProd_eq (h : Γ ⊢[PRAAx] triangleEq f g m x) :
    Γ ⊢[PRAAx] rationalEq (triProd f zero m x) (triProd g zero m x) := by
  apply ratProd_congr_bounded
  ipra_enter [hi]
  exact rationalEq_trans (rationalEq_of_eq (triBody_at f _ _ _))
    (rationalEq_trans (rowProd_eq (h.allOpen.wk.impE hi))
      (rationalEq_of_eq (triBody_at g _ _ _).eqSymm))

theorem triProd_regular (h : Γ ⊢[PRAAx] triangleRegular f m x) :
    Γ ⊢[PRAAx] nonzero (triProd f zero m x) := by
  apply nonzero_ratProd
  ipra_enter [hi]
  ipra_rw [triBody_at f (var 0) (Syn.shift m) (Syn.shift x)] using [subst_nonzero]
  exact nonzero_rowProd f _ _ _ (h.allOpen.wk.impE hi)

#print axioms triProd_mul
#print axioms triProd_eq
#print axioms triProd_regular

end LeanProofs.IPRA.Analysis.RationalLiftChainExchange
