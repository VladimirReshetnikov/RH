import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartCount

/-! # Intertwining with a direct sum is blockwise commutation -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p d r B A l : PTm n}

def blockCommutes (p d r B A : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    commutes (Syn.shift p) (Syn.shift d) (Syn.shift B)
      (rowBlock (Syn.shift p) (Syn.shift d) (Syn.shift r) (Syn.shift d) (Syn.shift A) (var 0)))

ipra_subst blockCommutes [Syn.shift_subst,Syn.subst_shift,subst_commutes,subst_rowBlock]

theorem blockCommutes_at (h : Γ ⊢[PRAAx] blockCommutes p d r B A) (hl : Γ ⊢[PRAAx] lt l r) :
    Γ ⊢[PRAAx] commutes p d B (rowBlock p d r d A l) := by
  unfold blockCommutes at h
  ipra_elim h at l with [hl] using [subst_commutes,subst_rowBlock]

theorem blocks_of_intertwining (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] mul p (d*r) (d*r) d (copies p d r B) A ≐ mul p (d*r) d d A B) :
    Γ ⊢[PRAAx] blockCommutes p d r B A := by
  unfold blockCommutes
  ipra_enter [hl] with [hp,hd,h] using [subst_mul,subst_copies,subst_commutes,subst_rowBlock]
  exact (rowBlock_mul_right _ _ _ _ _ hp hl).eqSymm.eqTrans
    ((rowBlock_eq _ _ _ _ _ h.eqSymm).eqTrans (rowBlock_copies_mul _ _ _ hp hd hl))

theorem intertwining_of_blocks (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] blockCommutes p d r B A) :
    Γ ⊢[PRAAx] mul p (d*r) (d*r) d (copies p d r B) A ≐ mul p (d*r) d d A B := by
  refine ext_blocks hp hd (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agreeBlocks
  ipra_enter [hl] with [hp,hd,h] using [subst_mul,subst_copies,subst_blockCommutes,subst_rowBlock]
  exact (rowBlock_copies_mul _ _ _ hp hd hl).eqTrans
    ((blockCommutes_at h hl).eqSymm.eqTrans (rowBlock_mul_right _ _ _ _ _ hp hl).eqSymm)

theorem blocks_of_homTest (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] neg (inst2 homTest A (homData p (d*r) d (copies p d r B) B) ≐ zero)) :
    Γ ⊢[PRAAx] blockCommutes p d r B A :=
  blocks_of_intertwining hp hd (eq_of_eqb_ne (.impI (h.wk.impE ((homTest_at _ _ _ _ _ _).eqTrans .hyp0))))

theorem homTest_of_blocks (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] blockCommutes p d r B A) :
    Γ ⊢[PRAAx] neg (inst2 homTest A (homData p (d*r) d (copies p d r B) B) ≐ zero) := by
  have e := (homTest_at _ _ _ _ _ _).eqTrans (eqb_of_eq (intertwining_of_blocks hp hd h))
  exact .impI (one_ne_zero _ (e.wk.eqSymm.eqTrans .hyp0))

#print axioms blocks_of_homTest
#print axioms homTest_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
