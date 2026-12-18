import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCopiesProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStack
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSums

/-! # Inclusions of summands in a direct sum of copies -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d k i j B : PTm n}

private def oneBlock : PTm 2 := eqb (var 0) (fstT (var 1)) * sndT (var 1)

def inclusion (p d k j : PTm n) := stack oneBlock p d k d (pairT j (unit p d))

ipra_subst inclusion [subst_stack,subst_unit]

theorem inclusion_lt (d k j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (inclusion p d k j) (size p (d*k) d) := stack_lt _ _ _ _ _ hp

private theorem oneBlock_at (p d i j : PTm n) :
    Γ ⊢[PRAAx] inst2 oneBlock i (pairT j (unit p d)) ≐ eqb i j * unit p d := by
  ipra_eval [oneBlock,subst_eqb]

theorem inclusion_same (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rowBlock p d k d (inclusion p d k j) j ≐ unit p d := by
  have a := (oneBlock_at (Γ := Γ) p d j j).eqTrans
    ((congrMul (eqb_of_eq (.eqRefl _)) (.eqRefl _)).eqTrans (one_mul _))
  exact (rowBlock_stack hp hd hj (lt_congr a.eqSymm (.eqRefl _) (unit_lt _ hp))).eqTrans a

theorem inclusion_other (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i k) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] rowBlock p d k d (inclusion p d k j) i ≐ zero := by
  have a := (oneBlock_at p d i j).eqTrans (mul_eq_zero_of_left (eqb_of_ne ne))
  exact (rowBlock_stack hp hd hi (lt_congr a.eqSymm (.eqRefl _) (zero_lt _ _ hp))).eqTrans a

private theorem inclusion_of_eq (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d)
    (hi : Γ ⊢[PRAAx] lt i k) (eq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] rowBlock p d k d (inclusion p d k j) i ≐ unit p d := by
  ipra_rw [eq.eqSymm] using [subst_rowBlock,subst_inclusion]
  exact inclusion_same hp hd hi

theorem copies_inclusion (j k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] lt B (size p d d)) :
    Γ ⊢[PRAAx] mul p (d*k) (d*k) d (copies p d k B) (inclusion p d k j) ≐
      mul p (d*k) d d (inclusion p d k j) B := by
  have h := le_trans Common.one_le_two hp
  refine ext_blocks h hd (mul_lt _ _ _ _ _ h) (mul_lt _ _ _ _ _ h) ?_
  unfold agreeBlocks
  ipra_enter [hi] with [hp,h,hd,hb] using [subst_rowBlock,subst_inclusion,subst_mul,subst_copies,subst_size]
  refine (rowBlock_copies_mul _ _ _ h hd hi).eqTrans
    (Prf.eqTrans ?_ (rowBlock_mul_right _ _ _ _ _ h hi).eqSymm)
  ipra_scope i sh Δ shifting [j]
  ipra_cases (eq_or_ne i j') as [eq,ne] with [hp,h,hd,hb,hi]
  · have e := inclusion_of_eq h hd hi eq
    exact (mul_eq _ _ _ _ (.eqRefl _) e).eqTrans ((mul_unit hp hb).eqTrans
      ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans (unit_mul hp hb)).eqSymm)
  have e := inclusion_other h hd hi ne
  exact (mul_eq _ _ _ _ (.eqRefl _) e).eqTrans ((mul_zero _ _ _ _ h).eqTrans
    ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ h)).eqSymm)

#print axioms inclusion_same
#print axioms inclusion_other
#print axioms copies_inclusion

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
