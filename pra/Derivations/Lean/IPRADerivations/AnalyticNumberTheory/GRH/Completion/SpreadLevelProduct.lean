import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadConjugateRestriction

/-! Index the product of the two residue groups by i B + j.
Zero represents the identity of each factor. A conjugation acts
componentwise, with a common list of conjugating elements. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelProduct

open_ipra
open SpreadRestriction (inclusion actionAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def first : PTm 2 := var 0*var 1+zero
def second : PTm 2 := zero*var 1+var 0
def high : PTm 2 := quo (var 0) (var 1)
def low : PTm 2 := rem (var 0) (var 1)

theorem first_at (i B : PTm n) : inst2 first i B = i*B+zero := by
  simp [first,inst2]
theorem second_at (j B : PTm n) : inst2 second j B = zero*B+j := by
  simp [second,inst2]

theorem high_at (i B : PTm n) : inst2 high i B = quo i B := by simp [high,inst2,quo]
theorem low_at (i B : PTm n) : inst2 low i B = rem i B := by simp [low,inst2,rem]

theorem first_inclusion (A B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] inclusion first high A (A*B) B := by
  unfold inclusion
  ipra_enter [hi] with [hb]
  simp only [first_at,high_at]
  exact .andI (Order.mul_add_lt_mul hi hb) (BlockSum.qr_block (Common.pos_of_one_le hb) hb).andE₁

theorem second_inclusion (A B : PTm n) (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] inclusion second low B (A*B) B := by
  unfold inclusion
  ipra_enter [hj] with [ha,hb]
  simp only [second_at,low_at]
  exact .andI (Order.mul_add_lt_mul ha hj) (BlockSum.qr_block (Common.pos_of_one_le hb) hj).andE₂

def data (B t u : PTm n) := pairT B (pairT t u)

def product (p q : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let w := fstT (sndT (var 1))
  let B := fstT w
  let t := fstT (sndT w)
  let u := sndT (sndT w)
  inst2 p (quo (var 0) B) (pairT a t)*B + inst2 q (rem (var 0) B) (pairT a u)

ipra_subst data

theorem product_at (p q : PTm 2) (B t u v a i j : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hj : Γ ⊢[PRAAx] lt j B) :
    Γ ⊢[PRAAx] inst2 (product p q) (i*B+j) (pairT a (pairT (data B t u) v)) ≐
      inst2 p i (pairT a t)*B+inst2 q j (pairT a u) := by
  have e := BlockSum.qr_block (i := i) (Common.pos_of_one_le hb) hj
  change Γ ⊢[PRAAx] Syn.subst ![i*B+j,pairT a (pairT (data B t u) v)] (product p q) ≐ _
  simp only [product,data,subst_inst2,subst_fstT,subst_sndT,subst_pairT,quo,rem,subst_ap2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul,PTm.subst_add]
  ipra_pair_simp using [subst_inst2]
  exact congrAdd (congrMul (congrInst2 p e.andE₁ (.eqRefl _)) (.eqRefl _))
    (congrInst2 q e.andE₂ (.eqRefl _))

#print axioms first_inclusion
#print axioms second_inclusion
#print axioms product_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLevelProduct
