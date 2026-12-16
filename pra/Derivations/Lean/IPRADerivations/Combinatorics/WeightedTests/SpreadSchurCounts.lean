import IPRADerivations.Combinatorics.WeightedTests.SpreadWeightedFibers
import IPRADerivations.Foundations.SingleIndexSums
import IPRADerivations.Foundations.BoundedReflection

/-! # Weighted sums with distinct pairs of labels

For fixed labels a bounded search finds a nonzero summand if one
exists. Injectivity then identifies the entire sum with its value. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Foundations.BoundedReflection (ex_cases ex_elim ex_none)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {tag addr W K : PTm 2} {N z a x y D B i j t l : PTm n}

def distinctFrom (tag addr : PTm 2) (N z a i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 tag (Syn.shift i) (Syn.shift z) ≐ inst2 tag (var 0) (Syn.shift z) ⟶
    inst2 addr (Syn.shift i) (Syn.shift a) ≐ inst2 addr (var 0) (Syn.shift a) ⟶
    Syn.shift i ≐ var 0)

def distinct (tag addr : PTm 2) (N z a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    distinctFrom tag addr (Syn.shift N) (Syn.shift z) (Syn.shift a) (var 0))

def prices (addr W K : PTm 2) (N a x y D B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (Syn.shift D * inst2 W (var 0) (Syn.shift x))
      (Syn.shift B * inst2 K (inst2 addr (var 0) (Syn.shift a)) (Syn.shift y)))

ipra_subst distinctFrom [Syn.subst_shift,Syn.shift_subst]
ipra_subst distinct [Syn.subst_shift,Syn.shift_subst]
ipra_subst prices [Syn.subst_shift,Syn.shift_subst]

theorem distinct_at (inj : Γ ⊢[PRAAx] distinct tag addr N z a)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N)
    (ht : Γ ⊢[PRAAx] inst2 tag i z ≐ inst2 tag j z)
    (ha : Γ ⊢[PRAAx] inst2 addr i a ≐ inst2 addr j a) : Γ ⊢[PRAAx] i ≐ j := by
  have row : Γ ⊢[PRAAx] distinctFrom tag addr N z a i := by
    ipra_elim inj at i with [hi] using [distinct,subst_distinctFrom]
  ipra_elim row at j with [hj,ht,ha] using [distinctFrom,subst_inst2]

theorem price_at (cap : Γ ⊢[PRAAx] prices addr W K N a x y D B) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] le (D*inst2 W i x) (B*inst2 K (inst2 addr i a) y) := by
  ipra_elim cap at i with [hi] using [prices,subst_inst2]

private theorem coordinates
    (ne : Γ ⊢[PRAAx] neg (inst2 (cell addr (cell tag W)) i
      (pairT l (pairT a (pairT t (pairT z x)))) ≐ zero)) :
    Γ ⊢[PRAAx] inst2 tag i z ≐ t ⋏ inst2 addr i a ≐ l := by
  ipra_rw [cell_at,cell_at] at ne
  ipra_rcases eq_or_ne (inst2 addr i a) l as ha | ha with [ne]
  · ipra_rcases eq_or_ne (inst2 tag i z) t as ht | ht with [ne,ha]
    · exact .andI ht ha
    · apply Prf.botE
      refine ne.impE ?_
      ipra_rw [eqb_of_ne ht,zero_mul,mul_zero]
  · apply Prf.botE
    refine ne.impE ?_
    ipra_rw [eqb_of_ne ha,zero_mul]

private theorem isolate (W : PTm 2) (x t l : PTm n)
    (inj : Γ ⊢[PRAAx] distinct tag addr N z a) (hi : Γ ⊢[PRAAx] lt i N)
    (ht : Γ ⊢[PRAAx] inst2 tag i z ≐ t) (ha : Γ ⊢[PRAAx] inst2 addr i a ≐ l) :
    Γ ⊢[PRAAx] mass addr (cell tag W) N l a (pairT t (pairT z x)) ≐ inst2 W i x := by
  refine (sum_supported_at _ hi ?_).eqTrans ?_
  · ipra_enter [hj,ne] with [inj,hi,ht,ha] using [subst_distinct,subst_inst2]
    ipra_rcases eq_or_ne (inst2 (cell addr (cell tag W)) (var 0)
      (pairT (Syn.shift l) (pairT (Syn.shift a) (pairT (Syn.shift t)
        (pairT (Syn.shift z) (Syn.shift x)))))) zero as miss | hit
    · exact miss
    · have same := coordinates hit
      exact .botE _ (ne.wk.impE (distinct_at inj.wk hi.wk hj.wk
        (ht.wk.eqTrans same.andE₁.eqSymm) (ha.wk.eqTrans same.andE₂.eqSymm)))
  · ipra_rw [cell_at,cell_at,eqb_of_eq ha,eqb_of_eq ht,one_mul,one_mul]

theorem pair_bound (t l : PTm n) (inj : Γ ⊢[PRAAx] distinct tag addr N z a)
    (cap : Γ ⊢[PRAAx] prices addr W K N a x y D B) :
    Γ ⊢[PRAAx] le (D * mass addr (cell tag W) N l a (pairT t (pairT z x)))
      (B * inst2 K l y) := by
  let F := cell addr (cell tag W)
  let w := pairT l (pairT a (pairT t (pairT z x)))
  ipra_rcases ex_cases F N w as miss | hit with [inj,cap]
  · refine le_congr (congrMul (.eqRefl _) (sum_zero_of_bounded F w N ?_).eqSymm)
      (.eqRefl _) (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))
    ipra_enter [hi] with [miss]
    exact ex_none (f := F) miss hi
  · have found := ex_elim (f := F) hit
    have pos := coordinates found.andE₂
    exact le_congr (congrMul (.eqRefl _) (isolate W x t l inj found.andE₁ pos.andE₁ pos.andE₂).eqSymm)
      (congrMul (.eqRefl _) (congrInst2 K pos.andE₂ (.eqRefl _))) (price_at cap found.andE₁)

#print axioms distinct_at
#print axioms pair_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
