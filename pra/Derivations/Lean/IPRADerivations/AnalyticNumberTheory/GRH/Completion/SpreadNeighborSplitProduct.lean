import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborContract

/-! Evaluate a trace row on a vector W using its split coordinates.
If C₁ and C₂ agree with the two local images of W modulo D, the
Gram row pairs the first coordinate with C₂ and the second with C₁.
All comparisons range only over the finite places and rows. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitProduct

open_ipra
open SpreadNeighborIntegralBasis (Basis data subst_data)
open SpreadNeighborTraceTable (gram block block_at address subst_address)
open SpreadNeighborContract (inner subst_inner input subst_input applied applied_at contract_inner)
open SpreadNeighborLinear (contract)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborKernel (body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchesAt (Q W C : PTm 2) (i N D y x z l : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶
    rem (inner Q W (Syn.shift N) (pairT (var 0) (pairT (Syn.shift l) (Syn.shift y))) (Syn.shift x))
      (Syn.shift D) ≐ rem (inst2 C (var 0) (pairT (Syn.shift l) (Syn.shift z))) (Syn.shift D))

def matchesAll (Q W C : PTm 2) (i f N D y x z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift f) ⟶ matchesAt Q W C (Syn.shift i) (Syn.shift N)
    (Syn.shift D) (Syn.shift y) (Syn.shift x) (Syn.shift z) (var 0))

def side (A C : PTm 2) (i j y l z : PTm n) :=
  inner (transpose A) C (succ i) (pairT j (pairT l y)) (pairT l z)

def term (B : Basis) (U V : PTm 2) (i j y l z : PTm n) :=
  side B.first V i j y l z + side B.second U i j y l z

def body (B : Basis) (U V : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  term B U V (fstT (var 1)) (fstT x) (fstT (sndT x)) (var 0) (sndT (sndT x))

def cross (B : Basis) (U V : PTm 2) (i f j y z : PTm n) :=
  ap2 (sumF (body B U V)) f (pairT i (pairT j (pairT y z)))

ipra_subst matchesAt [Syn.subst_shift,Syn.shift_subst,subst_inner]
ipra_subst matchesAll [Syn.subst_shift,Syn.shift_subst,subst_matchesAt]
ipra_subst side [subst_inner]
ipra_subst term [subst_side]
ipra_subst cross

theorem body_value (B : Basis) (U V : PTm 2) (i j y l z : PTm n) :
    Γ ⊢[PRAAx] inst2 (body B U V) l (pairT i (pairT j (pairT y z))) ≐ term B U V i j y l z := by
  ipra_eval [body,subst_term]

theorem distribute (B : Basis) (W : PTm 2) (i j y l N x : PTm n) :
    let z := address i l j y
    Γ ⊢[PRAAx] inner (block B) W N (pairT l (pairT i (pairT j y))) x ≐
      inner (contract (transpose B.first) B.second) W N z x +
      inner (contract (transpose B.second) B.first) W N z x := by
  intro z
  unfold inner z
  ipra_sum_lin on N [ha] using [subst_address]
  ipra_rw [body_at,body_at,body_at,block_at]
  ipra_ring

variable {W U V : PTm 2} {B : Basis} {i f N D y l x z : PTm n}

theorem local_side (A Q : PTm 2) (j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] matchesAt Q W U i N D y x z l) :
    Γ ⊢[PRAAx] rem (inner (contract (transpose A) Q) W N (address i l j y) x) D ≐
      rem (side A U i j y l z) D := by
  refine (congrAp2 remF (contract_inner _ _ _ _ _ _ _ _) (.eqRefl D)).eqTrans ?_
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hD) ?_
  ipra_enter [ha] with [hD] using [subst_input]
  ipra_rw [body_at,body_at,applied_at]
  exact rem_mul_congr (Common.pos_of_one_le hD) (.eqRefl _) (h.allOpen.wk.impE ha)

theorem local_pair (j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] matchesAt B.first W U i N D y x z l)
    (b : Γ ⊢[PRAAx] matchesAt B.second W V i N D y x z l) :
    Γ ⊢[PRAAx] rem (inner (block B) W N (pairT l (pairT i (pairT j y))) x) D ≐
      rem (term B U V i j y l z) D :=
  (congrAp2 remF (distribute _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
    (rem_add_congr (Common.pos_of_one_le hD)
      (local_side B.first B.second j hD b) (local_side B.second B.first j hD a))

theorem evaluate (j : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (a : Γ ⊢[PRAAx] matchesAll B.first W U i f N D y x z)
    (b : Γ ⊢[PRAAx] matchesAll B.second W V i f N D y x z) :
    Γ ⊢[PRAAx] rem (inner (gram B) W N (data i f j y) x) D ≐
      rem (cross B U V i f j y z) D := by
  refine (congrAp2 remF (contract_inner _ _ _ _ _ _ _ _) (.eqRefl D)).eqTrans ?_
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hD) ?_
  ipra_enter [hl] with [hD] using [subst_input]
  ipra_rw [body_at,applied_at,body_value]
  have u : inst2 (one : PTm 2) (var 0 : PTm (n+1)) zero = one := by simp [inst2,one]
  rw [u]
  ipra_rw [one_mul]
  exact local_pair (B := B) _ hD (a.allOpen.wk.impE hl) (b.allOpen.wk.impE hl)

#print axioms evaluate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitProduct
