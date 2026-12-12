import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramDiagonal

/-! Identify the trace of the compression with the sum of the
squared magnitudes of the first `r` rows of the stacked translates.
The basis is chosen with these rows spanning the projected space. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramProjection

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq zabs_congr zabs_ofNat)
open LeanProofs.IPRA.Probability.Variance (ad)
open FiniteGramEnergy (entry)
open SpreadGramEntries (Coordinates channel channel_at dotCell product atIndex subst_dotCell)
open SpreadGramExchange (row row_entry row_sum mass)
open SpreadGramDiagonal (diagonal diagonal_at magnitude trace projected projection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def squares (A : Coordinates) : PTm 3 :=
  let a := zabs (⟨A.re.pos,A.re.neg⟩ : ZT 3)
  let b := zabs (⟨A.im.pos,A.im.neg⟩ : ZT 3)
  a*a+b*b

def total (A : Coordinates) (r N x : PTm n) :=
  ap2 (sumF (oB (squares A))) r (pairT N x)

ipra_subst total

theorem squares_at (A : Coordinates) (i j x : PTm n) :
    let a := zabs (entry A.re i j x)
    let b := zabs (entry A.im i j x)
    inst3 (squares A) i j x = a*a+b*b := by
  simp only [squares,entry,zabs,ad,inst3,PTm.subst_mul,PTm.subst_add,PTm.subst_monus]

theorem cell (A : Coordinates) (k j L x : PTm n)
    (hL : Γ ⊢[PRAAx] L ≐ succ (pred L)) (hk : Γ ⊢[PRAAx] lt k L) :
    ZT.toZ Γ ((row (channel A false false)).val j (pairT (k*L+k) (pairT L x))) =
      Groth.ι (Q.mk Γ (inst3 (squares A) k j x)) := by
  have pos := BlockSum.qr_block (i := k) hL hk
  rw [row_entry,channel_at]
  have read : Γ ⊢[PRAAx] ZT.eq (dotCell A false false (rem (k*L+k) L) (quo (k*L+k) L) j x)
      (dotCell A false false k k j x) := by
    ipra_rw [pos.andE₂,pos.andE₁] using [ZT.subst_eq,subst_dotCell]
    exact ZT.derive rfl
  rw [ZT.toZ_eq read,squares_at,Q.mk_add,map_add,zabs_sq,zabs_sq]
  simp only [dotCell,product,atIndex,Bool.false_eq_true,if_false,ZT.toZ_add,ZT.toZ_mul]

theorem diagonal_value (A : Coordinates) (k L N x : PTm n)
    (hL : Γ ⊢[PRAAx] L ≐ succ (pred L)) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] inst2 (diagonal (magnitude (channel A false false))) k
      (pairT L (pairT N (pairT L x))) ≐ inst2 (oB (squares A)) k (pairT N x) := by
  refine (diagonal_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (oB_at _ _ _ _).eqSymm)
  let f := channel A false false
  have mag : inst2 (magnitude f) (k*L+k) (pairT N (pairT L x)) =
      zabs (f.rows.val (k*L+k) (pairT N (pairT L x))) := by
    simp only [inst2,magnitude,zabs,ad,ZB3.rows,ZB.val,PTm.subst_add,PTm.subst_monus]
  rw [mag]
  refine (zabs_congr ?_).eqTrans (zabs_ofNat _)
  rw [row_sum, ZT.toZ_ofNat, ← ZB.toZ_sum_ofNat]
  apply ZB.toZ_sum_congr
  ipra_enter [_hj] with [hL,hk]
  apply ZT.derive
  rw [cell _ _ _ _ _ hL hk]
  simp only [ZB.toZ_val,ZB.ofNat,show ∀ (i z : PTm (n+1)), inst2 zero i z = zero by
    intros; simp [inst2], Q.mk_zero,map_zero,sub_zero,inst2_rowB]
  exact natEq (congrInst3 _ (fst_pair _ _).eqSymm (.eqRefl _) (snd_pair _ _).eqSymm)

theorem trace_eq (A : Coordinates) (r L N x : PTm n)
    (hr : Γ ⊢[PRAAx] le r L) (hL : Γ ⊢[PRAAx] L ≐ succ (pred L)) :
    Γ ⊢[PRAAx] projected A r L N x ≐ total A r N x := by
  unfold projected trace total
  apply sum_congr_bounded
  ipra_enter [hi] with [hr,hL]
  exact diagonal_value A _ _ _ _ hL (lt_of_lt_of_le hi hr)

theorem second_moment (A : Coordinates) (r L N x : PTm n)
    (hr : Γ ⊢[PRAAx] le r L) (hL : Γ ⊢[PRAAx] L ≐ succ (pred L))
    (hN : Γ ⊢[PRAAx] N ≐ succ (pred N)) :
    Γ ⊢[PRAAx] le (total A r N x*total A r N x) (r*mass A true N L x) := by
  have read := trace_eq A r L N x hr hL
  exact le_congr (congrMul read read) (.eqRefl _) (projection A r L N x hr hL hN)

#print axioms second_moment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramProjection
