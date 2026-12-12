import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborGaussFactorization

/-! Store the r retained residues in one q-ary word. Recovering any
restored coordinate from equal codes uses the same S row at both
words and does not require an inverse modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed packed_lt packed_digit subst_packed)
variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Program

def channel (P : Program) (A : System) : PTm 2 :=
  let x := sndT (var 1)
  let q := inst1 A.q x
  rem (P.take q (inst1 A.d x) (fstT (var 1)) (var 0) x) q

def encode (P : Program) (A : System) (r : PTm 1) : PTm 2 :=
  packed (P.channel A) (inst1 r (var 1)) (pairT (var 0) (var 1)) (inst1 A.q (var 1))

theorem channel_at (P : Program) (A : System) (h t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (P.channel A) t (pairT h x) ≐
      rem (P.take (inst1 A.q x) (inst1 A.d x) h t x) (inst1 A.q x) := by
  ipra_eval [channel,subst_take]

theorem encode_at (P : Program) (A : System) (r : PTm 1) (h x : PTm n) :
    inst2 (P.encode A r) h x =
      packed (P.channel A) (inst1 r x) (pairT h x) (inst1 A.q x) := by
  change Syn.subst ![h,x] (P.encode A r) = _
  simp only [encode,subst_packed,subst_inst1,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem valid (P : Program) (A : System) (r : PTm 1) (h x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (inst1 r x)) ⟶
      lt (inst2 (P.channel A) (var 0) (Syn.shift (pairT h x))) (Syn.shift (inst1 A.q x))) := by
  ipra_enter [_ht] with [hq] using [subst_inst1]
  ipra_rw [channel_at]
  exact (div_mod_at (Common.pos_of_two_le hq)).andE₂

theorem read (P : Program) (A : System) (r : PTm 1) (h t x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x)) (ht : Γ ⊢[PRAAx] lt t (inst1 r x)) :
    Γ ⊢[PRAAx] digit (inst1 A.q x) (inst2 (P.encode A r) h x) t ≐
      rem (P.take (inst1 A.q x) (inst1 A.d x) h t x) (inst1 A.q x) := by
  rw [encode_at]
  exact (packed_digit _ _ _ _ _ (P.valid A r h x hq) ht).eqTrans (P.channel_at _ _ _ _)

theorem same (P : Program) (A : System) (r : PTm 1) (h k i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two (inst1 A.q x))
    (e : Γ ⊢[PRAAx] inst2 (P.encode A r) h x ≐ inst2 (P.encode A r) k x) :
    let q := inst1 A.q x
    let d := inst1 A.d x
    Γ ⊢[PRAAx] rem (P.restore q d (inst1 r x) h i x) q ≐
      rem (P.restore q d (inst1 r x) k i x) q := by
  dsimp only
  apply rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le hq)
  ipra_enter [ht] with [hq,e] using [subst_frame,subst_inst1]
  ipra_rw [saved_at,saved_at]
  apply rem_mul_congr (Common.pos_of_two_le hq) (.eqRefl _)
  exact (P.read A r _ _ _ hq ht).eqSymm.eqTrans
    ((congrAp2 remF (congrAp2 quoF e (.eqRefl _)) (.eqRefl _)).eqTrans (P.read A r _ _ _ hq ht))

end Program

#print axioms Program.same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSeries.Rank
