import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineDifferenceCell
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedRowVariation
import IPRADerivations.Core.Rec2Tactic
import IPRADerivations.Foundations.SequenceLookupTactic
import IPRADerivations.Foundations.SignedSequence

/-! # A row of signed differences for a product of affine factors

At sample i, each factor updates one stored row of orders 0 through d+1.
The extra entry lets the same recurrence reach the top order d. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry_congr subst_sequence)
open LeanProofs.IPRA.Foundations.SignedSequence (signed of_entry)
open RowVariation (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_signed {m : ℕ} (σ : Fin n → PTm m) (V j : PTm n) :
    (signed V j).subst σ = signed (Syn.subst σ V) (Syn.subst σ j) := by
  simp only [signed, ZT.subst, subst_fstT, subst_sndT, Foundations.MasterCertificate.subst_entry]

private def encode (z : ZT n) := pairT z.pos z.neg

private theorem subst_encode {m : ℕ} (σ : Fin n → PTm m) (z : ZT n) :
    Syn.subst σ (encode z) = encode (z.subst σ) := by
  simp only [encode, ZT.subst, subst_pairT]

private def cellCode (A B : ZT 2) (k V j i y : PTm n) :=
  encode (update (entry A k y + ZT.ofNat i * entry B k y) (entry B k y) j
    (signed V j) (signed V (pred j)))

private theorem subst_cellCode {m : ℕ} (σ : Fin n → PTm m) (A B : ZT 2) (k V j i y : PTm n) :
    Syn.subst σ (cellCode A B k V j i y) =
      cellCode A B (Syn.subst σ k) (Syn.subst σ V) (Syn.subst σ j) (Syn.subst σ i) (Syn.subst σ y) := by
  simp only [cellCode, subst_encode, subst_update, subst_signed, RowVariation.subst_entry,
    ZT.subst_add, ZT.subst_mul, ZT.subst_ofNat, PTm.subst_pred]

private def seed : PTm 2 := pairT (eqb (var 0) zero) zero

private def body (A B : ZT 2) : PTm 2 :=
  cellCode A B (fstT (var 1)) (fstT (sndT (var 1))) (var 0)
    (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))

private def state (A B : ZT 2) (d k i y : PTm n) :=
  ap2 (rec2 (sequence seed (succ (succ (fstT (var 0)))) zero)
    (sequence (body A B) (succ (succ (fstT (var 2))))
      (pairT (var 0) (pairT (var 1) (sndT (var 2)))))) k (pairT d (pairT i y))

def D (A B : ZT 2) (d k j i y : PTm n) := signed (state A B d k i y) j

ipra_subst D [state, subst_signed, subst_ap2, subst_pairT]

theorem D_zero (A B : ZT 2) (d j i y : PTm n) (hj : Γ ⊢[PRAAx] le j (succ d)) :
    Γ ⊢[PRAAx] ZT.eq (D A B d zero j i y) (ZT.ofNat (eqb j zero)) := by
  have e : Γ ⊢[PRAAx] state A B d zero i y ≐ sequence seed (succ (succ d)) zero := by
    ipra_rec2 [subst_sequence]
  refine of_entry _ ((entry_congr e (.eqRefl j)).eqTrans ?_)
  ipra_seq (Order.lt_succ_of_le hj) [seed, subst_eqb]

theorem D_succ (A B : ZT 2) (d k j i y : PTm n) (hj : Γ ⊢[PRAAx] le j (succ d)) :
    Γ ⊢[PRAAx] ZT.eq (D A B d (succ k) j i y)
      (update (entry A k y + ZT.ofNat i * entry B k y) (entry B k y) j
        (D A B d k j i y) (D A B d k (pred j) i y)) := by
  have e : Γ ⊢[PRAAx] state A B d (succ k) i y ≐ sequence (body A B) (succ (succ d))
      (pairT k (pairT (state A B d k i y) (pairT i y))) := by
    ipra_rec2 [subst_sequence]
  refine of_entry _ ((entry_congr e (.eqRefl j)).eqTrans ?_)
  ipra_seq (Order.lt_succ_of_le hj) [body, subst_cellCode]

#print axioms subst_D
#print axioms D_zero
#print axioms D_succ

end LeanProofs.IPRA.Analysis.AffineDifference
