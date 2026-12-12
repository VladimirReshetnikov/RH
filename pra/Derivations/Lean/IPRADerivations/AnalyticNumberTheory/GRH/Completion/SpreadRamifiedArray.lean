import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedColumn
import IPRADerivations.Foundations.MasterCertificate
import IPRADerivations.Core.BlockSum

/-! One step of the tensor construction. Split a signed vector into
K consecutive rows of length z. Difference each padded row and write
the result in transposed order, so the next free index varies fastest. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedArray

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.BlockSum (flatB flat_at qr_block)
open SpreadRamifiedDifference (column square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unpack : ZB :=
  let v := entry (var 1 : PTm 2) (var 0)
  ⟨fstT v,sndT v⟩

def row : ZB := ⟨offB unpack.pos,offB unpack.neg⟩

def pack (a : ZB) := pairT a.pos a.neg

/-- The parameter y stores the interior length and the input code. -/
def line (j y : PTm n) := pairT (fstT y) (pairT (j*fstT y) (sndT y))
def cell (g : PTm 2) : PTm 3 := inst2 g (var 0) (line (var 1) (var 2))

ipra_subst line

theorem cell_at (g : PTm 2) (i j y : PTm n) :
    inst3 (cell g) i j y = inst2 g i (line j y) := by
  simp only [inst3,cell,subst_inst2,subst_line]
  rfl

def build (a : ZB) (K z x : PTm n) :=
  sequence (flatB (cell (pack a))) (succ z*K) (pairT K (pairT z x))

def transform (K z x : PTm n) := build (column row) K z x

ipra_subst build
ipra_subst transform

theorem decode (a : ZB) (K z x k : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ z*K)) :
    Γ ⊢[PRAAx] entry (build a K z x) k ≐
      inst2 (pack a) (quo k K) (line (rem k K) (pairT z x)) := by
  refine (sequence_decode _ hk).eqTrans ((flat_at _ _ _ _).eqTrans ?_)
  rw [cell_at]
  exact .eqRefl _

theorem coordinate (K z x i j : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i (succ z)) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] entry (transform K z x) (i*K+j) ≐
      inst2 (pack (column row)) i (pairT z (pairT (j*z) x)) := by
  have qr := qr_block (i := i) (Common.pos_of_one_le hK) hj
  refine (decode _ K z x _ (Order.mul_add_lt_mul hi hj)).eqTrans (congrInst2 _ qr.andE₁ ?_)
  unfold line
  ipra_rw* [qr.andE₂,fst_pair,snd_pair]

theorem unpack_at (a : ZB) (i k x y : PTm n)
    (h : Γ ⊢[PRAAx] entry x k ≐ inst2 (pack a) i y) :
    ZT.toZ Γ (unpack.val k x) = ZT.toZ Γ (a.val i y) := by
  have p : Γ ⊢[PRAAx] entry x k ≐ pairT (inst2 a.pos i y) (inst2 a.neg i y) := by
    rwa [pack,SumTactics.inst2_pairT] at h
  have hp : Γ ⊢[PRAAx] inst2 unpack.pos k x ≐ inst2 a.pos i y := by
    simp only [unpack,inst2,subst_fstT,Foundations.MasterCertificate.subst_entry]
    change Γ ⊢[PRAAx] fstT (entry x k) ≐ _
    ipra_rw [p,fst_pair]
  have hm : Γ ⊢[PRAAx] inst2 unpack.neg k x ≐ inst2 a.neg i y := by
    simp only [unpack,inst2,subst_sndT,Foundations.MasterCertificate.subst_entry]
    change Γ ⊢[PRAAx] sndT (entry x k) ≐ _
    ipra_rw [p,snd_pair]
  rw [ZB.toZ_val,ZB.toZ_val,natEq hp,natEq hm]

theorem transform_at (K z x i j : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hi : Γ ⊢[PRAAx] lt i (succ z)) (hj : Γ ⊢[PRAAx] lt j K) :
    ZT.toZ Γ (unpack.val (i*K+j) (transform K z x)) =
      ZT.toZ Γ ((column row).val i (pairT z (pairT (j*z) x))) :=
  unpack_at _ _ _ _ _ (coordinate K z x i j hK hi hj)

#print axioms transform_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedArray
