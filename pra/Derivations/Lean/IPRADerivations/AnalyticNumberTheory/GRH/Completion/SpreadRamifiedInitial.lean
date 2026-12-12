import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedMatrix

/-! At stage zero the matrix of unit inputs is the identity.
Read each signed coordinate by the finite delta sum. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open SpreadRamifiedArray (unpack)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def delta : ZB := ⟨dB unpack.pos,dB unpack.neg⟩

theorem delta_at (i j x : PTm n) :
    ZT.toZ Γ (delta.val j (pairT i x)) = ZT.toZ Γ (ZT.ofNat (eqb i j) * unpack.val j x) := by
  have e (g : PTm 2) : Γ ⊢[PRAAx] inst2 (dB g) j (pairT i x) ≐ eqb i j*inst2 g j x := by
    rw [inst2_dB]
    ipra_rw [fst_pair,snd_pair]
  rw [ZB.toZ_val,ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val]
  unfold delta
  rw [natEq (e _),natEq (e _)]
  simp only [Q.mk_mul,map_mul,mul_sub]

theorem delta_sum (N i x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    ZT.toZ Γ (delta.sum N (pairT i x)) = ZT.toZ Γ (unpack.val i x) := by
  rw [ZB.toZ_sum,ZB.toZ_val]
  unfold delta
  rw [natEq (sum_delta _ hi),natEq (sum_delta _ hi)]

theorem initial_at (c z f i x j : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw z f)) :
    ZT.toZ Γ (combination.val j (payload c z f zero i x)) =
      ZT.toZ Γ (delta.val j (pairT i x)) := by
  rw [term_at,term,ZT.toZ_mul,delta_at,ZT.toZ_mul]
  rw [val_congr unpack (.eqRefl i) (initial _ _ _ _),unit_at _ _ _ hi]

theorem initial_sum (c z f i x : PTm n) (hi : Γ ⊢[PRAAx] lt i (c*pw z f)) :
    Γ ⊢[PRAAx] ZT.eq (partialSum c z f zero i x (c*pw z f)) (unpack.val i (stage c z f x zero)) := by
  apply ZT.derive
  rw [val_congr unpack (.eqRefl i) (initial _ _ _ _),← delta_sum _ _ _ hi]
  apply ZB.toZ_sum_congr
  ipra_enter [_hj] with [hi] using [subst_payload]
  exact ZT.derive (initial_at _ _ _ _ _ _ hi)

#print axioms initial_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor
