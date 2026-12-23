import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameCompletion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKilledImageCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits

/-! # Leading residue tests for a completed frame

At depth zero only the first k blocks have to vanish. At positive depth
the whole leading matrix must vanish. A change of basis preserves the
minimality condition on the input depth. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t d s k T B X L R Y i δ : PTm n}

theorem zero_of_mul_basis (hp : Γ ⊢[PRAAx] le two p) (b : Γ ⊢[PRAAx] basisChange p t L R)
    (hy : Γ ⊢[PRAAx] lt Y (size p m t)) (z : Γ ⊢[PRAAx] mul p m t t Y L ≐ zero) :
    Γ ⊢[PRAAx] Y ≐ zero :=
  (mul_restore hp (basisChange_reverse hp b) hy).eqSymm.eqTrans
    ((mul_eq _ _ _ _ z (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ (le_trans Common.one_le_two hp)))

namespace FrameImages

theorem completion_prefix (m Y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ok : Γ ⊢[PRAAx] completes p d k s T B X L) :
    let t := d*s
    Γ ⊢[PRAAx] mul p m t (d*k) (mul p m t t Y L) (headIn p (d*k) (d*monus s k)) ≐
      mul p m t (d*k) Y X :=
  (mul_assoc _ _ _ _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) ok.andE₂.andE₂.andE₂.andE₁)

/-- The product δ * Z is ordinary multiplication of natural codes. Its
zero test represents the disjunction δ = 0 or Z = 0. -/
def leadingBit (p m d k s δ Z : PTm n) :=
  eqb (δ*Z) zero * eqb (mul p m (d*s) (d*k) Z (headIn p (d*k) (d*monus s k))) zero

ipra_subst leadingBit [subst_eqb,subst_mul,subst_headIn]

theorem depth_bit (hp : Γ ⊢[PRAAx] le two p) (b : Γ ⊢[PRAAx] basisChange p t L R)
    (hy : Γ ⊢[PRAAx] lt Y (size p m t)) (minimal : Γ ⊢[PRAAx] (Y ≐ zero) ⟶ (δ ≐ zero)) :
    Γ ⊢[PRAAx] eqb (δ*mul p m t t Y L) zero ≐ eqb δ zero :=
  Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE (mul_eq_zero_of_left Prf.hyp0))))
    (.impI (.orE (zero_or_zero_of_mul Prf.hyp0) .hyp0
      (minimal.wk.wk.impE (zero_of_mul_basis hp.wk.wk b.wk.wk hy.wk.wk .hyp0))))

theorem representative_leading (hp : Γ ⊢[PRAAx] le two p)
    (hy : Γ ⊢[PRAAx] lt Y (size p m (d*s))) (minimal : Γ ⊢[PRAAx] (Y ≐ zero) ⟶ (δ ≐ zero))
    (ok : Γ ⊢[PRAAx] completes p d k s T B (representative p (d*s) d k T B i) L) :
    Γ ⊢[PRAAx] leadingBit p m d k s δ (mul p m (d*s) (d*s) Y L) ≐
      eqb δ zero * inst2 killTest i (killData p m (d*s) d k Y T B) :=
  congrMul (depth_bit hp ok.andE₁ hy minimal)
    ((Common.congrEqb (completion_prefix m Y hp ok) (.eqRefl _)).eqTrans
      (killTest_at _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms zero_of_mul_basis
#print axioms completion_prefix
#print axioms depth_bit
#print axioms representative_leading

end FrameImages
end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
