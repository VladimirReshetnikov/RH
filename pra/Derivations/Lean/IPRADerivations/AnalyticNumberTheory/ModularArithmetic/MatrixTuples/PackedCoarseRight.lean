import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceRightTranslation

/-! # Right translation of the coarse residue test

Reducing a product commutes with multiplication. Cancel the reduced
basis change on the right to recover the identity test. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalFiberSum (transportsTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m h X L Z : PTm n}

theorem basisChange.eqb_unit_right (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m X L) (hz : Γ ⊢[PRAAx] lt Z (size p m m)) :
    Γ ⊢[PRAAx] eqb (mul p m m m Z X) X ≐ eqb Z (unit p m) :=
  (Common.congrEqb (.eqRefl _) (unit_mul hp b.andE₁).eqSymm).eqTrans
    (eqb_mul_right hp (basisChange_reverse hp b) hz (unit_lt m (le_trans Common.one_le_two hp)))

theorem coarseTag.carries_right (hp : Γ ⊢[PRAAx] prime p)
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m X L) :
    Γ ⊢[PRAAx] carriesRight (coarseTag deepLifts) (pw p (signatureDepth a m h)) m X L
      (coarseData p a m h) := by
  unfold carriesRight transportsTest
  ipra_enter [hu] with [hp,bx] using [Fermat.subst_prime,subst_basisChange,subst_signatureDepth,
    subst_size,subst_eqb,subst_inst2,subst_rightData,subst_unit,subst_coarseData,subst_ap2]
  ipra_scope u _ Δ shifting [p,a,m,h,X]
  ipra_rw [rightPerm_at] using [subst_eqb,subst_inst2]
  have hk := signatureDepth_pos (Γ := Δ) a' m' h'
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hp.andE₁
  have qpos := le_trans Common.one_le_two hq
  have div := Common.dvd_pw p' hk
  have low := changeBase_basis hp.andE₁ hq div bx
  have prod := changeBase_mul m' m' m' u X' pos qpos div
  have red := fun {Y : PTm (n+1)} (hy : Δ ⊢[PRAAx] lt Y (keyCount p' a' m' h')) =>
    coarseTag.reduce hp hy
  have hz := changeBase_lt (pw p' (signatureDepth a' m' h')) m' m' u pos
  exact ipra_chain [Common.congrEqb ((red (mul_lt m' m' m' u X' qpos)).eqTrans prod) (red bx.andE₁),
    basisChange.eqb_unit_right hp.andE₁ low hz,
    ← Common.congrEqb (red hu) ((red (unit_lt m' qpos)).eqTrans (changeBase_unit m' hp.andE₁ hq))]

#print axioms basisChange.eqb_unit_right
#print axioms coarseTag.carries_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
