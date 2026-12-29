import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseOperator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMatchedUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceTranslation

/-! # Translating the coarse residue test

Reduction to the prime field respects multiplication and identity.
After reduction, the chosen basis change still has a left inverse,
so the translated test detects precisely the identity fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalFiberSum (transportsTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a m h X L Z : PTm n}

def coarseData (p a m h : PTm n) := pairT (pairT p m) (listedLiftArgs p a m h)

ipra_subst coarseData [subst_pairT,subst_listedLiftArgs]

theorem coarseTag.reduce (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h)) :
    Γ ⊢[PRAAx] inst2 (coarseTag deepLifts) X (coarseData p a m h) ≐
      changeBase (pw p (signatureDepth a m h)) p m m X := by
  unfold coarseData
  ipra_rw [coarseTag_at,deepLifts_at_signature] using [subst_localPack]
  have red := localPack_mod_prime hp (signatureDepth_pos a m h) (keyMatrix_integral a m h X hp)
  exact red.eqSymm.eqTrans (changeBase_eq _ _ _ _ (localPack_rationalLift_self hp hx))

theorem basisChange.eqb_unit (hp : Γ ⊢[PRAAx] le two p)
    (b : Γ ⊢[PRAAx] basisChange p m X L) (hz : Γ ⊢[PRAAx] lt Z (size p m m)) :
    Γ ⊢[PRAAx] eqb (mul p m m m X Z) X ≐ eqb Z (unit p m) := by
  have r := mul_unit hp b.andE₁
  refine Permutation.eqb_swap ?_ ?_
  · ipra_enter [miss,hit] with [r]
    exact miss.impE ((mul_eq _ _ _ _ (.eqRefl _) hit).eqTrans r)
  ipra_enter [hit] with [hp,b,hz,r]
  exact frame_cancel hp b.andE₂.andE₂ hz (unit_lt _ (le_trans Common.one_le_two hp))
    (hit.eqTrans r.eqSymm)

theorem coarseTag.carries (hp : Γ ⊢[PRAAx] prime p)
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a m h)) m X L) :
    Γ ⊢[PRAAx] carriesIndex (coarseTag deepLifts) (pw p (signatureDepth a m h)) m X L
      (coarseData p a m h) := by
  unfold carriesIndex transportsTest
  ipra_enter [hu] with [hp,bx] using [Fermat.subst_prime,subst_basisChange,subst_signatureDepth,
    subst_size,subst_eqb,subst_inst2,subst_leftData,subst_unit,subst_coarseData,subst_ap2]
  ipra_scope u _ Δ shifting [p,a,m,h,X]
  ipra_rw [leftPerm_at] using [subst_eqb,subst_inst2]
  have hk := signatureDepth_pos (Γ := Δ) a' m' h'
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hp.andE₁
  have qpos := le_trans Common.one_le_two hq
  have div := Common.dvd_pw p' hk
  have low := changeBase_basis hp.andE₁ hq div bx
  have prod := changeBase_mul m' m' m' X' u pos qpos div
  have red := fun {Y : PTm (n+1)} (hy : Δ ⊢[PRAAx] lt Y (keyCount p' a' m' h')) =>
    coarseTag.reduce hp hy
  exact ipra_chain [Common.congrEqb ((red (mul_lt m' m' m' X' u qpos)).eqTrans prod) (red bx.andE₁),
    basisChange.eqb_unit hp.andE₁ low (changeBase_lt (pw p' (signatureDepth a' m' h')) m' m' u pos),
    ← Common.congrEqb (red hu) ((red (unit_lt m' qpos)).eqTrans (changeBase_unit m' hp.andE₁ hq))]

#print axioms coarseTag.reduce
#print axioms basisChange.eqb_unit
#print axioms coarseTag.carries

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
