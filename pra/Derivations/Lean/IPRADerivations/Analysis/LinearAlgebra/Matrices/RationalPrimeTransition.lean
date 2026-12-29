import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPrimeState
import IPRADerivations.Foundations.GuardedTotalization

/-! # Stopping the prime-dimensional reduction

Keep a linear relation or a nonzero stable power unchanged. Otherwise
take the proposed reduction. The test compares the canonical entries
of the rational matrices, so different codes for zero agree. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalPrimeSplitting

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open RationalBlockAlgebraDeterminant (isBlockAlgMat isRatField)
open RationalBlockKrylov (monic subst_monic)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (matrix_eq_iff)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K m h st : PTm n}

private def imageCode (K m h st : PTm n) :=
  let b := m*h
  matrix (power (monic K (coef st) m h (deg st)) b b) b b

private def zeroCode (m h : PTm n) := matrix (zeroMat (m*h) (m*h)) (m*h) (m*h)

def step (K m h st : PTm n) :=
  sel (eqb one (deg st)) st
    (sel (eqb (imageCode K m h st) (zeroCode m h)) (proposal K m h st) st)

ipra_subst step [sel,imageCode,zeroCode,subst_matrix,subst_zeroMat,subst_power,subst_monic,
  subst_coef,subst_deg,subst_proposal]

private theorem code_iff (K m h st : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (imageCode K m h st ≐ zeroCode m h) (vanishes K m h st) :=
  matrix_eq_iff _ _ _ _

private theorem active (hd : Γ ⊢[PRAAx] lt one (deg st))
    (nil : Γ ⊢[PRAAx] vanishes K m h st) :
    Γ ⊢[PRAAx] neg (finished K m h st) := by
  ipra_enter [halt] with [hd,nil]
  exact .orE halt ((Common.ne_of_lt hd).wk.impE Prf.hyp0.eqSymm) (Prf.hyp0.impE nil.wk)

theorem transition (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] prime m) (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (ok : Γ ⊢[PRAAx] valid E a K m h st) :
    let t := step K m h st
    Γ ⊢[PRAAx] valid E a K m h t ⋏
      (finished K m h t ⋎ (neg (finished K m h st) ⋏ lt (measure m h t) (measure m h st))) := by
  intro t
  unfold t step
  have test := code_iff K m h st (Γ := Γ)
  ipra_rcases lt_or_eq_of_le ok.andE₁ as hd | linear with [hh,field,hp,hk,ok,test]
  · ipra_rw [sel_zero (eqb_of_ne (Common.ne_of_lt hd))] using
      [subst_valid,subst_finished,subst_measure]
    ipra_rcases eq_or_ne (imageCode K m h st) (zeroCode m h) as hit | miss
      with [hh,field,hp,hk,ok,hd,test]
    · ipra_rw [sel_one (eqb_of_eq hit)] using [subst_valid,subst_finished,subst_measure]
      have nil := test.iffMp hit
      have next := proposal_spec hh field hp hk ok hd nil
      exact .andI next.andE₁ (.orI₂ (.andI (active hd nil) next.andE₂))
    · ipra_rw [sel_zero (eqb_of_ne miss)] using [subst_valid,subst_finished,subst_measure]
      exact .andI ok (.orI₁ (.orI₂ (.impI (miss.wk.impE (test.wk.iffMpr Prf.hyp0)))))
  · ipra_rw [sel_one (eqb_of_eq linear)] using [subst_valid,subst_finished,subst_measure]
    exact .andI ok (.orI₁ (.orI₁ linear.eqSymm))

#print axioms transition

end LeanProofs.IPRA.Analysis.RationalPrimeSplitting
