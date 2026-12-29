import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicLowerMesh
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLower
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower

/-! # Positive floors for the two harmonic logarithm meshes -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLower

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (lowerMeshDen lowerMeshNum)
open GRH.PrimeRemainderHarmonicBound (logNum)
open Harmonic (S)
open HarmonicChebyshev (S_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem endpoint_floor (p B F : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] le (num 4) B) (hf : Γ ⊢[PRAAx] le (num 4*B) F) :
    Γ ⊢[PRAAx] le F (num 4*logNum B F p) ⋏ le F (B*logNum B F p) := by
  have step : Γ ⊢[PRAAx] le (B+B) (B*p) := le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left B hp)
  have mono : Γ ⊢[PRAAx] le (monus (S (B+B) F) (S B F)) (logNum B F p) :=
    Order.monus_le_of_le_add (le_trans (S_mono F step) (Common.le_add_monus _ _))
  have block := harmonic_doubling B F (le_trans (Common.one_le_succ (num 3)) hb)
  have low : Γ ⊢[PRAAx] le F (num 4*logNum B F p) := by
    ipra_le 2*sl block + 4*sl mono + sl hf
  exact .andI low (le_trans low (mul_le_mul_right _ hb))

theorem lower_mesh_floor (b M : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (wide : Γ ⊢[PRAAx] le (pw two (num 34)) b) :
    Γ ⊢[PRAAx] le (num 4*lowerMeshDen b M) (lowerMeshNum b M) := by
  let F := fact (M*succ b)
  have paid := le_trans (mul_le_mul_left M (le_succ_self b)) (PsiModulus.le_fact (Γ := Γ) _)
  have low := DyadicLogLower.log_lower M F b hm wide paid
  have cut := Common.le_add_monus (Γ := Γ) (num 72*logNum M F b) F
  change Γ ⊢[PRAAx] le (num 4*(num 72*F)) (monus (num 72*logNum M F b) F)
  ipra_le 72*sl low + sl cut + 863*𝔞 F

#print axioms endpoint_floor
#print axioms lower_mesh_floor

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLower
