import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsLambdaMesh

/-! Compare the signed remainders on independent meshes. The moving
source pays for the prime sum and the fixed source pays for the log.
The centre estimate is the only term not supplied by the two meshes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshChange

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open NearRowsMeshBudget (fixed at_cutoff)
open NearRowsNodes (nearPower)
open NearRowsPrimeMesh (charge rows subst_charge)
open NearRowsSlack (signed)
open PrimeRemainderHarmonicBound (SmoothingData logNum smoothedNumerator
  remainderDen remainderPos remainderNeg)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s g : SmoothingData) (k x : PTm n)

private theorem weights
    (hs : Γ ⊢[PRAAx] le one (scalarAt s.mesh x))
    (hg : Γ ⊢[PRAAx] le one (scalarAt g.mesh x))
    (ls : Γ ⊢[PRAAx] le (scalarAt s.mesh x*k) (scalarAt s.horizon x))
    (lg : Γ ⊢[PRAAx] le (scalarAt g.mesh x*k) (scalarAt g.horizon x))
    (pay : Γ ⊢[PRAAx] le (charge k) (scalarAt s.mesh x)) :
    Γ ⊢[PRAAx] rows s g k x := by
  unfold rows
  ipra_enter [hj] with [hs,hg,ls,lg,pay] using [subst_scalarAt,subst_charge,fact,subst_ap2]
  ipra_scope j sh Δ shifting [k,x]
  have row := NearRowsLambdaMesh.lam j k' _ _ _ _ _ hj hg hs lg ls pay
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) (mul_comm _ _))) row

theorem compare (L R u v w z : PTm n)
    (hs : Γ ⊢[PRAAx] scalarAt s.cutoff x ≐ k) (hg : Γ ⊢[PRAAx] scalarAt g.cutoff x ≐ k)
    (hd : Γ ⊢[PRAAx] scalarAt g.twist x ≐ scalarAt s.twist x)
    (hq : Γ ⊢[PRAAx] scalarAt g.modulus x ≐ scalarAt s.modulus x)
    (hφ : Γ ⊢[PRAAx] le one (phi (scalarAt s.modulus x)))
    (moving : Γ ⊢[PRAAx] fixed (scalarAt s.mesh x) (scalarAt s.horizon x) L)
    (grid : Γ ⊢[PRAAx] fixed (scalarAt g.mesh x) (scalarAt g.horizon x) R)
    (hl : Γ ⊢[PRAAx] le k (unit L)) (hr : Γ ⊢[PRAAx] le k (unit R)) :
    let F := fact (scalarAt s.horizon x)
    let G := fact (scalarAt g.horizon x)
    (Γ ⊢[PRAAx] le (num 3*k*(F*w+G*v)) (num 3*k*(G*u+F*z)+F*G)) →
    (Γ ⊢[PRAAx] signed k (remainderDen s x) (remainderPos s x u) (remainderNeg s x v)
      (remainderDen g x) (remainderPos g x w) (remainderNeg g x z)) := by
  intro F G centre
  let q := phi (scalarAt s.modulus x)
  ipra_rcases at_cutoff _ _ L k moving hl as ⟨hm,_,ls,pay⟩
  ipra_rcases at_cutoff _ _ R k grid hr as ⟨hn,fine,lg,_⟩
  have prime := NearRowsPrimeMesh.component s g k x hs hg hd hq (weights s g k x hm hn ls lg pay)
  have log := NearRowsLogMesh.component k _ _ _ _ q hm hn ls lg fine hφ
  dsimp only [signed,remainderDen,remainderPos,remainderNeg]
  ipra_rw [hs,hg,hq] using [phi,fact,logNum]
  ipra_rw [mul_assoc (phi (scalarAt s.modulus x)) k (fact k)]
  exact NearRowsSlack.components k q (k*fact k) F G (smoothedNumerator s x) (smoothedNumerator g x)
    (logNum (scalarAt s.mesh x) F k) (logNum (scalarAt g.mesh x) G k) u v w z prime log centre

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMeshChange
