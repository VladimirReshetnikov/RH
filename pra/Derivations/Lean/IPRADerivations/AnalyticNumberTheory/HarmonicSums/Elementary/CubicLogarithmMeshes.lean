import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalHarmonicMeshes
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.CubicLogarithmComparison

/-! # Pay a quadratic and cubic logarithm estimate on an independent mesh

For the first endpoint use any mesh M ≥ 192 and the least horizon
covering the two harmonic sums. The second endpoint may use a different
mesh B ≥ 72. If K ≤ mC, the second allowance pays for the square and
cube at the first endpoint with one unit left for rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (compare_meshes harmonicUpper)
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (strictBinaryLength)
open Harmonic (S)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceScale (b M m : PTm n) := volume m (M*fact (M*succ b))

def sourceCost (b M m C K : PTm n) :=
  let L := M*succ b
  let d := strictBinaryLength b
  cost (harmonicUpper b M L) (M*fact L) m C K+C*(d*d)*sourceScale b M m

theorem compare_cost (b M B L m C K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (high : Γ ⊢[PRAAx] le (num 192) M)
    (mesh : Γ ⊢[PRAAx] le (num 72) B) (later : Γ ⊢[PRAAx] le (B*succ b) L)
    (hK : Γ ⊢[PRAAx] le K (m*C)) :
    Γ ⊢[PRAAx] le (denominator B (fact L) m*sourceCost b M m C K)
      (sourceScale b M m*allowance B (fact L) b m C K) := by
  let l := M*succ b
  let u := harmonicUpper b M l
  let v := M*fact l
  have hm := le_trans (Common.one_le_succ (num 191)) high
  have hB := le_trans (Common.one_le_succ (num 71)) mesh
  have q := compare_meshes b M B l L hb hm hB (le_refl _) later
  refine allowance_of_endpoint B (fact L) b m C K u v mesh hK ?_
  apply Common.mul_cancel_le hm
  change Γ ⊢[PRAAx] le (M*(num 192*u*(B*fact L)))
    (M*(num 192*harmonicUpper b B L*v+v*(B*fact L)))
  ipra_le [u,v] 192*sl q + 𝔞 (v*(B*fact L))*sl high

theorem paid_on_mesh (b M B L m k T C K A : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (high : Γ ⊢[PRAAx] le (num 192) M)
    (mesh : Γ ⊢[PRAAx] le (num 72) B) (later : Γ ⊢[PRAAx] le (B*succ b) L)
    (hm : Γ ⊢[PRAAx] le one m) (hk : Γ ⊢[PRAAx] le one k)
    (hK : Γ ⊢[PRAAx] le K (m*C)) (scale : Γ ⊢[PRAAx] A ≐ T*K) :
    let F := fact L
    let d := strictBinaryLength b
    let W := C*(d*d)
    let γ := upper A (monus (S (B*b) F) (S B F)) F B m k
    Γ ⊢[PRAAx] le one (sourceScale b M m) ⋏ le (T*sourceCost b M m C K)
      (sourceScale b M m*(num 107*(T*W)+num 192*k*γ)) := by
  intro F d W γ
  have hv := Common.one_le_mul _ _ (le_trans (Common.one_le_succ (num 191)) high)
    (factorial_positive (M*succ b))
  have cmp := compare_cost b M B L m C K hb high mesh later hK
  have h := paid_at B F b m k T C K A mesh hm hk (factorial_positive _) scale
  refine .andI (Common.one_le_mul _ _ hm (Common.one_le_mul _ _ (Common.one_le_mul _ _ hv hv) hv)) ?_
  apply Common.mul_cancel_le h.andE₁
  ipra_le [W,d,γ,F] 𝔞 T*sl cmp + 𝔞 (sourceScale b M m)*sl h.andE₂

#print axioms compare_cost
#print axioms paid_on_mesh

end LeanProofs.IPRA.AnalyticNumberTheory.CubicLogarithmBudget
