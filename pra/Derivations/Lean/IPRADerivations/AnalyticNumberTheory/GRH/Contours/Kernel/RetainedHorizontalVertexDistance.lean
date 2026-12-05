import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalPoleOrdinateFloor

/-! Horizontal displacements of arbitrary sign at the same original
ordinate pay their integer absolute difference divided by the mesh.
This gives a stored-value transfer for any established center margin. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalVertexDistance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open QuadraticRightBoxGrid (centeredVertex)
open PrincipalPoleOrdinateFloor (height)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono)
open GaussianRationalLowerBounds (lower)
open GaussianRationalHorner (positive_product)
open GaussianCoefficientNameBounds (unit)
open RetainedEulerCenterReadback (center lipschitz)
open RetainedCenterVertexCollar (stored_collar vertex_source)
open GeneratedVertexNormSamples (values)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem increasing (J S H j u v : PTm n) (hS : Γ ⊢[PRAAx] le one S) (h : Γ ⊢[PRAAx] le u v) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J S H v j) (centeredVertex J S H u j) (monus v u) S := by
  have e := (eq_add_of_le h).eqSymm
  have vertex : Γ ⊢[PRAAx] centeredVertex J S H (u+monus v u) j ≐ centeredVertex J S H v j := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl _,.eqRefl _,.eqRefl _,e,.eqRefl _] using [ChangedLevelGridMesh.subst_centeredVertex]
  exact distance_congr vertex (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (RetainedNearOneVertex.abscissa_distance J S H u j (monus v u) hS)

theorem signed_distance (J S H j u v : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J S H v j) (centeredVertex J S H u j) (height v u) S := by
  refine (le_total u v).orE ?_ ?_
  · have h : le u v :: Γ ⊢[PRAAx] height v u ≐ monus v u :=
      (congrAdd (.eqRefl _) Prf.hyp0).eqTrans (add_zero _)
    exact distance_congr (.eqRefl _) (.eqRefl _) h.eqSymm (.eqRefl _) (increasing J S H j u v hS.wk Prf.hyp0)
  · have h : le v u :: Γ ⊢[PRAAx] height v u ≐ monus u v :=
      (congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (zero_add _)
    exact distance_congr (.eqRefl _) (.eqRefl _) h.eqSymm (.eqRefl _)
      (distance_symmetric _ _ _ _ hS.wk (increasing J S H j v u hS.wk Prf.hyp0))

/-- Transfer a lower bound from a common-ordinate observation to an
original stored sample on either horizontal side of real part one. -/
theorem stored_vertex (q o J S H i j E s t k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hl : Γ ⊢[PRAAx] le S (num 32*i)) (hr : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hE : Γ ⊢[PRAAx] le one E) (hst : Γ ⊢[PRAAx] le s t)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k)
    (pay : Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s))
    (near : Γ ⊢[PRAAx] le (num 4*E*height i S) S)
    (margin : Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) E) :
    Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J S H i j)) (succ o)) (lipschitz q J) (num 4*E) := by
  let z := centeredVertex J S H S j
  let w := centeredVertex J S H i j
  have left : Γ ⊢[PRAAx] le S (num 32*S) := by ipra_le 31*sl (zero_le S)
  have right : Γ ⊢[PRAAx] le S (num 4*S) := by ipra_le 3*sl (zero_le S)
  have h4 := positive_product _ _ (Common.one_le_succ (num 3)) hE
  exact stored_collar q o J z w E s t k (vertex_source q o J S H S j hq ho hS left right hj hH)
    (vertex_source q o J S H i j hq ho hS hl hr hj hH) hE hst hk pay
    (distance_radius_mono w z (height i S) S one (num 4*E) hS h4
      (le_congr (mul_comm _ _) (one_mul _).eqSymm near) (signed_distance J S H j S i hS)) margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalVertexDistance
