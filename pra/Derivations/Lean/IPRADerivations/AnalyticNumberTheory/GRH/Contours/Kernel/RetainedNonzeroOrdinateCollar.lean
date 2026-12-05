import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedCharacterSquareDecision
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedNonrealOrdinateCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedPrincipalSquareMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar

/-! Every original retained character has a positive Taylor center
margin on bands away from zero ordinate. A finite scan decides the
possible square characters and both finite Euler proofs are paid.
The same uniform radius gives a collar of original stored vertices. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonzeroOrdinateCollar

open_ipra
open LeanProofs.IPRA.Analysis
open GeneratedExponentTables (count)
open GeneratedCharacterSquareDecision (square_cases witness)
open GaussianRationalLowerBounds (lower)
open GaussianCoefficientNameBounds (unit)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum maximum_left maximum_right)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RetainedEulerCenterReadback (center lipschitz)
open PrincipalPoleOrdinateFloor (height)
open GeneratedVertexNormSamples (values)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On a fixed inverse-height band this denominator depends only on
the modulus and chart data, independently of the mesh and character. -/
def denominator (q J J' H R : PTm n) :=
  maximum (RetainedPrincipalSquareCenter.stepDen q J J' H R) (RetainedEulerCenterReadback.stepDen q J J')

def centerClock (q o J J' S H j R : PTm n) :=
  maximum (RetainedPrincipalSquareMargin.centerClock q o J J' S H j R)
    (RetainedNonrealOrdinateCenter.centerClock q o J J' S H j)

theorem denominator_positive (q J J' H R : PTm n) :
    Γ ⊢[PRAAx] le one (denominator q J J' H R) :=
  le_trans (pw_one_le (Common.one_le_succ _) _) (maximum_left (RetainedPrincipalSquareCenter.stepDen q J J' H R) _)

/-- At every eligible original center and every later original stage, the
finite computation supplies the margin without an Euler or character
classification premise. -/
theorem center_lower (t q o J J' S H j R : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8)) (hR : Γ ⊢[PRAAx] le one R)
    (hord : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*H))))
    (ht : Γ ⊢[PRAAx] le (centerClock q o J J' S H j R) t) :
    Γ ⊢[PRAAx] lower (center t q o J S H j) (lipschitz q J) (denominator q J J' H R) := by
  let z := center t q o J S H j
  let L := lipschitz q J
  let E := denominator q J J' H R
  let P := RetainedPrincipalSquareCenter.stepDen q J J' H R
  let N := RetainedEulerCenterReadback.stepDen q J J'
  have p : Γ ⊢[PRAAx] le P E := maximum_left _ _
  have n : Γ ⊢[PRAAx] le N E := maximum_right _ _
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le (Common.one_le_succ _) _
  have hN : Γ ⊢[PRAAx] le one N := pw_one_le (Common.one_le_succ _) _
  have hE := denominator_positive (Γ := Γ) q J J' H R
  have tP := le_trans (maximum_left _ _) ht
  have tN := le_trans (maximum_right _ _) ht
  refine (square_cases q o).orE ?_ ?_
  · have x := RetainedPrincipalSquareMargin.center_lower t q o J J' S H j R hq.wk ho.wk Prf.hyp0
      hS.wk hj.wk hH.wk hH'.wk hR.wk hord.wk tP.wk
    exact PrincipalRawPoleSample.lower_weaken z L E L P hE.wk hP.wk (mul_le_mul_left L p.wk) x
  · have x := RetainedNonrealOrdinateCenter.center_lower t q o (witness q o) J J' S H j hq.wk ho.wk
      Prf.hyp0.andE₁ Prf.hyp0.andE₂ hS.wk hj.wk hH.wk hH'.wk tN.wk
    exact PrincipalRawPoleSample.lower_weaken z L E L N hE.wk hN.wk (mul_le_mul_left L n.wk) x

/-- All original stored slots in the left collar, under only the
explicit original Taylor precision and grid spacing conditions. -/
theorem stored_left (q o J J' S H i j R s k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hH' : Γ ⊢[PRAAx] le (two*H) (J'+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hord : Γ ⊢[PRAAx] le S (R*height (two*j) (S*(two*H))))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock s) k) :
    let E := denominator q J J' H R
    (Γ ⊢[PRAAx] le (num 6*E) (lipschitz q J*unit s)) →
    (Γ ⊢[PRAAx] le (num 4*E*monus S i) S) →
    (Γ ⊢[PRAAx] lower (entry (values q J k (centeredVertex J S H i j)) (succ o)) (lipschitz q J) (num 4*E)) := by
  intro E pay near
  let c := centerClock q o J J' S H j R
  let t := maximum s c
  have margin := center_lower t q o J J' S H j R hq ho hS hj hH hH' hR hord (maximum_right _ _)
  exact RetainedCenterVertexCollar.left_vertex q o J S H i j E s t k hq ho hS hi hj hH
    (denominator_positive q J J' H R) (maximum_left _ _) hk pay near margin

/-- Every nonzero original ordinate belongs to the band R=S. -/
theorem nonzero_band (S H j : PTm n) (h : Γ ⊢[PRAAx] neg (j ≐ S*H)) :
    Γ ⊢[PRAAx] le S (S*height (two*j) (S*(two*H))) := by
  have d : Γ ⊢[PRAAx] neg (two*j ≐ S*(two*H)) := by
    refine .impI (.impE h.wk (Common.two_mul_cancel ?_))
    exact (Prf.hyp0 : (two*j ≐ S*(two*H))::Γ ⊢[PRAAx] _).eqTrans (by ipra_ring)
  exact le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S (PrincipalPoleOrdinateFloor.height_positive _ _ d))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonzeroOrdinateCollar
