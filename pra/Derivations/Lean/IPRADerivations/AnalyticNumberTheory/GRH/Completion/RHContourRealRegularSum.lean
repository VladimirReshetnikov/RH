import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMeshApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PositivityBoundTwisted

/-! Bound the untwisted root sum by the logarithmic derivative of
the whole product. The contour radius and the product floor control
the estimate independently of the split stage and root count. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealRegularSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length append)
open FarRightSums (ordinals untwistedRoots)
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (canonical evaluate)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open JoinNoGoOrder (lower_mono)
open MarginFamilyCap (capBlocks family_cap)
open MarginFamilyCharacterMargin (characterTable cap_positive)
open MarginFamilyCharacters (charTableF charRootsF charData charCap character_nonempty
  character_degree character_caps)
open MarginFamilyFactor (family_log_of_margin)
open MarginFamilyStep (family_log_against_roots)
open MarginFamilyTable (family_length)
open MarginStepTaylor (table_slope)
open PositivityBoundTwisted (root_sum_bounded)
open QuarticTaylorCoefficientProgram (anchor)
open RealSegmentClose (character_close_schema)
open RealSegmentRoots (character_root_sum_model)
open RealSegmentVertex (fit_nonprincipal fit_principal)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def limit (q J D : PTm n) := num 16*pw (charCap q J) (succ (count q))*D+one

ipra_subst limit [MarginFamilyCharacters.subst_charCap,GeneratedExponentTables.subst_count]

theorem blocks (q J k kp z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (pos : Γ ⊢[PRAAx] bounded z (monus (num 8*anchor J) (num 4)) (num 8)) :
    Γ ⊢[PRAAx] capBlocks charTableF (ordinals (succ (count q))) (charData q J k kp)
      (succ (count q)) z one (num 16) (charCap q J) := by
  let R := monus (num 8*anchor J) (num 4)
  exact character_caps q J k kp z (num 16*R) R (num 16) hq (by ipra_pos)
    (bounded_radius_mono _ _ _ _ _ (by ipra_pos) (by ipra_pos) (by ipra_le! using [R]) pos)
    (by ipra_le! with [fit_nonprincipal (Γ := Γ) J] using [R]) pos
    (by ipra_le! with [fit_principal (Γ := Γ) J] using [R])

theorem from_margin (q J k kp z a D B Ek : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hsp : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J kp ≐ one)
    (hz : Γ ⊢[PRAAx] canonical z)
    (pos : Γ ⊢[PRAAx] bounded z (monus (num 8*anchor J) (num 4)) (num 8))
    (ha : Γ ⊢[PRAAx] le one a) (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hEk : Γ ⊢[PRAAx] le one Ek) (hEk1 : Γ ⊢[PRAAx] le Ek (unit (succ k)))
    (hEk2 : Γ ⊢[PRAAx] le Ek (unit (succ kp)))
    (floor : Γ ⊢[PRAAx] le (D*pw (charCap q J) (count q)) B)
    (small : Γ ⊢[PRAAx] le (two*B) Ek)
    (budget : Γ ⊢[PRAAx] le (succ (count q)*(two*B+(num 16*charCap q J)*(two*B*B))) Ek)
    (margin : Γ ⊢[PRAAx] lower (evaluate (characterTable q J k kp) z) a D) :
    let R := append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)
    Γ ⊢[PRAAx] bounded (rootSum R (length R) z) (limit q J D) one := by
  intro R
  let N := succ (count q)
  let y := charData q J k kp
  let M := charCap q J
  let C := characterTable q J k kp
  let ε := two*B+(num 16*M)*(two*B*B)
  have h16 : Γ ⊢[PRAAx] le one (num 16 : PTm n) := by ipra_pos
  have ne := character_nonempty (Γ := Γ) q J k kp
  have caps := blocks q J k kp z hq pos
  have full := family_cap charTableF (ordinals N) y N z one (num 16) M N (le_refl _) ne caps
  have slope := table_slope C _ z _ _ (family_length _ _ _ _) (character_degree _ _ _ _) h16 full
  have low := lower_mono _ _ _ one D hD hD margin (mul_le_mul_right D ha)
  have base := family_log_of_margin charTableF (ordinals N) y N z one (num 16) M a D ne
    caps hz h16 (cap_positive _ _) ha hD margin
  have inside : Γ ⊢[PRAAx] bounded z (anchor J) one :=
    bounded_radius_mono _ _ _ _ _ (by ipra_pos) (le_refl _)
      (by ipra_le! with [Common.monus_le_self (Γ := Γ) (num 8*anchor J) (num 4)]) pos
  have close := character_close_schema q J k kp z (num 16) one D B Ek hq hk hsp hz inside
    h16 hD hB hEk hEk1 hEk2 caps low (by ipra_le! with [floor]) small
  have approx := family_log_against_roots charTableF charRootsF (ordinals N) y N z ε Ek hEk close
  have bound := root_sum_bounded C R z D (num 16*pw M N) (N*ε) Ek hD hEk low slope
    (distance_congr base.eqSymm (character_root_sum_model q J k kp z) (.eqRefl _) (.eqRefl _) approx)
  exact bounded_radius_mono _ _ _ _ _ hEk (le_refl _)
    (by ipra_le! with [budget] using [limit,N,ε,M]) bound

#print axioms blocks
#print axioms from_margin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealRegularSum
