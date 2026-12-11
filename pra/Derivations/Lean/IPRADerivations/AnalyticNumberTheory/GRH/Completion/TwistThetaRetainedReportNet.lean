import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedReportRows

/-! Lift the interior estimates to every entry of the actual report.
The retained estimates do not depend on the encoding of the point list. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportNet

open_ipra
open ChangedLevelGridMesh (subst_centeredVertex)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditCertificate (passNet)
open TwistAuditTransfer (subst_passRows)
open TwistChoiceCount (gammaExponent width)
open TwistChoiceSelection (parameters candidateBit subst_candidateBit)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryReportGrid (points entry_at subst_points)
open TwistThetaOrdinaryReportNet (subst_gammaExponent)
open TwistThetaOrdinaryReportSchedule (report_mesh_gain report_mesh_bounds subst_factorCap subst_factorHeight)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaPrincipalEulerRow (subst_clock)
open TwistThetaRetainedReportRows (retained subst_retained at_vertex)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaWidthAnnulus (primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def column (q P J ks S H i M : PTm n) : Fm PTm n :=
  let sh (v : PTm n) := Syn.shift v
  let j : PTm (n+1) := var 0
  .all (le j (two*(sh S*sh H)) ⟶ retained (sh q) (sh P) (sh J) (sh ks)
    (centeredVertex (sh J) (sh S) (sh H) (sh i) j) (sh M))

def interior (q P J ks S H first M : PTm n) : Fm PTm n :=
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  .all (le (sh first) i ⟶ le i (two*sh S) ⟶ column (sh q) (sh P) (sh J) (sh ks)
    (sh S) (sh H) i (sh M))

ipra_subst column [subst_retained, subst_centeredVertex, Syn.shift_subst, Syn.subst_shift]
ipra_subst interior [subst_column, Syn.shift_subst, Syn.subst_shift]

theorem rows_at (q P J ks S H first M i j : PTm n)
    (estimates : Γ ⊢[PRAAx] interior q P J ks S H first M)
    (left : Γ ⊢[PRAAx] le first i) (hj : Γ ⊢[PRAAx] le j (two*(S*H))) :
    Γ ⊢[PRAAx] le i (two*S) ⟶ retained q P J ks (centeredVertex J S H i j) M := by
  ipra_enter [hi] with [estimates, left, hj]
  ipra_specialize estimates at i as c with [left, hi] using [interior, subst_column]
  ipra_specialize c at j as rows with [hj] using [column, subst_retained, subst_centeredVertex]
  exact rows

theorem pass_net (q a P k V s p z H J ks Q L B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (inside : Γ ⊢[PRAAx] le P (primeCutoff q k V))
    (candidate : Γ ⊢[PRAAx] candidateBit P (parameters q a (selectorData q k V s p z)) ≐ one)
    (off : Γ ⊢[PRAAx] inst2 selector P (parameters q a (selectorData q k V s p z)) ≐ zero)
    (hX : Γ ⊢[PRAAx] le (num 768) (q*V)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (width q k H) V)
    (height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*V))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*V))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*V)*(q*V)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k V) p)
    (stage : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V (factorHeight H))) (succ ks))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hB : Γ ⊢[PRAAx] le one B)
    (estimates : Γ ⊢[PRAAx] interior q P J ks (denominatorT Q L H B) H (firstT Q L H B)
      (marginAtWidth q V (factorHeight H))) :
    Γ ⊢[PRAAx] passNet q P J ks (points J (denominatorT Q L H B) H (firstT Q L H B))
      (marginAtWidth q V (factorHeight H)) := by
  unfold passNet
  ipra_enter [hu] with [hq, hV, inside, candidate, off, hX, hk, scheduled, height, cap, threshold,
    clock₀, stage, hH, gain, hQ, hL, hB, estimates]
    using [subst_marginAtWidth, subst_factorCap, subst_factorHeight, subst_gammaExponent,
      subst_widthPrecision, subst_selectorData, subst_candidateBit, subst_inst2, subst_clock,
      RetainedTaylorEvaluationName.subst_clock, subst_interior, subst_points, subst_passRows,
      subst_denominatorT, subst_firstT]
  ipra_scope u sh Δ shifting [q, a, P, k, V, s, p, z, H, J, ks, Q, L, B]
  let S := denominatorT Q' L' H' B'
  let first := firstT Q' L' H' B'
  let span := TwistThetaOrdinaryReportGrid.horizontalSpan S first
  let i := first+LeanProofs.IPRA.Analysis.RectangularGridIndex.column span u
  let j := LeanProofs.IPRA.Analysis.RectangularGridIndex.row span u
  ipra_rcases report_mesh_bounds Q' L' H' B' hQ hL hB as ⟨hS, fit⟩
  ipra_rcases entry_at J' S H' first u fit hu as ⟨point, left, right, ordinate⟩
  ipra_rcases report_mesh_gain Q' L' H' B' k' i left gain as ⟨lo, offset⟩
  have rows := (at_vertex q' a' P' k' V' s' p' z' H' J' ks' S i j hq hV inside candidate off
    hX hk scheduled height cap threshold clock₀ stage hS lo right offset ordinate hH)
    (rows_at q' P' J' ks' S H' first _ i j estimates left ordinate)
  ipra_transport rows with [point.eqSymm] using [subst_passRows]

#print axioms rows_at
#print axioms pass_net

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportNet
