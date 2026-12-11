import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPrimitiveNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinarySelectedRow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterName

/-! The level 18480 selector uses all the augmented columns. Its mesh
covers the product of the base level and the prime cutoff. The primitive
estimates for the original unmarked rows are explicit hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionClassReport

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_self')
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open FarRightConcat (root_sum_congr)
open FarRightSums (twistedRoots)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRootLogDerivative (rootSum)
open GeneratedExponentTables (count)
open GridCoverNearest (gridAbscissa)
open OrdinaryInvolutionFixedNet (eulerCutoff)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionPrimitiveNet (choose_ordinary_from_primitive_reports)
open PrimeRemainderCenterName (source)
open PrincipalRightGridFormula (denominatorT firstT)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TwistAuditCertificate (passNet)
open TwistChoiceCount (width)
open TwistChoiceSelection (chosen parameters candidateBit candidate_guards)
open TwistThetaEulerObservation (clock)
open TwistThetaEulerSchedule (shellCount finalWidth finalCutoff final_cutoff_read)
open TwistThetaFixedMargin (marginAtWidth margin_positive)
open TwistThetaFixedNetChoice (netData netTest)
open TwistThetaLocalPrimitiveReports (shellReports)
open TwistThetaOrdinaryReportGrid (points)
open TwistThetaOrdinaryReportNet (pass_rows_at_vertex)
open TwistThetaOrdinaryReportQuery (report_query_guards)
open TwistThetaOrdinaryReportSchedule (report_mesh_bounds)
open TwistThetaOrdinaryRoundedReport (roundedRow rounded_report_vertex)
open TwistThetaOrdinarySelectedRow (resolution phaseClock minimumSplitStage twisted_class_sum_at_rounded_row)
open TwistThetaWidthAnnulus (primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original accepted progression supplies the source and the two
divisibility guards of the determinant-level prime construction. -/
theorem determinant_guards (d x : PTm n)
    (ok : Γ ⊢[PRAAx] candidateBit d (parameters modulus residue x) ≐ one) :
    Γ ⊢[PRAAx] source modulus d ⋏ dvd (num 18480) modulus ⋏ dvd modulus (two*(d+one)) := by
  have hq : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  ipra_rcases candidate_guards d modulus residue x ok as ⟨prime, classEq, _, odd, cop⟩
  have pos := Common.pos_of_one_le hq
  have part := (div_mod_at (x := d) pos).andE₁
  refine .andI (.andI hq (.andI prime (.andI odd cop))) (.andI (dvd_self' pos) ?_)
  apply dvd_of_eq' (w := two*quo d modulus+one) pos
  have split := part.eqTrans (congrAdd (.eqRefl _) classEq)
  exact (congrMul (.eqRefl two) (congrAdd split (.eqRefl one))).eqTrans (by
    unfold modulus residue
    ipra_ring)

/-- The unshifted chart and width parameters, before the bounded prime search. -/
structure Report (n : ℕ) where
  k : PTm n
  W : PTm n
  h : PTm n
  J : PTm n
  L : PTm n
  H : PTm n

namespace Report

variable (r : Report n)

def Z := eulerCutoff r.k r.W
def U := finalWidth r.W r.Z
def D := finalCutoff modulus r.k r.W r.Z
def Q := modulus*r.D
def C := marginAtWidth modulus r.U r.h
def R := resolution r.Q r.J r.C
def S := denominatorT r.Q r.L r.H r.R
def first := firstT r.Q r.L r.H r.R
def net := points r.J r.S r.H r.first
def ks := RetainedTaylorEvaluationName.clock (clock modulus r.U r.h)+phasePrecisionFloor (phaseClock r.C)
def data := netData r.J r.ks r.net r.C
def prime := chosen netTest r.D (parameters modulus residue r.data)
def split := minimumSplitStage r.ks r.C
def cap := succ (count modulus)*(two*derivativeCap r.Q r.J*r.C+one)

/-- The primitive estimates are required for every augmented ordinal of
each unmarked candidate, with a single detector precision at the upper width. -/
def reports (re im g m : PTm 2) (s z x : PTm n) : Fm PTm n :=
  shellReports re im g m modulus residue r.k r.W (shellCount r.Z) r.h r.J r.J r.S r.H r.net s
    (widthPrecision modulus r.k r.U) z x

def selected : Fm PTm n :=
  le r.prime r.D ⋏ (candidateBit r.prime (parameters modulus residue r.data) ≐ one) ⋏
    passNet modulus r.prime r.J r.ks r.net r.C

def twistedBound (split w : PTm n) : Fm PTm n :=
  let roots := twistedRoots modulus r.prime r.J split
  bounded (rootSum roots (length roots) w) r.cap one

theorem positive_cover (hW : Γ ⊢[PRAAx] le (width modulus r.k r.h) r.W) :
    Γ ⊢[PRAAx] le one r.Q := by
  have hm : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  have hW₁ := le_trans (by ipra_pos using [width] : Γ ⊢[PRAAx] le one (width modulus r.k r.h)) hW
  have hU : Γ ⊢[PRAAx] le one r.U := Common.one_le_mul _ _ hW₁ (pw_one_le Common.one_le_two _)
  have hD : Γ ⊢[PRAAx] le one (primeCutoff modulus r.k r.U) :=
    Common.one_le_mul _ _ (pw_one_le hm _) (pw_one_le hU _)
  exact Common.one_le_mul _ _ hm
    (le_congr (.eqRefl _) (final_cutoff_read modulus r.k r.W r.Z).eqSymm hD)

/-- Choose the prime before the query or the eventual split stage. -/
theorem select (re im g m : PTm 2) (s z x : PTm n)
    (hk : Γ ⊢[PRAAx] le two r.k) (hW : Γ ⊢[PRAAx] le (width modulus r.k r.h) r.W)
    (hL : Γ ⊢[PRAAx] le one r.L) (hH : Γ ⊢[PRAAx] le r.H (r.J+num 8))
    (rows : Γ ⊢[PRAAx] r.reports re im g m s z x) :
    Γ ⊢[PRAAx] r.selected := by
  have hS := (report_mesh_bounds r.Q r.L r.H r.R (r.positive_cover hW) hL (Common.one_le_succ _)).andE₁
  exact choose_ordinary_from_primitive_reports re im g m r.k r.W r.h r.J r.J r.S r.H r.ks r.net s
    (widthPrecision modulus r.k r.U) z one x hW hk hS hH hH (le_trans (le_add_right _ _) (le_succ_self _)) rows

/-- At an arbitrary eligible physical query read all the twisted columns
of the selected prime, with the full factor for their count. -/
theorem bound (split w A E P B : PTm n)
    (hW : Γ ⊢[PRAAx] le (width modulus r.k r.h) r.W)
    (hL : Γ ⊢[PRAAx] le one r.L) (hH : Γ ⊢[PRAAx] le r.H (r.J+num 8))
    (ok : Γ ⊢[PRAAx] r.selected) (late : Γ ⊢[PRAAx] le r.split split)
    (read : Γ ⊢[PRAAx] w ≐ centeredQuery r.J A E P B E) (hE : Γ ⊢[PRAAx] le one E)
    (left : Γ ⊢[PRAAx] le ((num 8*r.L+one)*E) ((num 16*r.L)*A))
    (right : Γ ⊢[PRAAx] le A E)
    (up : Γ ⊢[PRAAx] le P (E*r.H+B)) (down : Γ ⊢[PRAAx] le B (E*r.H+P)) :
    Γ ⊢[PRAAx] r.twistedBound split w := by
  let u := centeredQuery r.J A E P B E
  have hm : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  have hQ := r.positive_cover hW
  have hR : Γ ⊢[PRAAx] le one r.R := Common.one_le_succ _
  have hC := margin_positive (Γ := Γ) modulus r.U r.h
  have phase : Γ ⊢[PRAAx] le (phasePrecisionFloor (phaseClock r.C)) (succ r.ks) :=
    le_trans (le_add_left _ _) (le_succ_self _)
  unfold selected at ok
  ipra_rcases ok as ⟨inRange, candidate, passes⟩
  ipra_rcases candidate_guards r.prime modulus residue r.data candidate as ⟨hp, _, _, odd, cop⟩
  ipra_rcases report_query_guards r.J r.L r.H A E P B hL hE hH left right up down as
    ⟨can, inner, outer, cut, strict, top, bottom⟩
  ipra_rcases rounded_report_vertex r.Q r.L r.H r.R r.J u hQ hL hR hH can cut strict top bottom as
    ⟨lo, hi, height, _, _, _, _⟩
  have row := pass_rows_at_vertex r.prime r.J r.ks r.S r.H r.first r.C (gridAbscissa r.J r.S u)
    (roundedRow r.S r.H u) lo hi height passes
  have estimate := (twisted_class_sum_at_rounded_row modulus r.prime r.Q r.L r.H r.J r.C r.ks split u
    hp odd hm cop hQ hL (mul_le_mul_left modulus inRange) hC hH late phase can inner outer cut strict top bottom) row
  exact bound_congr (root_sum_congr (.eqRefl _) (.eqRefl _) read.eqSymm) (.eqRefl _) (.eqRefl _) estimate

#print axioms determinant_guards
#print axioms positive_cover
#print axioms select
#print axioms bound

end Report

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionClassReport
