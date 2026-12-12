import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionClassContour
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourCharacterMarks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTowerContext

/-! The two complete lists in the determinant model, at one modulus,
one chart and one common nonprincipal split stage. The principal length
and nonprincipal stage can be increased after the prime is selected. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionTowerContour

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append length)
open ContourCountRoots (offSides)
open FarRightSums (untwistedRoots twistedRoots)
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionClassContour (doubled_cut selected_empty)
open OrdinaryInvolutionClassReport (Report determinant_guards)
open OrdinaryInvolutionLogEulerRows (modulus)
open PrimeRemainderCenterName (source)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RetainedPrincipalLeftBinMark (principalRoots subst_principalRoots)
open RetainedRectangleRootSelection (crossingCount)
open RHContourAppend (count_le_append_right)
open RHContourCharacterMarks (off_marked)
open RHContourListsMarks (fine fine_positive markS markL markU mark_mesh_positive
  mark_left_lt mark_height_range)
open RHContourPrincipalCut (subst_crossingCount)
open RHContourTowerContext (context count_in_context)
open RHContourTowerCount (minimumLength)
open RHLevelTowerChain (towerLevel tower_level_eq)
open TwistChoiceCount (width)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryReportSchedule (startingWidth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def baseS (T : PTm n) := (num 16*(two*T))*two
def baseX (T : PTm n) := (num 8*(two*T)+one)*two
def baseU (J T : PTm n) := baseS T*(J+num 4)

/-- The marks cover the box for the positive count and stay inside
the report used to exclude all twisted roots. -/
theorem geometry (J T R : PTm n) (hT : Γ ⊢[PRAAx] le one T) :
    let S := markS (baseS T) R
    let X := markL J (baseS T) (baseX T) R
    let U := markU (baseS T) (baseU J T) R
    Γ ⊢[PRAAx] le one S ⋏ lt X S ⋏ le (S*(J+num 4)) U ⋏ le U (S*(J+num 5)) ⋏
      le ((num 16*(two*T))*X) ((num 8*(two*T)+one)*S) ⋏
      le ((num 8*(two*(two*T))+one)*S) ((num 16*(two*(two*T)))*X) := by
  intro S X U
  have hs : Γ ⊢[PRAAx] le one (baseS T) := by ipra_pos with [hT] using [baseS]
  have hx : Γ ⊢[PRAAx] le one (baseX T) := by ipra_pos using [baseX]
  have left := mark_left_lt J (baseS T) (baseX T) R hx
  have below : Γ ⊢[PRAAx] le (baseX T) (baseS T) := by ipra_le! with [hT] using [baseX,baseS]
  ipra_rcases mark_height_range (baseS T) (baseU J T) R (Γ := Γ) as ⟨low,high⟩
  have slack := mul_le_mul_right (fine R) hs
  refine .andI (mark_mesh_positive _ _ hs) (.andI (lt_of_lt_of_le left (mul_le_mul_right _ below))
    (.andI ?_ (.andI ?_ (.andI ?_ (doubled_cut J (two*T) two R (le_refl _))))))
  · exact le_congr (by unfold S markS baseU; ipra_ring) (.eqRefl _) low
  · ipra_le! with [high,slack] using [S,U,markS,baseU,fine]
  · exact le_congr (.eqRefl _) (by unfold S markS baseX baseS; ipra_ring)
      (mul_le_mul_left (num 16*(two*T)) (le_of_lt left))

/-- The real continuation ends at 1/2 + 3/(256 T), to the left of the
complex contour. A single report starting at 1/2 + 1/(128 T) covers both. -/
def report (J T : PTm n) : Report n :=
  let H := J+num 5
  let h := factorHeight H
  let L := two*(two*(two*T))
  let k := num 144*L
  let W := startingWidth modulus k H+width modulus k h
  ⟨k, W, h, J, L, H⟩

structure Chart (n : ℕ) where
  J : PTm n
  T : PTm n
  L : PTm n
  k : PTm n

namespace Chart

variable (c : Chart n)

def r := report c.J c.T
def d := c.r.prime
def Ru := append (untwistedRoots modulus c.J c.k) (principalRoots modulus c.J c.L)
def Rt := twistedRoots modulus c.d c.J c.k
def R := append c.Ru c.Rt
def S := markS (baseS c.T) c.R
def X := markL c.J (baseS c.T) (baseX c.T) c.R
def U := markU (baseS c.T) (baseU c.J c.T) c.R

theorem report_positive (hT : Γ ⊢[PRAAx] le one c.T) :
    Γ ⊢[PRAAx] le one c.r.L := by
  change Γ ⊢[PRAAx] le one (two*(two*(two*c.T)))
  ipra_pos

/-- Reuse the stronger complex left-edge estimate on the wider report. -/
theorem report_cover (s x : PTm n)
    (inside : Γ ⊢[PRAAx] le ((num 8*(two*(two*c.T))+one)*s) ((num 16*(two*(two*c.T)))*x)) :
    Γ ⊢[PRAAx] le ((num 8*c.r.L+one)*s) ((num 16*c.r.L)*x) := by
  change Γ ⊢[PRAAx] le ((num 8*(two*(two*(two*c.T)))+one)*s) ((num 16*(two*(two*(two*c.T))))*x)
  ipra_le! with [inside]

def counts : Fm PTm n :=
  let u := crossingCount c.J c.S c.X c.U c.Ru
  let t := crossingCount c.J c.S c.X c.U c.Rt
  le one u ⋏ (t ≐ zero) ⋏ neg (u ≐ t)

def facts : Fm PTm n :=
  c.r.selected ⋏ source modulus c.d ⋏ dvd (num 18480) modulus ⋏ dvd modulus (two*(c.d+one)) ⋏
    le one c.S ⋏ lt c.X c.S ⋏ le (c.S*(c.J+num 4)) c.U ⋏ le c.U (c.S*(c.J+num 5)) ⋏
    offSides c.J c.S c.X c.U c.Ru ⋏ offSides c.J c.S c.X c.U c.Rt ⋏ c.counts

theorem select (re im g m : PTm 2) (s z x : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T)
    (rows : Γ ⊢[PRAAx] c.r.reports re im g m s z x) :
    Γ ⊢[PRAAx] c.r.selected := by
  have len : Γ ⊢[PRAAx] le one c.r.L :=
    c.report_positive hT
  have hk : Γ ⊢[PRAAx] le two c.r.k := by
    change Γ ⊢[PRAAx] le two (num 144*c.r.L)
    ipra_le! with [len]
  have hW : Γ ⊢[PRAAx] le (width modulus c.r.k c.r.h) c.r.W := le_add_left _ _
  have height : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 8) := by ipra_le!
  exact c.r.select re im g m s z x hk hW len height rows

/-- All the side and count hypotheses of the pole contradiction
from the actual output of the selector. -/
theorem assemble_selected
    (hT : Γ ⊢[PRAAx] le one c.T) (hL : Γ ⊢[PRAAx] le (num 8) c.L)
    (late : Γ ⊢[PRAAx] le c.r.split c.k)
    (ok : Γ ⊢[PRAAx] c.r.selected)
    (pos : Γ ⊢[PRAAx] le one (crossingCount c.J c.S c.X c.U (principalRoots towerLevel c.J c.L))) :
    Γ ⊢[PRAAx] c.facts := by
  have len : Γ ⊢[PRAAx] le one c.r.L :=
    c.report_positive hT
  have hW : Γ ⊢[PRAAx] le (width modulus c.r.k c.r.h) c.r.W := le_add_left _ _
  have height : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 8) := by ipra_le!
  ipra_rcases determinant_guards c.d c.r.data ok.andE₂.andE₁ as ⟨src,first,second⟩
  ipra_rcases geometry c.J c.T c.R hT as ⟨hS,hX,low,high,_,inside⟩
  have wide : Γ ⊢[PRAAx] le (c.J+num 5) (c.J+num 12) := by ipra_le!
  ipra_rcases selected_empty c.r c.k c.S c.X c.U hW len wide
    ok late hS (c.report_cover _ _ inside) high as ⟨none,offT⟩
  have split : Γ ⊢[PRAAx] le (num 550) c.k :=
    le_trans (le_trans (le_add_left _ c.r.ks) (le_add_right _ _)) late
  have offU := off_marked modulus c.J c.k c.L (baseS c.T) (baseX c.T) (baseU c.J c.T) c.Rt
    src.andE₁ split hL hS (le_trans high (mul_le_mul_left c.S height)) offT
  have eq : Γ ⊢[PRAAx] (towerLevel : PTm n) ≐ modulus := tower_level_eq
  have p : Γ ⊢[PRAAx] le one (crossingCount c.J c.S c.X c.U (principalRoots modulus c.J c.L)) := by
    ipra_transport pos with [eq] using [subst_crossingCount,subst_principalRoots]
  have hu := le_trans p (count_le_append_right c.J c.S c.X c.U (untwistedRoots modulus c.J c.k) _)
  have both : Γ ⊢[PRAAx] c.counts := .andI hu (.andI none (.impI
    (le_lt_absurd _ (le_congr (.eqRefl _) (Prf.hyp0.eqTrans none.wk) hu.wk)
      (Order.lt_succ_of_le (le_refl zero)))))
  exact .andI ok (.andI src (.andI first (.andI second (.andI hS (.andI hX
    (.andI low (.andI high (.andI offU (.andI offT both)))))))))

/-- All the side and count hypotheses of the pole contradiction.
The report premise ranges over every augmented ordinal. -/
theorem assemble (re im g m : PTm 2) (s z x : PTm n)
    (hT : Γ ⊢[PRAAx] le one c.T) (hL : Γ ⊢[PRAAx] le (num 8) c.L)
    (late : Γ ⊢[PRAAx] le c.r.split c.k)
    (rows : Γ ⊢[PRAAx] c.r.reports re im g m s z x)
    (pos : Γ ⊢[PRAAx] le one (crossingCount c.J c.S c.X c.U (principalRoots towerLevel c.J c.L))) :
    Γ ⊢[PRAAx] c.facts :=
  c.assemble_selected hT hL late (c.select re im g m s z x hT rows) pos

end Chart

def chart (N y L : PTm n) (k : PTm (n+1)) : Chart (n+1) :=
  ⟨Syn.shift (reportJT one y),num 16*Syn.shift (reportLT N),Syn.shift L,k⟩

theorem chart_length (N y L : PTm n) (k : PTm (n+1)) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    context Γ N y L ⊢[PRAAx] le one (chart N y L k).T :=
  Common.one_le_mul _ _ (by ipra_pos)
    (Order.shift_one_le (le_trans (by ipra_pos) (report_length_paid N hN))).wk.wk.wk.wk.wk.wk.wk

theorem selected_at_high_stage (re im g m : PTm 2) (N y L : PTm n) (k s z x : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (rows : context Γ N y L ⊢[PRAAx] (chart N y L k).r.reports re im g m s z x) :
    context Γ N y L ⊢[PRAAx] (chart N y L k).r.selected :=
  (chart N y L k).select re im g m s z x (chart_length _ _ _ k hN) rows

/-- The original level-one high-stage root implies unequal counts for
the exact determinant lists, without identifying roots across levels. -/
theorem at_high_stage_selected (N y L : PTm n) (k : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hL : Γ ⊢[PRAAx] le (minimumLength (reportJT one y) (num 16*reportLT N)) L)
    (late : context Γ N y L ⊢[PRAAx] le (chart N y L k).r.split k)
    (ok : context Γ N y L ⊢[PRAAx] (chart N y L k).r.selected) :
    context Γ N y L ⊢[PRAAx] (chart N y L k).facts := by
  let c := chart N y L k
  let Δ := context Γ N y L
  have hT := chart_length N y L k hN
  have h8 : Γ ⊢[PRAAx] le (num 8) L := le_trans (le_trans (le_add_left _ _) (le_add_right _ _)) hL
  have large : Δ ⊢[PRAAx] le (num 8) c.L :=
    (HighStageRootsCut.shifted_length L h8).wk.wk.wk.wk.wk.wk.wk
  ipra_rcases geometry c.J c.T c.R hT as ⟨_,_,low,_,left,_⟩
  exact c.assemble_selected hT large late ok
    (count_in_context N y L c.S c.X c.U hN hy hL left low)

theorem at_high_stage (re im g m : PTm 2) (N y L : PTm n) (k s z x : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hL : Γ ⊢[PRAAx] le (minimumLength (reportJT one y) (num 16*reportLT N)) L)
    (late : context Γ N y L ⊢[PRAAx] le (chart N y L k).r.split k)
    (rows : context Γ N y L ⊢[PRAAx] (chart N y L k).r.reports re im g m s z x) :
    context Γ N y L ⊢[PRAAx] (chart N y L k).facts :=
  at_high_stage_selected N y L k hN hy hL late (selected_at_high_stage re im g m N y L k s z x hN rows)

#print axioms Chart.assemble_selected
#print axioms at_high_stage_selected
#print axioms geometry
#print axioms Chart.assemble
#print axioms at_high_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionTowerContour
