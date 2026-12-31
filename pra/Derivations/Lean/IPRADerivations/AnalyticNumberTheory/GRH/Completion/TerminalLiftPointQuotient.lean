import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicPointQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftLevelCover

/-! # Exact classes of the supplied ordinary points

The bound survives passing to the exact quotient. Every class
has a retained row and every retained pair can be compared by
its two indices. Coverage of all geometric points is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis.CyclotomicFrame
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (TransportLevel containsPrincipal marksAtLevel)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (isometricPoint frame_point payload)
open LeanProofs.IPRA.Analysis.RationalStarAlgebraTraceForm (basisTraceGram)
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (principalCover atLevel trace_basis_at_level metric_weight)
open OrdinaryTwistParameter (coefficient)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLiftKernel.Program (traceEnergy traceRadius classes)
open TerminalNullChoice.Stage (liftRank)
open TerminalRateSelected (certified)

def quotientFor (F : TransportLevel) (Y L mask : PTm 2) (N d X U D K c x i j r : PTm 1)
    (rel : Fm PTm 1) :=
  let P := conductor (num 18480) X
  let T := atLevel d X
  let b := traceRadius P d U
  let f := fullCount (num 18480) X
  let w := f*f*(two+two*coefficient d)
  let z := classArgs T.E T.C P U D x
  let idx := exactIndex F Y L mask N T.E T.a T.C P U D b K c w x
  let n := exactCount F Y L mask N T.E T.a T.C P U D b K c w x
  let u := exactRow F Y L mask N T.E T.a T.C P U D b K c w x r
  le n (classes X) ⋏
    (lt r n ⟶ lt u N ⋏ neg (inst2 mask u z ≐ zero) ⋏ idx u ≐ r) ⋏
    (frameTable Y L mask N T.E T.a T.C P U D (U*traceEnergy P d U) x ⟶
      lt i N ⟶ neg (inst2 mask i z ≐ zero) ⟶ lt j N ⟶ neg (inst2 mask j z ≐ zero) ⟶
      lt (idx i) n ⋏ lt (idx j) n ⋏
      Fm.iff (idx i ≐ idx j) rel)

def tablePoint (L : PTm 2) (d X U D x i : PTm 1) :=
  let T := atLevel d X
  let h := two*fullCount (num 18480) X
  isometricPoint L T.E T.a (basisTraceGram T.E T.C h) U h D (pairT i (payload U h D x))

def tableRelation (F : TransportLevel) (L : PTm 2) (d X U D c x i j : PTm 1) :=
  let T := atLevel d X
  samePointClass F L T.E T.a T.C (conductor (num 18480) X) U D c x i j

def pointQuotient (F : TransportLevel) (Y L mask : PTm 2) (N d X U D K c x i j r : PTm 1) :=
  quotientFor F Y L mask N d X U D K c x i j r (tableRelation F L d X U D c x i j)

theorem quotient_for {Γ : List (Fm PTm 1)} {F : TransportLevel}
    {Y L mask : PTm 2} {N d X U D K c x i j : PTm 1} (r : PTm 1)
    {rel : Fm PTm 1}
    (e : Γ ⊢[PRAAx] tablePoint L d X U D x i ⟶ tablePoint L d X U D x j ⟶
      Fm.iff (tableRelation F L d X U D c x i j) rel)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*(two*fullCount (num 18480) X)) K c)
    (l : Γ ⊢[PRAAx] principalCover Y L mask N d X U D K x i)
    (r' : Γ ⊢[PRAAx] principalCover Y L mask N d X U D K x j) :
    Γ ⊢[PRAAx] quotientFor F Y L mask N d X U D K c x i j r rel := by
  unfold quotientFor
  refine .andI (le_trans (exact_count F Y L mask N _ _ _ _ _ _ _ K c _ x) l.andE₁) (.andI ?_ ?_)
  · ipra_enter [hr]
    exact exact_row hr
  ipra_enter [table,hi,ai,hj,aj] with [l,r',res,inc,e]
  have ci := ((l.andE₂.impE table).impE hi).impE ai
  have cj := ((r'.andE₂.impE table).impE hj).impE aj
  have test := (e.impE (frame_point (frame_table_at table hi ai))).impE
    (frame_point (frame_table_at table hj aj))
  have o := trace_basis_at_level d X res
  exact .andI (exact_index F c o (metric_weight d X) table ci)
    (.andI (exact_index F c o (metric_weight d X) table cj)
      ((exact_index_iff inc o (metric_weight d X) table hi ai hj aj ci cj).iffTrans test))

theorem point_quotient {Γ : List (Fm PTm 1)} {F : TransportLevel}
    {Y L mask : PTm 2} {N d X U D K c x i j : PTm 1} (r : PTm 1)
    (res : Γ ⊢[PRAAx] rem d (num 18480) ≐ num 9239)
    (inc : Γ ⊢[PRAAx] containsPrincipal F (U*(two*fullCount (num 18480) X)) K c)
    (l : Γ ⊢[PRAAx] principalCover Y L mask N d X U D K x i)
    (r' : Γ ⊢[PRAAx] principalCover Y L mask N d X U D K x j) :
    Γ ⊢[PRAAx] pointQuotient F Y L mask N d X U D K c x i j r :=
  quotient_for r (.impI (.impI (.iffRefl _))) res inc l r'

theorem point_quotient_closed (s : Inputs) (X t : PTm 1)
    (Y L mask : PTm 2) (w J N U D x i j r : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w J ⟶
        le U (two*liftRank X (nearRank X)) ⟶
        pointQuotient .principal Y L mask N s.twist X U D (modulus s X t J) (modulus s X t J) x i j r) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,cert,rank]
  have l := principal_classes s X t Y L mask w J N U D x i orig res srcF srcG large cert rank
  have r' := principal_classes s X t Y L mask w J N U D x j orig res srcF srcG large cert rank
  exact point_quotient r res (F := .principal) (.eqRefl _) l r'

theorem marked_quotient_closed (s : Inputs) (X t : PTm 1)
    (Y L mask V : PTm 2) (w J N U D z x i j r : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ certified s X t w J ⟶
        le U (two*liftRank X (nearRank X)) ⟶
        marksAtLevel V (U*(two*fullCount (num 18480) X)) (modulus s X t J) z ⟶
        pointQuotient (.rows V) Y L mask N s.twist X U D (modulus s X t J) z x i j r) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,cert,rank,mk]
  have l := principal_classes s X t Y L mask w J N U D x i orig res srcF srcG large cert rank
  have r' := principal_classes s X t Y L mask w J N U D x j orig res srcF srcG large cert rank
  have hk := (modulus_bits s X t w J srcF srcG large cert).andE₁
  exact point_quotient r res (F := .rows V) (.andI hk mk) l r'

#print axioms quotient_for
#print axioms point_quotient
#print axioms point_quotient_closed
#print axioms marked_quotient_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
