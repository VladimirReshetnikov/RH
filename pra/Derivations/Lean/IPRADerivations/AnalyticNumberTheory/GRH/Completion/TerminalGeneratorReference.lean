import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorClass

/-! A finite reference table at an embedding label. Read the scaled
source images directly, with no polynomial reconstruction or root
solver in the reference program. The same selected prefix and auxiliary
suffix supply the class matrices on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorReference

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianScalarColumnSelection (cell_congr)
open RationalArithmetic (select select_one select_zero)
open TerminalGeneratorCoordinate (projected direct rate directRate selectedRows directRows)
open TerminalGeneratorFilling (classes rect row)
open TerminalGeneratorProjection (query controls approx transport)
open TerminalGeneratorReadback (charge)
open TerminalThetaPolynomial (coordinate)
open TerminalTraceFamily (family)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reference (U m i y G X r j : PTm n) :=
  select (Signum.sg (monus r j)) (direct U m i y G) (projected U m i y G X)

def packet (P m i G X r : PTm n) := pairT (pairT P m) (pairT (pairT i G) (pairT X r))

def blockBody : PTm 3 :=
  let p := fstT (var 2)
  let a := fstT (sndT (var 2))
  let b := sndT (sndT (var 2))
  reference (cell (fstT a) p (var 1)) (sndT a) (fstT (fstT b)) (var 0) (sndT (fstT b))
    (fstT (sndT b)) (sndT (sndT b)) (var 1)

def block (T N k p : PTm n) := table blockBody N k (pairT p T)
def classBody : PTm 2 := block (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

def referenceClasses (P m i c N k G X r : PTm n) :=
  sequence classBody c (pairT (packet P m i G X r) (pairT N k))

def live (A U m D B y G X r j : PTm n) :=
  (lt j r ⟶ selectedRows A U m D B y G X) ⋏ (le r j ⟶ directRows A U m D B y G)

def coordinateSources (A P m D B k G X r p y : PTm n) := Fm.all (lt (var 0) (Syn.shift k) ⟶
  live (Syn.shift A) (cell (Syn.shift P) (Syn.shift p) (var 0)) (Syn.shift m) (Syn.shift D)
    (Syn.shift B) (Syn.shift y) (Syn.shift G) (Syn.shift X) (Syn.shift r) (var 0))

def classSources (A P m D B N k G X r p : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  coordinateSources (Syn.shift A) (Syn.shift P) (Syn.shift m) (Syn.shift D) (Syn.shift B)
    (Syn.shift k) (Syn.shift G) (Syn.shift X) (Syn.shift r) (Syn.shift p) (var 0))

def sources (A P m D B c N k G X r : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  classSources (Syn.shift A) (Syn.shift P) (Syn.shift m) (Syn.shift D) (Syn.shift B) (Syn.shift N)
    (Syn.shift k) (Syn.shift G) (Syn.shift X) (Syn.shift r) (var 0))

def height (B G X : PTm n) := G*((X*(B*B))*B) + G*(B*B)
def loss (m H Q B G X : PTm n) := rate (charge m H Q B) B G X + directRate (charge m H Q B) B G

def measured (A P m c N k G X r z : PTm n) :=
  TerminalThetaRows.classes (family A m P c N k G X r) (pred m) c N k G X z

ipra_subst reference
ipra_subst packet
ipra_subst block
ipra_subst referenceClasses
ipra_subst live
ipra_subst coordinateSources [Syn.subst_shift,Syn.shift_subst]
ipra_subst classSources [Syn.subst_shift,Syn.shift_subst]
ipra_subst sources [Syn.subst_shift,Syn.shift_subst]
ipra_subst height
ipra_subst loss
ipra_subst measured

theorem at_block (T c N k p : PTm n) (hp : Γ ⊢[PRAAx] lt p c) :
    Γ ⊢[PRAAx] entry (sequence classBody c (pairT T (pairT N k))) p ≐ block T N k p := by
  refine (sequence_decode classBody (x := pairT T (pairT N k)) hp).eqTrans ?_
  ipra_eval [classBody]

theorem at_reference (P m i c N k G X r p y j : PTm n) (hp : Γ ⊢[PRAAx] lt p c)
    (hy : Γ ⊢[PRAAx] lt y N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (entry (referenceClasses P m i c N k G X r) p) y j ≐
      reference (cell P p j) m i y G X r j := by
  refine (cell_congr (at_block _ _ _ _ _ hp) (.eqRefl y) (.eqRefl j)).eqTrans
    ((table_lookup blockBody N k (pairT p (packet P m i G X r)) y j hy hj).eqTrans ?_)
  ipra_eval [blockBody,packet]

theorem test {A P m D B c N k G X r p y j : PTm n} (h : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (hp : Γ ⊢[PRAAx] lt p c) (hy : Γ ⊢[PRAAx] lt y N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] live A (cell P p j) m D B y G X r j := by
  ipra_specialize h at p as a with [hp] using [sources]
  ipra_specialize a at y as b with [hy] using [classSources]
  ipra_elim b at j with [hj] using [coordinateSources]

private theorem widen {x y E F B C R : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (hE : Γ ⊢[PRAAx] le E F) (hB : Γ ⊢[PRAAx] le B C)
    (h : Γ ⊢[PRAAx] approx x y E B R) : Γ ⊢[PRAAx] approx x y F C R :=
  .andI (distance_radius_mono_same hR hE h.andE₁) (bounded_radius_mono_one hB h.andE₂)

private theorem coord {S T : PTm n} (d N G X y : PTm n) (e : Γ ⊢[PRAAx] S ≐ T) :
    Γ ⊢[PRAAx] coordinate S d N G X y ≐ coordinate T d N G X y := by
  ipra_congr (coordinate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [e,.eqRefl d,.eqRefl N,.eqRefl G,.eqRefl X,.eqRefl y]

theorem at_coordinate (A P m i c N k G X r z H Q D B R p y j : PTm n)
    (q : Γ ⊢[PRAAx] query A m H Q D i z R) (hX : Γ ⊢[PRAAx] le one X)
    (hr : Γ ⊢[PRAAx] le r k) (s : Γ ⊢[PRAAx] sources A P m D B c N k G X r)
    (hp : Γ ⊢[PRAAx] lt p c) (hy : Γ ⊢[PRAAx] lt y N) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] approx (cell (entry (measured A P m c N k G X r z) p) y j)
      (cell (entry (referenceClasses P m i c N k G X r) p) y j)
      (loss m H Q B G X) (height B G X) R := by
  let T := family A m P c N k G X r
  have a := (TerminalThetaProjection.projected T (pred m) c N k G X z p y j hp hy hj).eqTrans
    (TerminalCrossPolynomial.congr (TerminalThetaProjection.at_class T (pred m) N k G X p y j hy hj))
  refine transport a (at_reference _ _ _ _ _ _ _ _ _ _ _ _ hp hy hj) ?_
  have t := test s hp hy hj
  have hR := (controls q).andE₂
  unfold reference loss height
  ipra_cases (lt_or_le j r) as [sel,aux] with [hp,hj,hy,q,hr,hX,t,hR]
  · have e := TerminalTraceFamily.selected A m P c N k G X r p j hp hr sel
    exact transport (TerminalCrossPolynomial.congr (coord (pred m) N G X y e))
      (select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r sel)))
      (widen hR (le_add_right _ _) (le_add_right _ _)
        (TerminalGeneratorCoordinate.selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hy (t.andE₁.impE sel)))
  · have e := TerminalTraceFamily.extra A m P c N k G X r p j hp hj aux
    exact transport (TerminalCrossPolynomial.congr (coord (pred m) N G X y e))
      (select_zero _ _ _ ((Common.congrSg aux).eqTrans Signum.sg_zero))
      (widen hR (le_add_left _ _) (le_add_left _ _)
        (TerminalGeneratorCoordinate.extra _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hX hy (t.andE₂.impE aux)))

theorem comparison (A P m i c N k G X r z H Q D B R : PTm n)
    (q : Γ ⊢[PRAAx] query A m H Q D i z R) (hX : Γ ⊢[PRAAx] le one X)
    (hr : Γ ⊢[PRAAx] le r k) (s : Γ ⊢[PRAAx] sources A P m D B c N k G X r) :
    Γ ⊢[PRAAx] classes (measured A P m c N k G X r z) (referenceClasses P m i c N k G X r)
      c N k (loss m H Q B G X) (height B G X) R := by
  unfold classes rect row
  ipra_enter [hp,hy,hj] with [q,hX,hr,s]
  exact at_coordinate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q hX hr s hp hy hj

#print axioms at_reference
#print axioms comparison

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorReference
