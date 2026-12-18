import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialDualSolver
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossDual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDualGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairObservation

/-! # One preliminary grid from an exact dual and a conjugation certificate

The dual identity is checked modulo the generator. Its quotient fixes
the residual needed at one auxiliary root. The resulting rank test and
the conjugation comparison can then use the same preliminary grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialMonicCompanion (monic_length monic_head)
open RationalPolynomialDual (dual approximate)
open TerminalCrossDual (bounded_stack cross_distance)
open TerminalCrossStack (stack)
open TerminalEulerQuotient (original)
open TerminalGeneratorFilling (filling)
open TerminalLatticeSource (radius)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}
variable (a : Data 1) (L r K P C i : PTm 1)

def polynomialDual :=
  let f := fixed a L r
  dual (original a.generator a.degree) a.degree P f.right f.entryDegree f.rowCount f.columnCount

def coefficientRank :=
  let f := fixed a L r
  RationalPolynomialSystem.regular a.generator a.degree f.right f.entryDegree f.rowCount f.columnCount

def computedDual :=
  let f := fixed a L r
  RationalPolynomialSystem.solve a.generator a.degree f.right f.entryDegree f.rowCount f.columnCount

theorem computed_dual (hm : Γ ⊢[PRAAx] le one a.degree) (h : Γ ⊢[PRAAx] coefficientRank a L r) :
    Γ ⊢[PRAAx] polynomialDual a L r (computedDual a L r) :=
  RationalPolynomialSystem.dual_of_rank hm h

def polynomialHeight :=
  let f := fixed a L r
  RationalPolynomialTableRadius.radius P f.entryDegree f.rowCount f.columnCount
    (radius a.generator a.degree)

def preliminary :=
  dualGrid a L K (polynomialHeight a L r P) +
    Pairing.mesh a.generator C a.degree (Pairing.threshold a.generator a.degree)

theorem earlier_of_polynomial (ha : Γ ⊢[PRAAx] admissible a) (hb : Γ ⊢[PRAAx] le one a.rows)
    (hc : Γ ⊢[PRAAx] le one a.classes) (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (test : Γ ⊢[PRAAx] polynomialDual a L r P) :
    Γ ⊢[PRAAx] earlierRank a L r K (preliminary a L r K P C) i := by
  let f := fixed a L r
  let H := polynomialHeight a L r P
  let F := original a.generator a.degree
  let R := radius a.generator a.degree
  let D := two*tolerance a.columns
  let E := RationalPolynomialDual.demand F a.degree P f.right f.entryDegree f.rowCount f.columnCount R D
  let v := dualAccuracy a L K H + E
  let z := Pairing.root a.generator a.degree v i
  let X := stack true P f.entryDegree f.rowCount f.columnCount z
  have hd : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ Common.one_le_two (Common.one_le_succ _)
  have he : Γ ⊢[PRAAx] le one E := RationalPolynomialDual.demand_positive _ _ _ _ _ _ _ _ hd
  have hz := Pairing.root_bounds a.generator a.degree v i E hi ha.andE₂.andE₂ he (le_add_left _ _)
  have h := approximate ha.andE₁ (monic_length _ _ _) (monic_head _ _ _) test hz.andE₁ hd hz.andE₂
  refine earlier_of_dual a L r K i X H v _ ha hb hc hx hr hf hi ?_ (le_add_right _ _)
  exact .andI (le_add_right _ _) (.andI (bounded_stack _ _ _ _ hz.andE₁) (cross_distance h))

theorem preliminary_witness (ha : Γ ⊢[PRAAx] admissible a)
    (hi : Γ ⊢[PRAAx] lt i a.degree)
    (cert : Γ ⊢[PRAAx] Pairing.certified a.generator C a.degree i) :
    Γ ⊢[PRAAx] Pairing.witness a.generator C a.degree i (preliminary a L r K P C) := by
  have h : Γ ⊢[PRAAx] le one (Pairing.threshold a.generator a.degree) :=
    le_trans (Common.one_le_succ _) (le_add_left _ _)
  exact .andI cert.andE₁ (.andI (le_trans (le_add_right _ _) (le_add_left _ _))
    (Pairing.arbitrary_precision _ _ _ _ _ _ hi ha.andE₂.andE₂ cert h (le_add_left _ _)))

#print axioms computed_dual
#print axioms earlier_of_polynomial
#print axioms preliminary_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
