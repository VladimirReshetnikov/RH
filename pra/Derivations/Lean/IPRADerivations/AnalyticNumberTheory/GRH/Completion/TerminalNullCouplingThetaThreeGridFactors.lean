import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeGridPrefactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaResidualFactor

/-! # A row factorization suffices for the entire comparison at three

Use the same prefactor program for all top-degree words. Order two
for each correction follows from the slope program. -/

set_option autoImplicit false
set_option maxHeartbeats 4970000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num)
open TerminalJetExponential (inertDegree)
open ModularArithmetic (primePowerInverse frameInverse)
open MinorSubst (volume degreeWord)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open LeanProofs.IPRA.Analysis.RationalPolynomialPrimeIntegral (coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threeGridFactors (g : PTm 2) (v : FamilyNetwork n) (b d S s t y : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let K := ReducedResidues.labels H
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let X := quarticParameter q p D s t u
  let Z := quarticFifth q p D k s t
  let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
  let h := evalFormBody matrixRowBody
  let V := tripleData q F T t d L (threeGridCurve k S s t d) (formData q F T t d L M)
  let x := quarticData q p D s t u
  let B := tripleData q F T t d L M (pairT (threeCoefficients d S s).1 x)
  factorMatches h (matrixTaylorBody threeProgram) g p k F T t X d L ((b*z.m)*H) V B y

def threeGridWords (g : PTm 2) (v : FamilyNetwork n) (b d S s t A y : PTm n) :=
  let p : PTm n := num 3
  let H : PTm n := num 5
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork v
  let L := volume z.Q b z.m
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let W := fourierWeights H b z.m (H*(one*one))
  totalPrefactor g q F T t d L (threeGridResidual v b d S s t A) ((b*z.m)*H) W y

theorem three_grid_factors (g : PTm 2) (v : FamilyNetwork n) (b d S s t A y e : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (factors : Γ ⊢[PRAAx] threeGridFactors g v b d S s t y)
    (word : Γ ⊢[PRAAx] degreeWord d (volume (threeNetwork v).Q b (threeNetwork v).m) e d) :
    let r : PTm n := num 5*(one*one)
    let L := volume (threeNetwork v).Q b (threeNetwork v).m
    let i := Algebra.FiniteSeries.wordIndex d L e d
    let U := threeGridWords g v b d S s t A y
    Γ ⊢[PRAAx] entry (threeGridExpansion v b d S s t U) i ≐
      entry (threeGridPowerTable v b d s t A r) i := by
  intro r L i U
  let p : PTm n := num 3
  let H : PTm n := num 5
  let k := d+d
  let q := pw p k
  let D := inertDegree p
  let F := two*(two*D)
  let z := threeNetwork v
  let K := ReducedResidues.labels H
  let u := pred q * primePowerInverse p k two
  let T := quarticRelation q p D s u
  let X := quarticParameter q p D s t u
  let Z := quarticFifth q p D k s t
  let M := fourierForms q F T t Z H z.Q b z.m K (frameInverse p H one)
  let W := fourierWeights H b z.m r
  let m := (b*z.m)*H
  let R := weightedRoot q p u
  let x := quarticData q p D s t u
  let c := (threeCoefficients d S s).1
  let B := tripleData q F T t d L M (pairT c x)
  let V := tripleData q F T t d L (threeGridCurve k S s t d) (formData q F T t d L M)
  have hp : Γ ⊢[PRAAx] Primes.prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  obtain ⟨hq,hF,hT,_⟩ := three_trace_inputs k s t (le_trans hd (le_add_left d d))
  have maps := quartic_split_linear q p D S s t u hq inert_three_width
  have low : Γ ⊢[PRAAx] correctionOrder slopeProgram q D c := slope_program_order _ _ _ _ _ _ _ _
  have ord := correction_chain slopeProgram quarticEmbedding q D R S F T t c x low maps.andE₁.andE₂.andE₂.andE₁
  have rows := matrix_taylor_orders threeProgram q F T t d L M (pairT c x) m ord
  have sum := word_orders_prefix _ _ _ _ _ _ _ _ W _ rows (le_refl m)
  have split := cleared_residual_factor (evalFormBody matrixRowBody) (matrixTaylorBody threeProgram) g
    p k F T t X d L (threeGridResidual v b d S s t A) m W V B y hp hq hF hT rows factors
  have top := cleared_product_top p k F T t X d L U (threeGridSum v b d S s t) (quo d two) e
    hp hF sum.andE₁ sum.andE₂ word
  refine Prf.eqTrans ?_ (entry_congr (three_grid_rows v b d S s t A hd) (.eqRefl i))
  exact word_rescale_entry_congr _ _ _ _ _ _ _ (word_index_lt _ _ _ _ word (le_refl d))
    (top.eqTrans (entry_congr split.eqSymm (.eqRefl i)))

#print axioms three_grid_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
