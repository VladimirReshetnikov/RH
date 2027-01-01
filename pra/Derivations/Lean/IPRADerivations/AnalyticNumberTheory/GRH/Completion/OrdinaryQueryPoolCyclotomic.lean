import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductResidual
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicConductorGenerator
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicImaginaryUnit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolRank

/-! # Using the cyclotomic generator in the ordinary polynomial plan

The degree in a plan is stored as a predecessor. The Euler matrix
uses the original coefficient list and the quotient test uses the
normalized list. Both lists describe the same cyclotomic polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 71000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open CyclotomicPowerColumn (coefficientList imaginaryList)
open DescendingPrimeFactors (Conductor)
open OrdinaryInvolutionQueryRule (Request)
open RationalMonicDomain (domain subst_domain)
open RationalMonicKernel (zeroAt)
open RationalMonicProductResidual (imaginaryUnit subst_imaginaryUnit)
open RationalPolynomialBuffersGaussianEmbedding (normalized subst_normalized)
open RationalScalarRows (subst_rows)
open TerminalLatticeSource (integers subst_integers)
open Totient (phi)

variable {M : PRAModel} {z : M.V} {P : PTm 1} (a : PoolPlan) (q : Request) (b : PTm 1)

def cyclotomic (P : PTm 1) : PoolPlan :=
  {a with polynomial := coefficientList P, degreeIndex := pred (phi P)}

theorem cyclotomic_generator (h : Conductor M z P) :
    let p := a.cyclotomic P
    let m := succ p.degreeIndex
    (integers p.polynomial m ⋏ TerminalEulerRank.test p.polynomial m ⋏
      (p.input q b).field.fieldTest) ∈ theory M z := by
  change (integers (coefficientList P) (succ (pred (phi P))) ⋏
    TerminalEulerRank.test (coefficientList P) (succ (pred (phi P))) ⋏
    domain (RationalScalarRows.rows (normalized (coefficientList P) (succ (pred (phi P)))) (succ (pred (phi P))))
      (succ (pred (phi P)))) ∈ theory M z
  ipra_derive [good := h.monic_generator]
  ipra_rw [← Common.pos_of_one_le good.andE₁]
    using [subst_integers,TerminalEulerRank.subst_test,subst_domain,subst_rows,subst_normalized]
  exact good.andE₂

theorem cyclotomic_imaginary (h : Conductor M z P) :
    let p := a.cyclotomic P
    imaginaryUnit p.polynomial (imaginaryList P) (succ p.degreeIndex) ∈ theory M z := by
  change imaginaryUnit (coefficientList P) (imaginaryList P) (succ (pred (phi P))) ∈ theory M z
  ipra_derive [good := h.monic_generator,square := h.imaginary_unit]
  ipra_rw [← Common.pos_of_one_le good.andE₁] using [subst_imaginaryUnit]
  exact square.andE₂

theorem cyclotomic_live (h : Conductor M z P) :
    let p := a.cyclotomic P
    let f := (p.input q b).field
    neg (zeroAt f.D f.degree) ∈ theory M z → p.live q b ∈ theory M z := by
  intro p f gram
  ipra_derive [t := a.cyclotomic_generator q b h,gram]
  exact p.live_of_gram q b t.andE₁ t.andE₂.andE₁ t.andE₂.andE₂ gram

theorem cyclotomic_fixed (h : Conductor M z P) :
    let p := a.cyclotomic P
    let f := (p.input q b).field
    le one p.support ∈ theory M z → p.heightTests q b ∈ theory M z →
    p.fees q b ∈ theory M z → neg (zeroAt f.D f.degree) ∈ theory M z →
    p.places q b (theory M z) → p.fixedTests q b M z := by
  intro p f hs sizes fees gram places
  obtain ⟨int,valid⟩ := mem_and_iff.mp (a.cyclotomic_generator q b h)
  exact ⟨int,(mem_and_iff.mp valid).1,hs,sizes,fees,a.cyclotomic_live q b h gram,places⟩

#print axioms cyclotomic_fixed
#print axioms cyclotomic_generator
#print axioms cyclotomic_imaginary
#print axioms cyclotomic_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
