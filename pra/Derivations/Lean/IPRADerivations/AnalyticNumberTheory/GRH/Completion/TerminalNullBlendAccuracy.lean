import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendInactive

/-! A single congruence for each accepted word controls every column of the weighted matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open MinorSource (family width sites targets addressed)
open MinorAxis (setup)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open ImageReadout (inputs)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalGaussianEmbedding (scalarZero)
open TerminalJetExponential (multiply_zero_right)
open ImageReadout (targetWeight masked_read scaled scaled_at scaled_agreement)

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def liveTest (T L P b l c : PTm 1) (Z W : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ v : PTm 1, lt v a.fullWords ∈ Ω → a.fullFits v ∈ Ω →
    agreesAt a.p (succ P) (multiply (natCode c) (fstT (targetWeight a P b l v)))
      (inst2 (averaged (retained T a.records a.Q Z) W L) v (var 0)) ∈ Ω

theorem word_agreement (T L P b l c : PTm 1) (Z W : PTm 2)
    (hp : prime a.p ∈ theory M x) (live : liveTest a T L P b l c Z W (theory M x))
    (v : PTm 1) (hv : lt v a.fullWords ∈ theory M x) :
    agreesAt a.p (succ P) (inst2 (scaled (a.retainedScalar P b l) (natCode c)) v (var 0))
      (inst2 (averaged (retained T a.records a.Q Z) W L) v (var 0)) ∈ theory M x := by
  rw [scaled_at,slot_inst,masked_read]
  by_cases fit : a.fullFits v ∈ theory M x
  · exact of_derivation (ipra_uses [a.masked_retained_good (succ P) b l v fit, live v hv fit])
      (agree_congr
      (multiply_congr (.eqRefl _) (congrFst Prf.hyp0).eqSymm) (.eqRefl _) Prf.hyp1)
  refine of_derivation (ipra_uses [hp, a.masked_retained_bad (succ P) b l v fit,
    inactive a T L v Z W fit]) ?_
  refine agree_congr ?_ Prf.hyp2.eqSymm (agree_self _ _ scalarZero Prf.hyp0)
  exact ((multiply_congr (.eqRefl _) ((congrFst Prf.hyp1).eqTrans
    RationalGaussianRealPart.real_zero)).eqTrans (multiply_zero_right _)).eqSymm

theorem accuracy (g : Generated M x) (T G C m L P b l c J : PTm 1) (Z W : PTm 2)
    (hp : prime a.p ∈ theory M x) (ok : a.valid (theory M x))
    (shape : setup T a.records a.Q ∈ theory M x)
    (addr : addressed T a.records a.Q G C m b ∈ theory M x)
    (live : liveTest a T L P b l c Z W (theory M x)) :
    let S := sites T a.records a.Q
    let V := targets T a.records a.Q
    let r := width a.records a.Q
    let d := traceHeightSum V r r
    let A := inputs (family T a.records a.Q)
    let B := sampled T a.records a.Q G C m b d Z
    a.ordinaryAccuracy (theory M x) P b l S V r A r (matrix B W L) J c := by
  intro S V r d A B j _hj
  let R := averaged (retained T a.records a.Q Z) W L
  let U := a.retainedScalar P b l
  have h : Fm.all (lt (var 0) (Syn.shift a.fullWords) ⟶
      agreesAt (Syn.shift a.p) (Syn.shift (succ P))
        (inst2 (scaled U (natCode c)) (var 0) (Syn.shift (var 0 : PTm 1)))
        (inst2 R (var 0) (Syn.shift (var 0 : PTm 1)))) ∈ theory M x := by
    rw [all_iff g]
    simp only [Fm.subst_imp,subst_lt,subst_agreesAt,subst_inst2,Syn.subst_inst_shift,
      Syn.subst_var,Syn.inst_zero]
    exact word_agreement a T L P b l c Z W hp live
  exact of_derivation (ipra_uses [hp, h, column_identity a g T G C m b L j Z W ok shape addr])
    (agree_congr (.eqRefl _) Prf.hyp2.eqSymm
    (scaled_agreement U R (family T a.records a.Q) r d (natCode c) a.p (succ P)
      a.fullWords j Prf.hyp0 Prf.hyp1))

#print axioms word_agreement
#print axioms accuracy

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
