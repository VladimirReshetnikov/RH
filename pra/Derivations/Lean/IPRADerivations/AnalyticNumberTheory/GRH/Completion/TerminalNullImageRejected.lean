import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageLive

/-! The two masks vanish together on rejected words, leaving tests only on accepted choices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open GaussianRationalHorner (qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open MinorSource (fixed weights context family width)
open MinorAxis (factors)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

theorem rejected_word (T Z P b l c v : PTm 1) (hp : prime a.p ∈ theory M x)
    (bad : a.fullFits v ∉ theory M x) :
    agreesAt a.p (succ P) (multiply (natCode c) (inst2 (a.retainedScalar P b l) v (var 0)))
      (fstT (fixed T a.records Z a.Q v)) ∈ theory M x := by
  rw [masked_read]
  have off : neg (retainedFits a.Q a.fullBase a.records v) ∈ theory M x := bad
  have ctx := prepend hp (prepend off (prepend (a.masked_retained_bad (succ P) b l v bad)
    (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  have zero := RationalGaussianRealPart.real_zero (Γ := [])
    (n := 1)
  refine agree_congr ?_ ?_ (agree_self _ _ RationalGaussianEmbedding.scalarZero (item ctx 0))
  · exact ((multiply_congr (.eqRefl _) ((congrFst (item ctx 2)).eqTrans zero.wk.wk.wk)).eqTrans
      (TerminalJetExponential.multiply_zero_right _)).eqSymm
  · exact ((congrFst ((qmul_congr (.eqRefl _) (MinorSource.scalar_bad a.records Z a.Q v
      (item ctx 1))).eqTrans (qmul_zero_right _))).eqTrans zero.wk.wk.wk).eqSymm

theorem all_words (T Z P b l c : PTm 1) (hp : prime a.p ∈ theory M x)
    (live : ∀ v : PTm 1, lt v a.fullWords ∈ theory M x → a.fullFits v ∈ theory M x →
      weightAgreement a T Z P b l c v ∈ theory M x)
    (v : PTm 1) (hv : lt v a.fullWords ∈ theory M x) :
    agreesAt a.p (succ P) (inst2 (scaled (a.retainedScalar P b l) (natCode c)) v (var 0))
      (inst2 (scales weights (context T a.records Z a.Q)) v (var 0)) ∈ theory M x := by
  have h : agreesAt a.p (succ P)
      (multiply (natCode c) (inst2 (a.retainedScalar P b l) v (var 0)))
      (fstT (fixed T a.records Z a.Q v)) ∈ theory M x := by
    by_cases fit : a.fullFits v ∈ theory M x
    · exact live_word a T Z P b l c v fit (live v hv fit)
    · exact rejected_word a T Z P b l c v hp fit
  have ctx := prepend h (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (scaled_word _ _ _ _ _ _ _ _ _ (item ctx 0))

#print axioms rejected_word
#print axioms all_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
