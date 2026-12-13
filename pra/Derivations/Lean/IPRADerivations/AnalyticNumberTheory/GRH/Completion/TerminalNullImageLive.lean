import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullImageContract

/-! Read accepted words directly from the lifted product and from the unmasked right minor. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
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

def targetWeight (P b l v : PTm 1) :=
  visibleNat (entry (liftMul a.p a.degree a.S (succ P) (a.commonFactor (succ P) b)
    (a.retainedProduct (succ P) v)) l)

def sourceWeight (T Z v : PTm 1) :=
  qmul (factors T a.records a.Q) (MinorSite.wordValue a.records Z a.Q a.fullBase v)

def weightAgreement (T Z P b l c v : PTm 1) :=
  agreesAt a.p (succ P) (multiply (natCode c) (fstT (targetWeight a P b l v)))
    (fstT (sourceWeight a T Z v))

theorem masked_read (P b l v : PTm 1) :
    inst2 (a.retainedScalar P b l) v (var 0) =
      fstT (inst2 (a.maskedRetained (succ P) b l) v (var 0)) := by
  simp only [FamilyNetwork.retainedScalar,inst2,subst_fstT]

theorem live_word (T Z P b l c v : PTm 1) (fit : a.fullFits v ∈ theory M x)
    (h : weightAgreement a T Z P b l c v ∈ theory M x) :
    agreesAt a.p (succ P) (multiply (natCode c) (inst2 (a.retainedScalar P b l) v (var 0)))
      (fstT (fixed T a.records Z a.Q v)) ∈ theory M x := by
  rw [masked_read]
  have ctx := prepend fit (prepend (a.masked_retained_good (succ P) b l v fit)
    (prepend h (by simp [Uses] : Uses (theory M x) [])))
  apply close (maximal M x) ctx
  exact agree_congr (multiply_congr (.eqRefl _) (congrFst (item ctx 1)).eqSymm)
    (congrFst (qmul_congr (.eqRefl _) (MinorSource.scalar_good a.records Z a.Q v
      (item ctx 0)).eqSymm)) (item ctx 2)

#print axioms masked_read
#print axioms live_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ImageReadout
