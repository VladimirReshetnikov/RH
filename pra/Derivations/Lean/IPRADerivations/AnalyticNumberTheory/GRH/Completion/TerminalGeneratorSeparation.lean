import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorGap

/-! A matched list of solver samples is separated at a known scale.
Read the inverse matching on two different sample indices. The labels
are distinct but may occur in either order. Carry their lower bound
through both errors and keep coverage for the two Gram comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open FiniteInjectionInverse (injective preimage preimage_spec)
open GaussianNameReciprocal (lower)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalPermutationSum (boundedRange)
open GaussianRationalSeparatedDeflation (separation separationFrom separated_at)
open TerminalGeneratorCover (data body body_at permutation invert)
open TerminalGeneratorGap (divisor transport)
open TerminalGeneratorProduct (pick paired roots demand all_paired)
open TerminalGeneratorSide (generator cover)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def label (A Z m R s : PTm n) := preimage body m (data A Z m R) s

def matching (A Z m R : PTm n) :=
  boundedRange body m (data A Z m R) ⋏ injective body m (data A Z m R)

ipra_subst matching

theorem read (A Z m R s : PTm n) (b : Γ ⊢[PRAAx] paired A Z m R)
    (p : Γ ⊢[PRAAx] matching A Z m R) (hs : Γ ⊢[PRAAx] lt s m) :
    let i := label A Z m R s
    Γ ⊢[PRAAx] lt i m ⋏ pick A Z m R i ≐ s ⋏ distanceBounded (entry A i) (entry Z s) one R := by
  let i := label A Z m R s
  have w := preimage_spec body _ _ _ p.andE₁ p.andE₂ hs
  have hi : Γ ⊢[PRAAx] lt i m := w.andE₁
  ipra_specialize b at i as ok with [hi] using [paired]
  have e := (body_at (Γ := Γ) A Z m R i).eqSymm.eqTrans w.andE₂
  exact .andI hi (.andI e (distance_congr (.eqRefl _) (entry_congr (.eqRefl Z) e)
    (.eqRefl _) (.eqRefl _) ok.andE₂))

theorem distinct (A Z m Q R i j s t : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hQ : Γ ⊢[PRAAx] le one Q)
    (sep : Γ ⊢[PRAAx] separation A Q)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (a : Γ ⊢[PRAAx] pick A Z m R i ≐ s) (b : Γ ⊢[PRAAx] pick A Z m R j ≐ t)
    (ltST : Γ ⊢[PRAAx] lt s t) : Γ ⊢[PRAAx] lower (qsub (entry A j) (entry A i)) Q := by
  ipra_cases (lt_or_le i j) as [l,r] with [ha,hQ,sep,hi,hj,a,b,ltST]
  · exact separated_at _ _ _ _ sep (lt_congr (.eqRefl _) ha.eqSymm hj) l
  ipra_cases (lt_or_eq_of_le r) as [l,e] with [ha,hQ,sep,hi,a,b,ltST]
  · exact TerminalGeneratorGap.reverse _ _ _ hQ
      (separated_at _ _ _ _ sep (lt_congr (.eqRefl _) ha.eqSymm hi) l)
  ipra_rw [e] at b
  exact lt_irrefl s _ (lt_congr (.eqRefl _) (b.eqSymm.eqTrans a) ltST)

theorem transfer (A Z m Q R : PTm n)
    (ha : Γ ⊢[PRAAx] length A ≐ m) (hz : Γ ⊢[PRAAx] length Z ≐ m)
    (hQ : Γ ⊢[PRAAx] le one Q) (sep : Γ ⊢[PRAAx] separation A Q)
    (late : Γ ⊢[PRAAx] lt (two*Q) R) (b : Γ ⊢[PRAAx] paired A Z m R)
    (p : Γ ⊢[PRAAx] matching A Z m R) :
    Γ ⊢[PRAAx] separation Z (divisor Q) := by
  unfold separation separationFrom
  ipra_enter [ht,hst] with [ha,hz,hQ,sep,late,b,p]
  ipra_scope [s,t] sh Δ shifting [A,Z,m,Q,R]
  have ht' := lt_congr (.eqRefl _) hz ht
  have a := read _ _ _ _ s b p (le_trans hst (le_of_lt ht'))
  have d := read _ _ _ _ t b p ht'
  have low := distinct _ _ _ _ _ _ _ _ _ ha hQ sep a.andE₁ d.andE₁ a.andE₂.andE₁ d.andE₂.andE₁ hst
  exact transport _ _ _ _ _ _ hQ late low d.andE₂.andE₂ a.andE₂.andE₂

theorem samples (A m H Q D R S : PTm n) (h : Γ ⊢[PRAAx] generator A m H Q D R)
    (hm : Γ ⊢[PRAAx] le one m) (late : Γ ⊢[PRAAx] lt (two*Q) R)
    (pay : Γ ⊢[PRAAx] le (demand m H Q R) D) (mesh : Γ ⊢[PRAAx] le (demand m H Q R) S) :
    Γ ⊢[PRAAx] cover A m (roots A m S) R ⋏ separation (roots A m S) (divisor Q) := by
  have hR := le_trans (Common.one_le_succ _) late
  have b := all_paired _ _ _ _ _ _ _ h hm hR pay mesh
  unfold generator at h
  ipra_rcases h as ⟨ha,hH,hQ,a,sep,p,ok,hD⟩
  have perm := permutation _ _ _ _ _ ha hQ hR sep late b
  exact .andI (invert _ _ _ _ hR b perm)
    (transfer _ _ _ _ _ ha (GaussianExactMonicSampleBounds.samples_length _ _ _) hQ sep late b perm)

#print axioms distinct
#print axioms samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorSeparation
