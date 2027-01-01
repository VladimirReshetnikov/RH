import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSelectedRank
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GroupedResidues

/-! # The three groups of places in increasing residue coordinates

The first block contains the units in the class of one. The second
contains the selected units, all outside that class. Each block is
enumerated in increasing order of representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration
  (rank keepNonzero keepZero threeLabel first_test middle_test last_test)
open LeanProofs.IPRA.Foundations.FiniteGluing (one_of_ne)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.SequenceMembership (distinct)
open ClassOneCount (rawBody raw_at)
open PrimitiveResidues (unit_count)
open ReducedResidues (toIncreasing toGrouped label grouped_label)
open TerminalGainArchDisjointPlaces (selected_zero_in_class_one)
open TerminalGainSelectedCount (members)
open TerminalOriginalPrimeGain (selected)
open TerminalOriginalPrimeGainSum (classOneMask subst_classOneMask subst_selected)
open Totient (phi totBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def placeCases (i P S q places τ : PTm n) :=
  (lt i P ⋏ (classOneMask q τ ≐ one) ⋏ (selected places τ ≐ zero)) ⋎
  (le P i ⋏ lt i (P+S) ⋏ (classOneMask q τ ≐ zero) ⋏ (selected places τ ≐ one)) ⋎
  (le (P+S) i ⋏ (classOneMask q τ ≐ zero) ⋏ (selected places τ ≐ zero))

ipra_subst placeCases [subst_classOneMask,subst_selected]

def diagramOrder (q Q places : PTm n) := toIncreasing rawBody selectedBody Q q places
def inverseOrder (q Q places : PTm n) := toGrouped rawBody selectedBody Q q places

theorem ordered_place (q Q places P i : PTm n)
    (hq : Γ ⊢[PRAAx] le (num 3) q)
    (noDup : Γ ⊢[PRAAx] distinct places) (hList : Γ ⊢[PRAAx] members q Q places)
    (count : Γ ⊢[PRAAx] rank (keepNonzero totBody rawBody) Q (pairT Q q) ≐ P)
    (hi : Γ ⊢[PRAAx] lt i (phi Q)) :
    let u := entry (diagramOrder q Q places) i
    Γ ⊢[PRAAx] lt u (phi Q) ⋏ placeCases i P (length places) q places (label Q u) := by
  intro u
  have read := grouped_label rawBody selectedBody Q q places hi
  refine .andI read.andE₁ ?_
  have second := selected_rank q Q places hq noDup hList
  have inside := lt_congr (.eqRefl i) (unit_count Q).eqSymm hi
  have eq : Γ ⊢[PRAAx] label Q u ≐ threeLabel totBody rawBody selectedBody Q Q q places i := read.andE₂
  ipra_rw [eq,count.eqSymm,second.eqSymm] using [subst_placeCases]
  let a := rank (keepNonzero totBody rawBody) Q (pairT Q q)
  let b := rank (keepNonzero (keepZero totBody rawBody) selectedBody) Q (pairT (pairT Q q) places)
  ipra_cases (lt_or_le i a) as [front,after] with [hq,noDup,hList,inside]
  · have f := first_test totBody rawBody selectedBody Q Q q places front
    rw [raw_at] at f
    have cls := Common.eq_of_eqb_ne f
    exact .orI₁ (.andI front (.andI (eqb_of_eq cls)
      (selected_zero_in_class_one q Q places _ hq cls noDup hList)))
  ipra_cases (lt_or_le i (a+b)) as [mid,back] with [after,inside]
  · have h := middle_test (i := i) totBody rawBody selectedBody Q Q q places after mid
    rw [raw_at,selected_at] at h
    exact .orI₂ (.orI₁ (.andI after (.andI mid (.andI h.andE₁
      (one_of_ne (Common.sg_zero_or_one _) h.andE₂)))))
  have h := last_test totBody rawBody selectedBody Q Q q places inside back
  rw [raw_at,selected_at] at h
  exact .orI₂ (.orI₂ (.andI back h))

#print axioms subst_placeCases
#print axioms ordered_place

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
