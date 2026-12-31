import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportCompositionLaw

/-! # Testing extra rows on the unique two-prime transport

First compare at the two full marks. For every further prime and
array of rows, the refined comparison passes precisely when the
local change given by this one search fixes those rows. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra (matEq matEq_of_eq)
open RationalMatrixTraceAndProjectors (matTrace)
open RationalMatrixValuation (fixesRows fixesRows_congr)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (basisTraceGram blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L V : PTm 2}
variable {E a C U h K p q N A B J T R γ w i j z l r Y : PTm n}

theorem additional_rows (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] prime q)
    (hl : Γ ⊢[PRAAx] prime l) :
    let m := U*h
    let c := threeData p q l m r (blockMetric B U h) Y
    let accept := fun x => pairAccepts (.rows threeMarks) L V E a C U h K x γ i j z
    Γ ⊢[PRAAx] Fm.iff (accept c) (accept (fullData p q U h B) ⋏
      fixesRows l one Y r (pairChange L V l m γ i j z) m) := by
  intro m c accept
  let D := pairCutoff V i j z
  let t := paddedArg E C U h K z D
  have both := full_rows (paddedRows L V) U h B D γ (t i) (t j) hp hq
  have all := three_rows (paddedRows L V) m r (blockMetric B U h) Y D γ (t i) (t j) hp hq hl
  have eq := pair_change (Γ := Γ) L V l E C U h K γ i j z
  refine .iffI ?_ ?_
  · ipra_enter [f] with [both,all,eq,hl]
    have a := all.iffMp f.andE₂
    exact .andI (.andI f.andE₁ (both.iffMpr (.andI a.andE₁ a.andE₂.andE₁)))
      (fixesRows_congr hl (matEq_of_eq eq) a.andE₂.andE₂)
  ipra_enter [f] with [both,all,eq,hl]
  have a := both.iffMp f.andE₁.andE₂
  exact .andI f.andE₁.andE₁ (all.iffMpr (.andI a.andE₁ (.andI a.andE₂
    (fixesRows_congr hl (matEq_of_eq eq.eqSymm) f.andE₂))))

theorem full_witness (s : Γ ⊢[PRAAx] freeData E a C h p q N A B J T R)
    (cap : Γ ⊢[PRAAx] le U R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (fi : Γ ⊢[PRAAx] rowTest L V E a C U h i z ≐ zero)
    (fj : Γ ⊢[PRAAx] rowTest L V E a C U h j z ≐ zero)
    (act : Γ ⊢[PRAAx] pairAccepts (.rows threeMarks) L V E a C U h K
      (fullData p q U h B) γ i j z) :
    let c := fullData p q U h B
    Γ ⊢[PRAAx] pairTest (.rows threeMarks) L V E a C U h K c w i j z ≐ zero ⋏
      matEq γ (pairWitness (.rows threeMarks) L V E a C U h K c w i j z) (U*h) (U*h) :=
  witness_with_rows s.andE₂.andE₁ s cap tr fi fj act

theorem test_additional_rows (L V : PTm 2) (K i j z r Y : PTm n)
    (s : Γ ⊢[PRAAx] freeData E a C h p q N A B J T R)
    (cap : Γ ⊢[PRAAx] le U R)
    (tr : Γ ⊢[PRAAx] matTrace (basisTraceGram E C h) h ≐ natCode w)
    (hl : Γ ⊢[PRAAx] prime l) :
    let m := U*h
    let c := threeData p q l m r (blockMetric B U h) Y
    let b := fullData p q U h B
    let W := pairWitness (.rows threeMarks) L V E a C U h K b w i j z
    let test := fun x => pairTest (.rows threeMarks) L V E a C U h K x w i j z ≐ zero
    Γ ⊢[PRAAx] Fm.iff (test c) (test b ⋏ fixesRows l one Y r (pairChange L V l m W i j z) m) := by
  intro m c b W test
  refine .iffI ?_ ?_
  · ipra_enter [hit] with [s,cap,tr,hl]
    have f := (additional_rows s.andE₂.andE₁ s.andE₂.andE₂.andE₁ hl).iffMp (pairTest_accepts hit)
    have rows := pairTest_rows hit
    have g := full_witness s cap tr rows.andE₁ rows.andE₂ f.andE₁
    exact .andI g.andE₁ (fixesRows_congr hl (pair_change_congr L V l i j z g.andE₂) f.andE₂)
  ipra_enter [f] with [s,tr,hl]
  have rows := pairTest_rows f.andE₁
  apply (pairTest_iff (.rows threeMarks) K c s.andE₁ tr rows.andE₁ rows.andE₂).iffMpr
  exact equivalent_of_accepts ((additional_rows s.andE₂.andE₁ s.andE₂.andE₂.andE₁ hl).iffMpr
    (.andI (pairTest_accepts f.andE₁) f.andE₂))

#print axioms additional_rows
#print axioms full_witness
#print axioms test_additional_rows

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
